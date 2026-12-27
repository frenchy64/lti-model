// Runs the portable tests (test/**/*_test.cljc) under Scittle, in Node.
// Loads Scittle and the plugins from web/js/ into a VM with a stub DOM, then
// evaluates the language sources listed in web/index.html and web/mobile.html (so the
// test run loads exactly what the pages load), then the test shim, then the tests.
// Exit status 0 when every assertion passes, 1 otherwise.
const fs = require('fs');
const path = require('path');
const vm = require('vm');

const root = path.resolve(__dirname, '../..');
const read = (p) => fs.readFileSync(path.join(root, p), 'utf8');

const ctx = { console, setTimeout, clearTimeout };
ctx.window = ctx;
ctx.self = ctx;
ctx.document = {
  readyState: 'complete', querySelectorAll: () => [], querySelector: () => null,
  getElementById: () => null, addEventListener: () => {},
  createElement: () => ({ style: {}, setAttribute() {}, appendChild() {} }),
  body: { appendChild() {} },
};
ctx.navigator = { userAgent: 'node' };
ctx.location = { href: 'http://localhost/' };
vm.createContext(ctx);
for (const f of ['scittle.js', 'scittle.pprint.js']) {
  vm.runInContext(read(`web/js/${f}`), ctx, { filename: f });
}
const evalFile = (p) => {
  try {
    ctx.scittle.core.eval_string(read(p));
  } catch (e) {
    console.error(`Failed to load ${p}: ${e && (e.message || e)}`);
    process.exit(2);
  }
};

// The language sources, in the order index.html loads them.
const pages = ['web/index.html', 'web/mobile.html'];
const sources = [...new Set(pages.flatMap((p) => [...read(p).matchAll(/src="(src\/[^"]+)"/g)].map((m) => m[1])))];
sources.forEach(evalFile);

// The test shim, then every portable test namespace.
evalFile('test/lti_model/testing.cljs');
const tests = [];
// The tests skipped under Scittle are listed in test/skip-in-scittle.txt (paths relative to test/).
const skipInScittle = new Set(
  fs.readFileSync(path.join(root, 'test/skip-in-scittle.txt'), 'utf8')
    .split('\n').map((l) => l.trim()).filter((l) => l && !l.startsWith('#'))
    .map((l) => path.join('test', l)));

const walk = (dir) => {
  for (const e of fs.readdirSync(dir, { withFileTypes: true })) {
    const p = path.join(dir, e.name);
    if (e.isDirectory()) walk(p);
    else if (e.name.endsWith("_test.cljc") && !skipInScittle.has(path.relative(root, p))) {
      tests.push(path.relative(root, p));
    }
  }
};
walk(path.join(root, 'test'));
const only = process.argv.slice(2);
const selected = only.length ? only : tests.sort();
selected.forEach(evalFile);

let failures;
try {
  failures = ctx.scittle.core.eval_string(
    '(let [t (lti-model.testing/run-tests)] (+ (:fail t) (:error t)))');
} catch (e) {
  console.error(`Test run failed: ${e && (e.message || e)}`);
  process.exit(2);
}
process.exit(failures === 0 ? 0 : 1);
