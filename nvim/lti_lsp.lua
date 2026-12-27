-- lti-model language server for Neovim 0.11+.
-- Add this to your init.lua, or run `:luafile nvim/lti_lsp.lua` to try it.
-- The server is script/lti-lsp in the repository root. It connects to the project's running
-- nREPL (.nrepl-port), so start one first (script/repl).

-- Recognise *.lti files as the `lti` filetype.
vim.filetype.add({ extension = { lti = "lti" } })

vim.lsp.config("lti-lsp", {
  cmd = function(dispatchers, config)
    return vim.lsp.rpc.start({ config.root_dir .. "/script/lti-lsp" }, dispatchers, {
      cwd = config.root_dir,
    })
  end,
  filetypes = { "lti" },
  root_dir = function(bufnr, on_dir)
    on_dir(vim.fs.root(bufnr, { "bb.edn", ".git" }) or vim.fn.getcwd())
  end,
})

vim.lsp.enable("lti-lsp")
