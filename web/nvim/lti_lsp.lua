-- The lti-model language server, inside the browser Neovim (web/nvim.html). This uses only
-- Neovim's built-in LSP client: the server is in the page, as Scittle code, so the client is
-- given an in-process command instead of a process.
--   Neovim -> server: rpcnotify, which the page receives as "lti_lsp_out" (JSON).
--   server -> Neovim: the page calls lti_lsp_deliver with the server's JSON message.

vim.filetype.add({ extension = { lti = "lti" } })

local state = { next_id = 1, pending = {}, dispatchers = nil }

local function send(msg)
  vim.rpcnotify(vim.g.monaco_neovim_wasm_chan, "lti_lsp_out", vim.json.encode(msg))
end

local function cmd(dispatchers)
  state.dispatchers = dispatchers
  local closing = false
  return {
    request = function(method, params, callback)
      local id = state.next_id
      state.next_id = id + 1
      state.pending[id] = callback
      send({ jsonrpc = "2.0", id = id, method = method, params = params })
      return true, id
    end,
    notify = function(method, params)
      send({ jsonrpc = "2.0", method = method, params = params })
      return true
    end,
    is_closing = function() return closing end,
    terminate = function() closing = true end,
  }
end

function _G.lti_lsp_deliver(json)
  local msg = vim.json.decode(json)
  if msg.method then
    state.dispatchers.notification(msg.method, msg.params)
  else
    local callback = state.pending[msg.id]
    state.pending[msg.id] = nil
    if callback then callback(msg.error, msg.result) end
  end
end

vim.lsp.config("lti-lsp", {
  cmd = cmd,
  filetypes = { "lti" },
  root_dir = function(_, on_dir) on_dir(vim.fn.getcwd()) end,
})
vim.lsp.enable("lti-lsp")
