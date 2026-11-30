#!/usr/bin/env bash
# Builds the browser UI into web/: app.wasm and ghc_wasm_jsffi.js, its
# JavaScript glue. Uses an active GHC wasm toolchain, or loads the default
# ghc-wasm-meta environment from ~/.ghc-wasm/env if its Cabal wrapper is not
# on PATH. Serve web/ over HTTP to use it, e.g. `python3 -m http.server -d web`.
set -euo pipefail

if ! command -v wasm32-wasi-cabal >/dev/null 2>&1; then
  wasm_env="${HOME:-}/.ghc-wasm/env"
  if [[ -r "$wasm_env" ]]; then
    # shellcheck disable=SC1090
    source "$wasm_env"
  fi
fi

if ! command -v wasm32-wasi-cabal >/dev/null 2>&1; then
  printf '%s\n' 'GHC WebAssembly toolchain not found. Install ghc-wasm-meta or activate its environment (default: source ~/.ghc-wasm/env).' >&2
  exit 1
fi

cd "$(dirname "$0")"
project=--project-file=cabal-wasm.project
wasm32-wasi-cabal "$project" build reductio-ui
binary=$(wasm32-wasi-cabal "$project" list-bin reductio-ui)
"$(wasm32-wasi-ghc --print-libdir)/post-link.mjs" --input "$binary" --output web/ghc_wasm_jsffi.js
wasm-opt --strip-debug -Oz "$binary" -o web/app.wasm
ls -lh web/app.wasm web/ghc_wasm_jsffi.js
