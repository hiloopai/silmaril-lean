;; An imported memory (as wasm-ld --import-memory emits) next to a defined, exported second memory.
(module
  (import "env" "memory" (memory $env 1 256))
  (memory $own (export "own") 1)
  (export "env_memory" (memory $env))
  (func $copy_in (export "copy_in") (param $off i32) (param $len i32)
    (memory.copy $own $env (i32.const 0) (local.get $off) (local.get $len)))
)
