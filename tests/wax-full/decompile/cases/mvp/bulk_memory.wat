(module
  (memory 1)
  (func $memcpy (export "memcpy") (param i32 i32 i32) (result i32)
    (memory.copy (local.get 0) (local.get 1) (local.get 2))
    (local.get 0))
  (func $memset (export "memset") (param i32 i32 i32) (result i32)
    (memory.fill (local.get 0) (local.get 1) (local.get 2))
    (local.get 0)))
