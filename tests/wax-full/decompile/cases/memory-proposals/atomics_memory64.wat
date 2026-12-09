;; Atomics on a shared 64-bit memory.
(module
  (memory i64 1 2 shared)
  (func $fetch_add (export "fetch_add") (param $p i64) (param $v i64) (result i64)
    (i64.atomic.rmw.add offset=0x200000000 (local.get $p) (local.get $v)))
  (func $notify (export "notify") (param $p i64) (result i32)
    (memory.atomic.notify (local.get $p) (i32.const -1)))
)
