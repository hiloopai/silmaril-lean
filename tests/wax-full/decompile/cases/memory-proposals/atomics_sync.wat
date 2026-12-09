;; A futex-style spin lock: cmpxchg, wait, notify and fence on a shared memory.
(module
  (memory (export "memory") 1 1 shared)
  (func $lock (export "lock") (param $m i32)
    (loop $retry
      (br_if 1 (i32.eqz (i32.atomic.rmw.cmpxchg (local.get $m) (i32.const 0) (i32.const 1))))
      (drop (memory.atomic.wait32 (local.get $m) (i32.const 1) (i64.const -1)))
      (br $retry)))
  (func $unlock (export "unlock") (param $m i32)
    (i32.atomic.store (local.get $m) (i32.const 0))
    (drop (memory.atomic.notify (local.get $m) (i32.const 1))))
  (func $wait64 (export "wait64") (param $p i32) (param $v i64) (result i32)
    (atomic.fence)
    (drop (i64.atomic.rmw32.cmpxchg_u offset=8 (local.get $p) (i64.const 0) (local.get $v)))
    (memory.atomic.wait64 offset=8 (local.get $p) (local.get $v) (i64.const 1000000)))
)
