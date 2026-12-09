;; memory64 bulk operations and a passive segment initialized at an i64 address.
(module
  (memory i64 2)
  (data $init "hello, memory64")
  (func $setup (export "setup") (param $dst i64)
    (memory.init $init (local.get $dst) (i32.const 0) (i32.const 15))
    (data.drop $init)
    (memory.fill (i64.const 0x10000) (i32.const 0) (i64.const 256))
    (memory.copy (i64.const 0x10100) (local.get $dst) (i64.const 15)))
)
