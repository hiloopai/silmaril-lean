;; Memories with a one-byte page size, as for small embedded targets.
(module
  (memory $tiny 256 1024 (pagesize 1))
  (memory $regular 1 (pagesize 65536))
  (func $size (export "size") (result i32)
    (memory.size $tiny))
  (func $grow (export "grow") (param $bytes i32) (result i32)
    (memory.grow $tiny (local.get $bytes)))
  (func $last_byte (export "last_byte") (result i32)
    (i32.load8_u $tiny (i32.sub (memory.size $tiny) (i32.const 1))))
)
