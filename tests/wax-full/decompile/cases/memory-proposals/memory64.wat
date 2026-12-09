;; A 64-bit memory: i64 addresses, offsets above 4 GiB, memory.size/grow in i64 pages.
(module
  (memory $heap i64 1 65536)
  (func $peek (export "peek") (param $p i64) (result i64)
    (i64.load offset=0x100000000 (local.get $p)))
  (func $poke (export "poke") (param $p i64) (param $v i32)
    (i32.store8 offset=7 (local.get $p) (local.get $v))
    (i64.store32 offset=0xfffffffff align=2 (local.get $p) (i64.extend_i32_u (local.get $v))))
  (func $sbrk (export "sbrk") (param $pages i64) (result i64)
    (if (result i64) (i64.eq (memory.grow (local.get $pages)) (i64.const -1))
      (then (i64.const -1))
      (else (i64.mul (memory.size) (i64.const 65536)))))
)
