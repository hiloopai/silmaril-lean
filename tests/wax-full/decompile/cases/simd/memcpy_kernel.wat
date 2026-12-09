;; A memcpy that moves 16-byte blocks with v128.load/store and finishes byte by byte.
(module
  (memory (export "memory") 1)
  (func $memcpy (export "memcpy") (param $dst i32) (param $src i32) (param $len i32) (result i32)
    (local $d i32)
    (local.set $d (local.get $dst))
    (block $big_done
      (loop $big
        (br_if $big_done (i32.lt_u (local.get $len) (i32.const 16)))
        (v128.store align=1 (local.get $d) (v128.load align=1 (local.get $src)))
        (local.set $d (i32.add (local.get $d) (i32.const 16)))
        (local.set $src (i32.add (local.get $src) (i32.const 16)))
        (local.set $len (i32.sub (local.get $len) (i32.const 16)))
        (br $big)))
    (block $small_done
      (loop $small
        (br_if $small_done (i32.eqz (local.get $len)))
        (i32.store8 (local.get $d) (i32.load8_u (local.get $src)))
        (local.set $d (i32.add (local.get $d) (i32.const 1)))
        (local.set $src (i32.add (local.get $src) (i32.const 1)))
        (local.set $len (i32.sub (local.get $len) (i32.const 1)))
        (br $small)))
    (local.get $dst))
)
