(module
  (memory (export "memory") 1 16)
  (func $copy_words (export "copy_words") (param $dst i32) (param $src i32) (param $n i32)
    (block $done
      (loop $l
        (br_if $done (i32.eqz (local.get $n)))
        (i32.store offset=4 align=2 (local.get $dst) (i32.load offset=4 (local.get $src)))
        (local.set $dst (i32.add (local.get $dst) (i32.const 4)))
        (local.set $src (i32.add (local.get $src) (i32.const 4)))
        (local.set $n (i32.sub (local.get $n) (i32.const 1)))
        (br $l))))
  (func $mixed (export "mixed") (param $p i32) (result i64)
    (i64.store16 offset=2 (local.get $p) (i64.const 0x1234))
    (i32.store8 (local.get $p) (i32.load8_u offset=1 (local.get $p)))
    (f64.store offset=8 align=4 (local.get $p) (f64.load offset=16 (local.get $p)))
    (f32.store align=1 (local.get $p) (f32.const 1.5))
    (i64.add
      (i64.load32_s offset=24 (local.get $p))
      (i64.add (i64.load8_s (local.get $p)) (i64.extend_i32_u (i32.load16_s offset=6 align=1 (local.get $p))))))
  (func $grow (export "grow") (param i32) (result i32)
    (drop (memory.size))
    (memory.grow (local.get 0))))
