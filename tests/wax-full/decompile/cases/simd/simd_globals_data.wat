;; v128 globals with constant initializers, a v128 data segment, and a v128-typed select.
(module
  (memory 1)
  (global $zero v128 (v128.const i64x2 0 0))
  (global $acc (mut v128) (v128.const f32x4 1 2 3 4))
  (data (i32.const 64) "\00\01\02\03\04\05\06\07\08\09\0a\0b\0c\0d\0e\0f")
  (func $pick (export "pick") (param $c i32) (result v128)
    (select (result v128) (global.get $acc) (global.get $zero) (local.get $c)))
  (func $accumulate (export "accumulate")
    (global.set $acc (f32x4.add (global.get $acc) (v128.load (i32.const 64)))))
)
