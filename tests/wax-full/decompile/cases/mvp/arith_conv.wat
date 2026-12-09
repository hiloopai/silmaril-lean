(module
  (func $mix (export "mix") (param $a i32) (param $b i64) (param $x f32) (param $y f64) (result f64)
    (local $t i64)
    (local.set $t (i64.add (i64.extend_i32_s (local.get $a)) (local.get $b)))
    (local.set $t (i64.rotl (i64.xor (local.get $t) (i64.const 0x9e3779b97f4a7c15)) (i64.const 13)))
    (f64.add
      (f64.mul (f64.convert_i64_s (local.get $t)) (f64.promote_f32 (local.get $x)))
      (f64.copysign (f64.sqrt (f64.abs (local.get $y))) (local.get $y))))
  (func $bits (export "bits") (param f32) (result i32)
    (i32.or
      (i32.shr_u (i32.reinterpret_f32 (local.get 0)) (i32.const 23))
      (i32.trunc_f32_s (f32.nearest (local.get 0)))))
  (func $narrow (export "narrow") (param f64) (result f32 i32 i64)
    (f32.demote_f64 (local.get 0))
    (i32.wrap_i64 (i64.trunc_f64_u (f64.floor (local.get 0))))
    (i64.reinterpret_f64 (f64.neg (local.get 0))))
  (func $cmp (param i32 i32) (result i32)
    (i32.and (i32.lt_s (local.get 0) (local.get 1))
             (i32.ge_u (i32.clz (local.get 0)) (i32.popcnt (local.get 1))))))
