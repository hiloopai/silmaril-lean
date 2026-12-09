(module
  (func (export "sext") (param i32 i64) (result i64)
    (i64.add
      (i64.extend_i32_s (i32.add (i32.extend8_s (local.get 0)) (i32.extend16_s (local.get 0))))
      (i64.add (i64.extend8_s (local.get 1))
        (i64.add (i64.extend16_s (local.get 1)) (i64.extend32_s (local.get 1))))))
  (func (export "sat") (param f32 f64) (result i64)
    (i64.add
      (i64.extend_i32_u (i32.add (i32.trunc_sat_f32_s (local.get 0)) (i32.trunc_sat_f64_u (local.get 1))))
      (i64.add (i64.trunc_sat_f32_u (local.get 0)) (i64.trunc_sat_f64_s (local.get 1))))))
