;; Splat, extract_lane (signed and unsigned) and replace_lane in every shape.
(module
  (func $splats (export "splats") (param $b i32) (param $h i32) (param $w i32) (param $d i64) (param $f f32) (param $g f64) (result i32)
    (local $v v128)
    (i8x16.extract_lane_s 15 (i8x16.splat (local.get $b)))
    (i8x16.extract_lane_u 0 (i8x16.splat (local.get $b)))
    i32.add
    (i16x8.extract_lane_s 7 (i16x8.splat (local.get $h)))
    i32.add
    (i16x8.extract_lane_u 3 (i16x8.splat (local.get $h)))
    i32.add
    (i32x4.extract_lane 2 (i32x4.splat (local.get $w)))
    i32.add
    (i32.wrap_i64 (i64x2.extract_lane 1 (i64x2.splat (local.get $d))))
    i32.add
    (i32.trunc_f32_s (f32x4.extract_lane 3 (f32x4.splat (local.get $f))))
    i32.add
    (i32.trunc_f64_s (f64x2.extract_lane 0 (f64x2.splat (local.get $g))))
    i32.add)
  (func $replace (export "replace") (param $v v128) (result v128)
    (local.get $v)
    (i8x16.replace_lane 1 (i32.const 7))
    (i16x8.replace_lane 2 (i32.const -1))
    (i32x4.replace_lane 3 (i32.const 99))
    (i64x2.replace_lane 0 (i64.const 5))
    (f32x4.replace_lane 1 (f32.const 0.25))
    (f64x2.replace_lane 1 (f64.const -2.5)))
)
