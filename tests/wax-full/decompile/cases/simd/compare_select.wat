;; Comparisons feed bitselect, and the mask reductions any_true/all_true/bitmask.
(module
  (func $clamp_gt (export "clamp_gt") (param $v v128) (param $lim v128) (result v128)
    (v128.bitselect (local.get $lim) (local.get $v) (i32x4.gt_s (local.get $v) (local.get $lim))))
  (func $fmin (export "fmin") (param $a v128) (param $b v128) (result v128)
    (v128.bitselect (local.get $a) (local.get $b) (f32x4.lt (local.get $a) (local.get $b))))
  (func $has_zero_byte (export "has_zero_byte") (param $v v128) (result i32)
    (v128.any_true (i8x16.eq (local.get $v) (v128.const i64x2 0 0))))
  (func $all_le (export "all_le") (param $a v128) (param $b v128) (result i32)
    (i32.and
      (i16x8.all_true (i16x8.le_u (local.get $a) (local.get $b)))
      (i64x2.all_true (i64x2.ge_s (local.get $a) (local.get $b)))))
  (func $mask (export "mask") (param $v v128) (result i32)
    (i8x16.bitmask (local.get $v))
    (i16x8.bitmask (local.get $v))
    i32.or
    (i32x4.bitmask (local.get $v))
    i32.or
    (i64x2.bitmask (f64x2.ne (local.get $v) (local.get $v)))
    i32.or)
)
