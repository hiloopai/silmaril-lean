;; Saturating byte and halfword arithmetic, as in a pixel blend loop body.
(module
  (func $blend (export "blend") (param $dst v128) (param $src v128) (param $bias v128) (result v128)
    (i8x16.add_sat_u (local.get $dst) (local.get $src))
    (i8x16.sub_sat_u (local.get $bias))
    (i16x8.add_sat_s (local.get $src))
    (i16x8.sub_sat_s (local.get $bias))
    (i8x16.sub_sat_s (local.get $dst))
    (i16x8.add_sat_u (local.get $src)))
)
