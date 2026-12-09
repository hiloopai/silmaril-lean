(module
  (import "host" "describe" (func $describe (param externref) (result i32)))
  (func $is_set (export "is_set") (param $r externref) (result i32)
    (i32.eqz (ref.is_null (local.get $r))))
  (func $or_default (export "or_default") (param $a externref) (param $b externref) (result externref)
    (select (result externref) (local.get $a) (local.get $b) (call $is_set (local.get $a))))
  (func $call_or_zero (param $f funcref) (result i32)
    (if (result i32) (ref.is_null (local.get $f))
      (then (i32.const 0))
      (else (drop (ref.as_non_null (local.get $f))) (i32.const 1))))
  (func (export "probe") (result i32)
    (i32.add
      (call $describe (ref.null extern))
      (call $call_or_zero (ref.null func)))))
