(module
  (type $cb (func (param i32)))
  (func $maybe_call (export "maybe_call") (param $f (ref null $cb)) (param $x i32) (result i32)
    (block $none
      (call_ref $cb (local.get $x) (br_on_null $none (local.get $f)))
      (return (i32.const 1)))
    (i32.const 0))
  (func $unwrap_or (param $f (ref null $cb)) (param $d (ref $cb)) (result (ref $cb))
    (block $some (result (ref $cb))
      (br_on_non_null $some (local.get $f))
      (local.get $d))))
