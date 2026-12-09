(module
  (func $named (param i32) (param $second i32) (result i32)
    (local i64) (local $tail i32)
    (local.set $tail (i32.add (local.get 0) (local.get $second)))
    (local.get $tail))
  (func (param i32) (result i32) (call $named (local.get 0) (i32.const 1)))
  (func $last (export "last") (result i32) (call 1 (i32.const 5))))
