(module
  (func $1x (param $0 i32) (param $2nd i32) (result i32)
    (i32.add (local.get $0) (local.get $2nd)))
  (func $42 (export "answer") (result i32)
    (call $1x (i32.const 40) (i32.const 2))))
