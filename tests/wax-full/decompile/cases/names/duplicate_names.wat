(module
  (func (@name "helper") (param i32) (result i32)
    (i32.add (local.get 0) (i32.const 1)))
  (func (@name "helper") (param i32) (result i32)
    (i32.sub (local.get 0) (i32.const 1)))
  (func $main (export "main") (param (@name "v") i32) (result i32) (local (@name "v") i32)
    (local.set 1 (call 0 (local.get 0)))
    (call 1 (local.get 1))))
