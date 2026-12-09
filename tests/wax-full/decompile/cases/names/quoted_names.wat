(module
  (func $"quoted name" (export "quoted name") (param $"the input" i32) (result i32)
    (local $"tmp var" i32)
    (local.set $"tmp var" (i32.mul (local.get $"the input") (i32.const 3)))
    (local.get $"tmp var"))
  (func $"with\"quote" (result i32) (call $"quoted name" (i32.const 1)))
  (func $"plain" (result i32) (call $"with\"quote")))
