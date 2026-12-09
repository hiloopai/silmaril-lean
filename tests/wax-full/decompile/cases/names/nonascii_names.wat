(module
  (global $"π" f64 (f64.const 3.141592653589793))
  (func $"café" (export "café") (param $"λ" f64) (result f64)
    (f64.mul (global.get $"π") (local.get $"λ")))
  (func $"名前" (param $"δx" i32) (result i32)
    (i32.mul (local.get $"δx") (i32.const 2))))
