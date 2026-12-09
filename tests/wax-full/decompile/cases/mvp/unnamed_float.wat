(module
  (func (param f32 f32 f32) (result f32)
    (f32.add (f32.mul (local.get 0) (local.get 1)) (local.get 2)))
  (func (param f64) (result f64)
    (f64.div (f64.trunc (local.get 0)) (f64.max (f64.ceil (local.get 0)) (f64.const 0x1p-3))))
  (export "fma" (func 0))
  (export "q" (func 1)))
