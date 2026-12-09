(module
  (table $t0 4 funcref)
  (table $t1 4 funcref)
  (func $a) (func $b)
  (elem (i32.const 0) func $a)
  (elem func $a $b)
  (elem (table $t1) (i32.const 1) func $b)
  (elem declare func $b)
  (func (export "f") (result funcref) (ref.func $b)))
