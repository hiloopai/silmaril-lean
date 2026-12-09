(module
  (type $cmp (func (param i32 i32) (result i32)))
  (table 3 3 funcref)
  (elem (i32.const 1) funcref (ref.func $less) (ref.func $greater))
  (func $less (type $cmp) (i32.lt_s (local.get 0) (local.get 1)))
  (func $greater (type $cmp) (i32.gt_s (local.get 0) (local.get 1)))
  (func $pick (export "pick") (param $fp i32) (param $a i32) (param $b i32) (result i32)
    (select (local.get $a) (local.get $b)
      (call_indirect (type $cmp) (local.get $a) (local.get $b) (local.get $fp)))))
