(module
  (type $t (func (param i32) (result i32)))
  (func $fact (export "fact") (type $t) (local $acc i32)
    (local.set $acc (i32.const 1))
    (block $done (loop $l
      (br_if $done (i32.eqz (local.get 0)))
      (local.set $acc (i32.mul (local.get $acc) (local.get 0)))
      (local.set 0 (i32.sub (local.get 0) (i32.const 1)))
      (br $l)))
    (local.get $acc))
  (memory 1) (data (i32.const 8) "hi"))
