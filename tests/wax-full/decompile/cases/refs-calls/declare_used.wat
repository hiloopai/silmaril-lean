(module
  (table $t 1 funcref)
  (func $cb)
  (elem $decl declare func $cb)
  (func (export "reset")
    (elem.drop $decl)
    (table.init $t $decl (i32.const 0) (i32.const 0) (i32.const 0))
    (table.set $t (i32.const 0) (ref.func $cb))))
