(module
  (import "env" "__indirect_function_table" (table $itab 2 funcref))
  (import "env" "callback" (func $cb (param i32)))
  (table $local (export "local_table") 1 externref)
  (func $register (export "register") (param $slot i32) (param $obj externref)
    (table.set $local (i32.const 0) (local.get $obj))
    (call_indirect $itab (param i32) (local.get $slot) (local.get $slot)))
  (elem (table $itab) (i32.const 0) funcref (ref.func $cb) (ref.func $register))
  )
