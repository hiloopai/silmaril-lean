;; Active data segments targeting a second memory, plus fill/init on that memory.
(module
  (memory $code 1)
  (memory $strings 1)
  (data (memory $strings) (i32.const 16) "error: out of range\00")
  (data (memory $code) (i32.const 0) "\de\ad\be\ef")
  (data $lazy "late")
  (func $reset (export "reset")
    (memory.fill $strings (i32.const 0) (i32.const 0) (i32.const 16))
    (memory.init $strings $lazy (i32.const 4) (i32.const 0) (i32.const 4))
    (data.drop $lazy))
)
