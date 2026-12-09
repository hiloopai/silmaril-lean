;; Legacy exception handling as older Emscripten builds emit it: try with a
;; typed catch receiving the payload and a catch_all fallback.
(module
  (tag $cpp_exception (param i32))
  (import "env" "invoke" (func $invoke (param i32)))
  (global $last_error (mut i32) (i32.const 0))

  (func $call_guarded (export "call_guarded") (param $fp i32) (result i32)
    try (result i32)
      local.get $fp
      call $invoke
      i32.const 0
    catch $cpp_exception
      global.set $last_error
      i32.const 1
    catch_all
      i32.const 2
    end))
