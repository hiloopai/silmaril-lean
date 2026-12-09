;; Legacy try ... delegate forwarding to an outer handler (documented as rejected).
(module
  (tag $e)
  (import "env" "work" (func $work))

  (func $run (export "run") (result i32)
    try (result i32)
      try
        call $work
      delegate 0
      i32.const 0
    catch $e
      i32.const 1
    end))
