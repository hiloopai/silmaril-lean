;; Legacy rethrow from inside a catch_all handler (documented as rejected).
(module
  (import "env" "work" (func $work))
  (import "env" "cleanup" (func $cleanup))

  (func $run (export "run")
    try
      call $work
    catch_all
      call $cleanup
      rethrow 0
    end))
