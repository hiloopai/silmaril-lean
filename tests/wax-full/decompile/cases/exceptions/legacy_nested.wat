;; Nested legacy try blocks without a value: an inner handler for one tag
;; inside an outer catch_all-only handler.
(module
  (tag $e1)
  (tag $e2 (param i64))
  (import "env" "work" (func $work))
  (import "env" "log" (func $log (param i64)))

  (func $run (export "run")
    try
      try
        call $work
      catch $e2
        call $log
      catch $e1
      end
    catch_all
      i64.const -1
      call $log
    end))
