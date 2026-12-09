;; A catch-everything boundary at an export, returning a status code; the
;; handler block has no payload.
(module
  (import "env" "run" (func $run (param i32) (result i32)))

  (func $safe_run (export "safe_run") (param $job i32) (result i32)
    (block $failed
      (try_table (result i32) (catch_all $failed)
        (call $run (local.get $job)))
      (return))
    (i32.const -1)))
