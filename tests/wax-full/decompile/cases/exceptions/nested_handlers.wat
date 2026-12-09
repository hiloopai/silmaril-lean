;; Nested handlers: an inner try_table catches one tag and lets another
;; escape to an outer handler with two clauses, one of them catching all.
(module
  (tag $not_found (param i32))
  (tag $io_error)
  (import "fs" "open" (func $fs_open (param i32) (result i32)))

  (func $open_or_default (export "open_or_default") (param $path i32) (result i32)
    (block $any
      (block $io
        (try_table (catch $io_error $io) (catch_all $any)
          (block $missing (result i32)
            (try_table (catch $not_found $missing)
              (return (call $fs_open (local.get $path))))
            (unreachable))
          (drop)
          (return (call $fs_open (i32.const 0)))))
      (return (i32.const -2)))
    (i32.const -1)))
