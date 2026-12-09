;; Cleanup landing pads: catch_all_ref captures any exception as an exnref,
;; a destructor runs, and throw_ref resumes unwinding; an exnref local holds
;; the in-flight exception.
(module
  (import "env" "may_throw" (func $may_throw))
  (import "env" "destroy" (func $destroy (param i32)))

  (func $with_cleanup (export "with_cleanup") (param $obj i32)
    (local $exn exnref)
    (local.set $exn
      (block $pad (result exnref)
        (try_table (catch_all_ref $pad)
          (call $may_throw))
        (call $destroy (local.get $obj))
        (return)))
    (call $destroy (local.get $obj))
    (throw_ref (local.get $exn))))
