;; A try/finally lowering that parks the in-flight exception in a nullable
;; exnref global, runs the finalizer, then rethrows it if one is pending.
(module
  (import "env" "body" (func $body))
  (import "env" "finalizer" (func $finalizer))
  (global $pending (mut exnref) (ref.null exn))

  (func $try_finally (export "try_finally")
    (block $done
      (global.set $pending
        (block $pad (result exnref)
          (try_table (catch_all_ref $pad)
            (call $body))
          (br $done))))
    (call $finalizer)
    (block $none
      (br_on_null $none (global.get $pending))
      (global.set $pending (ref.null exn))
      (throw_ref)))

  (func $has_pending (export "has_pending") (result i32)
    (i32.eqz (ref.is_null (global.get $pending)))))
