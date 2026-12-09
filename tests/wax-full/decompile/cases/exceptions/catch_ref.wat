;; catch_ref delivers both the payload and the exnref: a handler inspects the
;; error code and either swallows it or rethrows the original exception.
(module
  (tag $error (param i32 i64))

  (func $risky (export "risky") (param $code i32)
    (throw $error (local.get $code) (i64.const 0x1234)))

  (func $retry_once (export "retry_once") (param $code i32) (result i64)
    (local $exn exnref)
    (local $info i64)
    (block $caught (result i32 i64 exnref)
      (try_table (catch_ref $error $caught)
        (call $risky (local.get $code)))
      (return (i64.const 0)))
    (local.set $exn)
    (local.set $info)
    (if (i32.eq (i32.const 7))
      (then (throw_ref (local.get $exn))))
    (local.get $info)))
