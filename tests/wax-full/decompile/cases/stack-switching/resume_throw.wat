;; Cancelling a suspended coroutine: the scheduler resumes it by raising a
;; cancellation exception at its suspension point, which the coroutine
;; catches to run its cleanup; resume_throw_ref re-raises a captured exnref.
(module
  (type $co_fn (func))
  (type $co (cont $co_fn))
  (tag $pause)
  (tag $cancelled (param i32))
  (import "env" "cleanup" (func $cleanup (param i32)))

  (func $cancel (export "cancel") (param $k (ref $co)) (param $reason i32)
    (block $paused_again (result (ref $co))
      (resume_throw $co $cancelled (on $pause $paused_again)
        (local.get $reason) (local.get $k))
      (return))
    (drop))

  (func $forward (export "forward") (param $k (ref $co)) (param $e exnref)
    (resume_throw_ref $co (local.get $e) (local.get $k)))

  (func $body (export "body")
    (block $on_cancel (result i32)
      (try_table (catch $cancelled $on_cancel)
        (suspend $pause))
      (return))
    (call $cleanup)))
