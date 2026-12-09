;; A round-robin scheduler keeping continuations in a GC array run queue,
;; with two handler clauses (yield and spawn) on one resume.
(module
  (type $thread_fn (func))
  (type $thread (cont $thread_fn))
  (type $queue (array (mut (ref null $thread))))
  (tag $yield)
  (tag $spawn (param (ref $thread)))
  (global $q (mut (ref $queue)) (array.new_default $queue (i32.const 16)))
  (global $head (mut i32) (i32.const 0))
  (global $tail (mut i32) (i32.const 0))

  (func $enqueue (param $t (ref null $thread))
    (array.set $queue (global.get $q) (i32.and (global.get $tail) (i32.const 15)) (local.get $t))
    (global.set $tail (i32.add (global.get $tail) (i32.const 1))))

  (func $dequeue (result (ref null $thread))
    (if (result (ref null $thread)) (i32.eq (global.get $head) (global.get $tail))
      (then (ref.null nocont))
      (else
        (array.get $queue (global.get $q) (i32.and (global.get $head) (i32.const 15)))
        (global.set $head (i32.add (global.get $head) (i32.const 1))))))

  (func $run (export "run") (param $main (ref $thread))
    (local $next (ref null $thread))
    (call $enqueue (local.get $main))
    (loop $schedule
      (local.set $next (call $dequeue))
      (br_if 1 (ref.is_null (local.get $next)))
      (block $on_yield (result (ref $thread))
        (block $on_spawn (result (ref $thread) (ref $thread))
          (resume $thread (on $yield $on_yield) (on $spawn $on_spawn) (local.get $next))
          (br $schedule))
        (call $enqueue)
        (call $enqueue)
        (br $schedule))
      (call $enqueue)
      (br $schedule))))
