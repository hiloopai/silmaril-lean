;; An async/await lowering: a tag with a result type suspends with a request
;; and receives the answer when the scheduler resumes it with a value.
(module
  (type $task_fn (func (param i32) (result i32)))
  (type $task (cont $task_fn))
  (tag $await (param i32) (result i32))
  (elem declare func $fetch_twice)

  (func $fetch_twice (param $url i32) (result i32)
    (i32.add
      (suspend $await (local.get $url))
      (suspend $await (i32.add (local.get $url) (i32.const 1)))))

  (func $run (export "run") (param $url i32) (result i32)
    (local $k (ref $task))
    (local $request i32)
    (local.set $k (cont.new $task (ref.func $fetch_twice)))
    (local.set $request (local.get $url))
    (loop $step (result i32)
      (block $on_await (result i32 (ref $task))
        (return (resume $task (on $await $on_await)
          (i32.mul (local.get $request) (i32.const 100)) (local.get $k))))
      (local.set $k)
      (local.set $request)
      (br $step))))
