;; Symmetric coroutines: two tasks hand control to each other directly with
;; switch, under a resume that installs a switch handler for the tag.
(module
  (rec
    (type $task_fn (func (param (ref null $task))))
    (type $task (cont $task_fn)))
  (tag $swap)
  (global $trace (mut i32) (i32.const 0))
  (elem declare func $ping $pong)

  (func $log (param $x i32)
    (global.set $trace (i32.add (i32.mul (global.get $trace) (i32.const 10)) (local.get $x))))

  (func $ping (type $task_fn) (param $peer (ref null $task))
    (call $log (i32.const 1))
    (local.set $peer (switch $task $swap (local.get $peer)))
    (call $log (i32.const 3)))

  (func $pong (type $task_fn) (param $peer (ref null $task))
    (call $log (i32.const 2))
    (drop (switch $task $swap (local.get $peer))))

  (func $run (export "run") (result i32)
    (resume $task (on $swap switch)
      (cont.new $task (ref.func $pong))
      (cont.new $task (ref.func $ping)))
    (global.get $trace)))
