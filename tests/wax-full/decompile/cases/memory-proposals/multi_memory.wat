;; Two memories: loads and stores name the memory, and memory.copy moves between them.
(module
  (memory $main 1)
  (memory $scratch 2 4)
  (func $stage (export "stage") (param $p i32) (param $n i32)
    (memory.copy $scratch $main (i32.const 0) (local.get $p) (local.get $n)))
  (func $commit (export "commit") (param $p i32) (param $n i32)
    (memory.copy $main $scratch (local.get $p) (i32.const 0) (local.get $n)))
  (func $mix (export "mix") (param $p i32) (result i32)
    (i32.store $scratch offset=8 (local.get $p) (i32.load $main (local.get $p)))
    (f64.store $main (local.get $p) (f64.load $scratch offset=16 (local.get $p)))
    (i32.add (memory.size $scratch) (memory.grow $main (i32.const 1))))
)
