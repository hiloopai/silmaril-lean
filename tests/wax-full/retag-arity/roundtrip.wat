(module
  (func $a (result i32 i32) (block (result i32 i32) (unreachable)))
  (func $b (result i32 i32) (loop (result i32 i32) (unreachable)))
  (func $c (param i32) (result i32 i32) (if (result i32 i32) (local.get 0) (then (unreachable)) (else (i32.const 1) (i32.const 2))))
  (func $d (result i32) (block (result i32) (unreachable)))
  (func $e (result i32 i32) (block (result i32 i32) (return (i32.const 1) (i32.const 2)))))
