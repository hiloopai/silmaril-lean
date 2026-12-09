(module
  (type $bytes (array (mut i8)))
  (@string $greeting "hi")
  (@if (and $debug (not $release))
    (@then (func $log (export "log") (result i32) (i32.const 1)))
    (@else (func $log (export "log") (result i32) (i32.const 0))))
  (func $main (export "main") (result i32) (call $log)))
