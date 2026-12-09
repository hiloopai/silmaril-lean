;; The LLVM shape for a C++ throw caught by type: a tag carrying a pointer,
;; a try_table whose catch clause branches to a block taking the payload.
(module
  (tag $cpp_exception (param i32))
  (memory 1)

  (func $may_throw (param $x i32)
    (if (i32.lt_s (local.get $x) (i32.const 0))
      (then (throw $cpp_exception (local.get $x)))))

  (func $guarded (export "guarded") (param $x i32) (result i32)
    (block $handler (result i32)
      (try_table (catch $cpp_exception $handler)
        (call $may_throw (local.get $x)))
      (return (local.get $x)))
    (i32.store (i32.const 0))
    (i32.const -1)))
