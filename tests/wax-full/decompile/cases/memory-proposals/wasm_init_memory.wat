;; The __wasm_init_memory start function wasm-ld emits for a threaded module on an imported shared memory.
(module
  (import "env" "memory" (memory $mem 2 256 shared))
  (data $.tdata "\2a\00\00\00")
  (data $.rodata "pthread\00")
  (func $__wasm_init_memory
    (block $drop
      (block $wait
        (block $init
          (br_table $init $wait $drop
            (i32.atomic.rmw.cmpxchg (i32.const 1024) (i32.const 0) (i32.const 1))))
        (memory.init $.tdata (i32.const 1040) (i32.const 0) (i32.const 4))
        (memory.init $.rodata (i32.const 1056) (i32.const 0) (i32.const 8))
        (i32.atomic.store (i32.const 1024) (i32.const 2))
        (drop (memory.atomic.notify (i32.const 1024) (i32.const -1)))
        (br $drop))
      (drop (memory.atomic.wait32 (i32.const 1024) (i32.const 1) (i64.const -1)))
      (return))
    (data.drop $.tdata)
    (data.drop $.rodata))
  (start $__wasm_init_memory)
)
