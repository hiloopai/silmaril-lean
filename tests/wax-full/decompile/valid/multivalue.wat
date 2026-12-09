(module
  (func $two (result i32 i64) i32.const 1 i64.const 2)
  (func $eff)
  (func (export "use") (result i64)
    call $two
    call $eff
    i64.const 3 i64.add
    drop
    i64.extend_i32_u
    i32.const 10
    call $eff
    i32.const 20
    i32.add
    i64.extend_i32_s
    i64.add)
)
