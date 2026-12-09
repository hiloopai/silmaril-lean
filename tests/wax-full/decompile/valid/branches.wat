(module
  (func (export "brv") (param i32) (result i64)
    block $b (result i64)
      i64.const 7
      local.get 0
      br_if $b
      drop
      i64.const 9
    end)
  (func (export "brt") (param i32) (result i32)
    block $b (result i32)
      i32.const 7
      local.get 0
      br_table $b $b
    end)
  (func (export "ret2") (result i32 i64)
    i32.const 1 i64.const 2 return)
  (func (export "brm") (result i32 i64)
    block $b (result i32 i64)
      i32.const 1 i64.const 2 br $b
    end)
  (func (export "blkp") (param i32) (result i32)
    local.get 0
    block (param i32) (result i32)
      i32.const 1 i32.add
    end
    i32.const 2 i32.add
    local.get 0
    if (param i32) (result i32 i64)
      i64.const 1
    else
      i32.const 3 i32.add i64.const 2
    end
    drop)
)
