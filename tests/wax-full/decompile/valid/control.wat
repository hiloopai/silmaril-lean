(module
  (func $f (export "f") (param i32) (result i32)
    (local i32)
    block $out
      loop $top
        local.get 1 local.get 0 i32.ge_s br_if $out
        local.get 1 i32.const 1 i32.add local.set 1
        br $top
      end
    end
    block
      block
        local.get 0
        br_table 0 1 0
      end
    end
    local.get 0
    local.get 0
    if (result i32)
      i32.const 1
    else
      local.get 0 i32.const 3 i32.const 4 local.get 0 select
      return
    end
    i32.add
    local.get 0 if local.get 0 drop end
    local.get 0 i32.eqz if nop else unreachable end)
  (func (export "dead") (result i32)
    i32.const 1
    return
    i32.add
    drop
    unreachable
    i32.add)
)
