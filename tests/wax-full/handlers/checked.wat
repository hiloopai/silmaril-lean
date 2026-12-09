(type $ft0 (func (result i32)))
(type $k0 (cont $ft0))
(type $ft1 (func (param i32) (result i32)))
(type $k1 (cont $ft1))
(rec (type $fsw (func (param (ref $k2)) (result i32))) (type $k2 (cont $fsw)))
(tag $yield (param i32) (result i32))
(tag $myexn (param i32))
(tag $e0)
(tag $sw (result i32))
(func $ctt (param $k i32) (result i32)
  (local $y i32)
  try_table (result i32)
    i32.const 1
    return
  end
  local.set $y
  local.get $y
)
(func $ctl (param $k i32) (result i32)
  (local $y i32)
  try (result i32)
    i32.const 1
    return
  catch_all
    i32.const 2
    return
  end
  local.set $y
  local.get $y
)
(func $ctc (param $k i32) (result i32)
  (local $y i32)
  block $join (result i32)
    block $catch
      try_table (result i32)
        (catch_all $catch)
        i32.const 1
        return
      end
      br $join
    end
    i32.const 2
    return
  end
  local.set $y
  local.get $y
)
(func $ctv (param $k i32) (result i32)
  (local $y i32)
  block $join (result i32)
    block $catch
      try_table (result i32)
        (catch $e0 $catch)
        local.get $k
      end
      br $join
    end
    i32.const 0
  end
  local.set $y
  local.get $y
)
