(type $ft0 (func (result i32)))
(type $k0 (cont $ft0))
(type $ft1 (func (param i32) (result i32)))
(type $k1 (cont $ft1))
(rec (type $fsw (func (param (ref $k2)) (result i32))) (type $k2 (cont $fsw)))
(tag $yield (param i32) (result i32))
(tag $myexn (param i32))
(tag $e0)
(tag $sw (result i32))
(func $op_resume (param $c (ref $k1)) (result i32)
  try (result i32)
    i32.const 0
    return
  catch_all
    i32.const 1
    return
  end
  local.get $c
  resume $k1
)
(func $op_suspend (result i32)
  try_table (result i32)
    i32.const 2
    return
  end
  suspend $yield
)
(func $op_bind (param $c (ref $k1)) (param $d (ref $k0)) (result (ref $k0))
  try_table (result i32)
    local.get $d
    return
  end
  local.get $c
  cont.bind $k1 $k0
)
(func $op_rthrow (param $c (ref $k0)) (result i32)
  try_table (result i32)
    i32.const 3
    return
  end
  local.get $c
  resume_throw $k0 $myexn
)
