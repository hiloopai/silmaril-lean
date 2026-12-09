(type $ft0 (func (result i32)))
(type $k0 (cont $ft0))
(type $ft1 (func (param i32) (result i32)))
(type $k1 (cont $ft1))
(rec (type $fsw (func (param (ref $k2)) (result i32))) (type $k2 (cont $fsw)))
(tag $yield (param i32) (result i32))
(tag $myexn (param i32))
(tag $e0)
(tag $sw (result i32))
(func $nested_div (param $e exnref) (result i32)
  i32.const 1
  block $h (result i32)
    local.get $e
    throw_ref
  end
  i32.add
)
(func $let_try (param $k i32) (result i32)
  (local $y i32)
  try_table (result i32)
    (catch $myexn 0)
    local.get $k
  end
  local.set $y
  local.get $y
)
(func $resume_plus (param $c (ref $k0)) (result i32)
  local.get $c
  resume $k0
  i32.const 1
  i32.add
)
(func $let_legacy (param $k i32) (result i32)
  (local $y i32)
  try (result i32)
    local.get $k
  catch_all
    i32.const 0
  end
  local.set $y
  local.get $y
  i32.const 1
  i32.add
)
