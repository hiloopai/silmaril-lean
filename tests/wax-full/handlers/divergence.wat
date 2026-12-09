(type $ft0 (func (result i32)))
(type $k0 (cont $ft0))
(type $ft1 (func (param i32) (result i32)))
(type $k1 (cont $ft1))
(rec (type $fsw (func (param (ref $k2)) (result i32))) (type $k2 (cont $fsw)))
(tag $yield (param i32) (result i32))
(tag $myexn (param i32))
(tag $e0)
(tag $sw (result i32))
(func $trailing (param $x i32) (result i32)
  block $h (result i32)
    local.get $x
    throw $e0
  end
)
(func $dead (param $x i32) (result i32)
  block $h (result i32)
    throw $e0
    local.get $x
  end
)
(func $handler_diverges (param $k i32) (result i32)
  try (result i32)
    local.get $k
  catch $myexn
    throw $e0
  end
)
(func $inferred (param $x i32) (result i32)
  try_table (result i32)
    local.get $x
  end
)
