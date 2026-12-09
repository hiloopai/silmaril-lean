(type $ft0 (func (result i32)))
(type $k0 (cont $ft0))
(type $ft1 (func (param i32) (result i32)))
(type $k1 (cont $ft1))
(tag $yield (param i32) (result i32))
(tag $myexn (param i32))
(tag $e0)
(tag $sw (result i32))
(func $catch_2 (param $x i32) (result i32)
  block $h (result i32)
    try_table
      (catch $myexn $h)
      local.get $x
      throw $myexn
    end
    i32.const 0
  end
)
(func $catch_ref (param $x i32) (result i32 (ref exn))
  block $h (result i32 (ref exn))
    try_table
      (catch_ref $myexn $h)
      local.get $x
      throw $myexn
    end
    throw $e0
  end
)
(func $catch_all (param $x i32) (result i32)
  block $h
    try_table
      (catch_all $h)
      throw $e0
    end
    throw $e0
  end
  i32.const 1
)
(func $catch_all_ref (result (ref exn))
  block $h (result (ref exn))
    try_table
      (catch_all_ref $h)
      throw $e0
    end
    throw $e0
  end
)
(func $legacy (param $k i32) (result i32)
  try (result i32)
    local.get $k
  catch $myexn
  catch $e0
    i32.const 1
  catch_all
    i32.const 0
  end
)
(func $rethrow (param $e (ref exn))
  local.get $e
  throw_ref
)
(func $on_label (param $c (ref $k0)) (result i32 (ref $k1))
  block $h (result i32 (ref $k1))
    local.get $c
    resume $k0 (on $yield $h)
    throw $e0
  end
)
(func $on_switch (param $c (ref $k0)) (result i32)
  local.get $c
  resume $k0 (on $sw switch)
)
(func $rt_on (param $c (ref $k0)) (result i32 (ref $k1))
  block $h (result i32 (ref $k1))
    i32.const 3
    local.get $c
    resume_throw $k0 $myexn (on $yield $h)
    throw $e0
  end
)
(func $rtr_on (param $c (ref $k0)) (param $e exnref) (result i32)
  local.get $e
  local.get $c
  resume_throw_ref $k0 (on $sw switch)
)
