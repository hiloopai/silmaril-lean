(type $ft0 (func (result i32)))
(type $k0 (cont $ft0))
(type $ft1 (func (param i32) (result i32)))
(type $k1 (cont $ft1))
(rec (type $fsw (func (param (ref $k2)) (result i32))) (type $k2 (cont $fsw)))
(tag $yield (param i32) (result i32))
(tag $myexn (param i32))
(tag $e0)
(tag $sw (result i32))

(func $t_suspend (param $x i32) (result i32)
  local.get $x
  suspend $yield
)
(func $t_new (param $f (ref $ft1)) (result (ref $k1))
  local.get $f
  cont.new $k1
)
(func $t_bind (param $c (ref $k1)) (result (ref $k0))
  i32.const 7
  local.get $c
  cont.bind $k1 $k0
)
(func $t_resume (param $c (ref $k0)) (result i32)
  local.get $c
  resume $k0
)
(func $t_resume_args (param $c (ref $k1)) (param $x i32) (result i32)
  local.get $x
  local.get $c
  resume $k1
)
(func $t_resume_throw (param $c (ref $k0)) (result i32)
  i32.const 8
  local.get $c
  resume_throw $k0 $myexn
)
(func $t_resume_throw_ref (param $c (ref $k0)) (param $e exnref) (result i32)
  local.get $e
  local.get $c
  resume_throw_ref $k0
)
(func $t_on (param $c (ref $k0)) (result i32 (ref $k1))
  block $h (result i32 (ref $k1))
    local.get $c
    resume $k0 (on $yield $h) (on $sw switch)
    throw $e0
  end
)
(func $t_switch (param $c (ref $k2)) (result (ref $k2))
  local.get $c
  switch $k2 $sw
)
(func $t_throw (param $x i32)
  local.get $x
  throw $myexn
)
(func $t_rethrow (param $e (ref exn))
  local.get $e
  throw_ref
)
(func $t_try (param $x i32) (result i32)
  block $h (result i32)
    try_table
      (catch $myexn $h)
      local.get $x
      throw $myexn
    end
    i32.const 0
  end
)
(func $t_try_ref (param $x i32) (result i32 (ref exn))
  block $h (result i32 (ref exn))
    try_table
      (catch_ref $myexn $h)
      local.get $x
      throw $myexn
    end
    throw $e0
  end
)
(func $t_try_all (param $x i32) (result i32)
  block $h
    try_table (result i32)
      (catch $e0 $h)
      (catch_all $h)
      local.get $x
    end
    throw $e0
  end
  i32.const 1
)
(func $t_try_all_ref (result (ref exn))
  block $h (result (ref exn))
    try_table
      (catch_all_ref $h)
      throw $e0
    end
    throw $e0
  end
)
(func $t_legacy (param $k i32) (result i32)
  try (result i32)
    local.get $k
  catch $e0
    i32.const 1
  catch_all
    i32.const 0
  end
)
(func $t_struct (param $k i32) (result i32)
  block $join (result i32)
    block $catch_1 (result i32)
      block $catch
        try_table (result i32)
          (catch $e0 $catch)
          (catch $myexn $catch_1)
          local.get $k
        end
        br $join
      end
      i32.const 0
    end
  end
)
