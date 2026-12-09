;; A nested br_on_cast ladder dispatching on the runtime type of a value: the
;; scrutinee is threaded through the innermost block, each arm binds the
;; narrowed value to a local, and the default follows the escape block.
(module
  (type $box (struct (field i32)))
  (type $pair (struct (field i32) (field i32)))

  (func $classify (export "classify") (param $v (ref null eq)) (result i32)
    (local $p (ref $pair)) (local $b (ref $box)) (local $i (ref i31))
    (block $escape
      (block $on_null
        (block $on_pair (result (ref $pair))
          (block $on_box (result (ref $box))
            (block $on_i31 (result (ref i31))
              (local.get $v)
              (br_on_cast $on_i31 (ref null eq) (ref i31))
              (br_on_cast $on_box (ref null eq) (ref $box))
              (br_on_cast $on_pair (ref null eq) (ref $pair))
              (br_on_null $on_null)
              (drop)
              (br $escape))
            (local.set $i)
            (return (i31.get_s (local.get $i))))
          (local.set $b)
          (return (struct.get $box 0 (local.get $b))))
        (local.set $p)
        (return (i32.add (struct.get $pair 0 (local.get $p))
                         (struct.get $pair 1 (local.get $p)))))
      (return (i32.const -2)))
    (i32.const -1)))
