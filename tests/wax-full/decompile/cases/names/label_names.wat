(module
  (func $search (export "search") (param $n i32) (result i32)
    (local $i i32)
    (block $found (result i32)
      (block $not_found
        (loop $next
          (br_if $not_found (i32.ge_u (local.get $i) (local.get $n)))
          (if $hit (i32.eq (i32.mul (local.get $i) (local.get $i)) (local.get $n))
            (then (br $found (local.get $i))))
          (local.set $i (i32.add (local.get $i) (i32.const 1)))
          (br $next)))
      (i32.const -1))))
