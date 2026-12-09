(type $point (sub (struct (field $x i32) (field $y (mut i32)))))
(type $point3
  (sub final $point
    (struct (field $x i32) (field $y (mut i32)) (field $z i64)))
)
(func $n1 (param $p (ref null $point)) (result i32)
  (local $q (ref $point))
  (block $l
    (local.set $q (br_on_null $l (local.get $p)))
    (return (struct.get $point $x (local.get $q))))
  (i32.const 0)
)
(func $n2 (param $p (ref null $point)) (result (ref $point))
  (block $l (result (ref $point))
    (br_on_non_null $l (local.get $p))
    (unreachable))
)
