(type $point (sub (struct (field $x i32) (field $y (mut i32)))))
(type $point3
  (sub final $point
    (struct (field $x i32) (field $y (mut i32)) (field $z i64)))
)
(type $other (sub (struct (field $q i32))))
(func $j1 (param $c i32) (param $a (ref $point3)) (param $b (ref null $other))
  (local $x structref)
  (local.set $x
    (if (result structref) (local.get $c)
      (then (local.get $a))
      (else (local.get $b))))
)
(func $j2 (param $c i32) (param $a (ref $point3)) (param $b (ref $point))
  (local $x (ref $point))
  (local.set $x
    (if (result (ref $point)) (local.get $c)
      (then (local.get $a))
      (else (local.get $b))))
)
(func $j3 (param $c i32) (param $a (ref $point3))
  (local $x (ref null $point3))
  (local.set $x
    (if (result (ref null $point3)) (local.get $c)
      (then (local.get $a))
      (else (ref.null $point3))))
)
(func $j4 (param $c i32) (param $a (ref $point3)) (param $b (ref i31))
  (local $x (ref eq))
  (local.set $x
    (if (result (ref eq)) (local.get $c)
      (then (local.get $a))
      (else (local.get $b))))
)
