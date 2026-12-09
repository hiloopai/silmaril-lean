(rec
  (type $obj (descriptor $obj_desc) (struct (field $x i32)))
  (type $obj_desc (describes $obj) (struct))
)
(func $b1
  (param $a (ref any)) (param $d (ref (exact $obj_desc)))
  (result (ref (exact $obj)))
  (block $l (result (ref (exact $obj)))
    (drop
      (br_on_cast_desc_eq $l (ref any) (ref (exact $obj)) (local.get $a)
        (local.get $d)))
    (unreachable))
)
(func $b2 (param $a anyref) (param $d (ref $obj_desc)) (result anyref)
  (block $l (result anyref)
    (drop
      (br_on_cast_desc_eq_fail $l anyref (ref null $obj) (local.get $a)
        (local.get $d)))
    (unreachable))
)
