;; Several recursion groups: a mutually recursive tree/forest pair, two
;; structurally identical singleton types that must stay distinct, and a
;; group whose function type refers back into the group.
(module
  (rec
    (type $tree (struct (field $label i32) (field $children (ref $forest))))
    (type $forest (array (ref null $tree))))
  (type $meters (struct (field f64)))
  (type $seconds (struct (field f64)))
  (rec
    (type $visitor (func (param (ref $tree) (ref $acc))))
    (type $acc (struct (field (mut i32)) (field (ref $visitor)))))

  (func $size (export "size") (param $t (ref $tree)) (result i32)
    (array.len (struct.get $tree $children (local.get $t))))

  (func $leaf (export "leaf") (param $label i32) (result (ref $tree))
    (struct.new $tree (local.get $label) (array.new_fixed $forest 0)))

  (func $speed (export "speed") (param $d (ref $meters)) (param $t (ref $seconds)) (result f64)
    (f64.div (struct.get $meters 0 (local.get $d)) (struct.get $seconds 0 (local.get $t))))

  (func $visit (export "visit") (param $t (ref $tree)) (param $a (ref $acc))
    (call_ref $visitor (local.get $t) (local.get $a)
      (struct.get $acc 1 (local.get $a)))))
