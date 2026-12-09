;; A three-level class hierarchy in the Kotlin/Wasm and dart2wasm shape:
;; non-final supertypes with width subtyping, a final leaf, and methods taking
;; the base type, so upcasts are implicit and downcasts explicit.
(module
  (rec
    (type $Any (sub (struct (field $hash (mut i32)))))
    (type $Shape (sub $Any (struct (field $hash (mut i32)) (field $sides i32))))
    (type $Rect (sub final $Shape
      (struct (field $hash (mut i32)) (field $sides i32) (field $w f32) (field $h f32)))))

  (func $hash (export "hash") (param $o (ref $Any)) (result i32)
    (struct.get $Any $hash (local.get $o)))

  (func $sides (param $s (ref $Shape)) (result i32)
    (struct.get $Shape $sides (local.get $s)))

  (func $area (export "area") (param $o (ref $Any)) (result f32)
    (local $r (ref $Rect))
    (local.set $r (ref.cast (ref $Rect) (local.get $o)))
    (f32.mul (struct.get $Rect $w (local.get $r)) (struct.get $Rect $h (local.get $r))))

  (func $square (export "square") (param $side f32) (result i32)
    (local $r (ref $Rect))
    (local.set $r (struct.new $Rect (i32.const 0) (i32.const 4) (local.get $side) (local.get $side)))
    (struct.set $Any $hash (local.get $r) (i32.const 17))
    (i32.add (call $hash (local.get $r)) (call $sides (local.get $r)))))
