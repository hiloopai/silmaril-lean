;; Casts a producer leaves behind after inlining: a non-null upcast, an
;; identity cast and a nullable upcast of an already-typed value, next to a
;; genuine downcast that must stay.
(module
  (type $base (sub (struct (field i32))))
  (type $derived (sub $base (struct (field i32) (field i32))))

  (func $up (export "up") (param $d (ref $derived)) (result i32)
    (struct.get $base 0 (ref.cast (ref $base) (local.get $d))))

  (func $same (export "same") (param $d (ref $derived)) (result i32)
    (struct.get $derived 1 (ref.cast (ref $derived) (local.get $d))))

  (func $up_null (export "up_null") (param $d (ref null $derived)) (result (ref null $base))
    (ref.cast (ref null $base) (local.get $d)))

  (func $down (export "down") (param $b (ref $base)) (result i32)
    (struct.get $derived 1 (ref.cast (ref $derived) (local.get $b)))))
