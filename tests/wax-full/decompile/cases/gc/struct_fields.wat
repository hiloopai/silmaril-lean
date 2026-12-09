;; Struct layouts with packed and mutable fields, as a Kotlin/Wasm-style object
;; header plus payload: new, new_default, get, get_s, get_u and set.
(module
  (type $obj (struct
    (field $flags (mut i8))
    (field $kind i16)
    (field $hash (mut i32))
    (field $value (mut i64))
    (field $next (mut (ref null $obj)))))

  (func $make (export "make") (param $kind i32) (param $v i64) (result (ref $obj))
    (struct.new $obj (i32.const 0) (local.get $kind) (i32.const 0)
      (local.get $v) (ref.null $obj)))

  (func $blank (export "blank") (result (ref $obj))
    (struct.new_default $obj))

  (func $kind_s (export "kind_s") (param $o (ref $obj)) (result i32)
    (struct.get_s $obj $kind (local.get $o)))

  (func $flags_u (export "flags_u") (param $o (ref $obj)) (result i32)
    (struct.get_u $obj $flags (local.get $o)))

  (func $mark (export "mark") (param $o (ref $obj))
    (struct.set $obj $flags (local.get $o)
      (i32.or (struct.get_u $obj $flags (local.get $o)) (i32.const 0x80))))

  (func $link (export "link") (param $a (ref $obj)) (param $b (ref null $obj))
    (struct.set $obj $next (local.get $a) (local.get $b))
    (struct.set $obj $hash (local.get $a)
      (i32.wrap_i64 (struct.get $obj $value (local.get $a)))))

  (func $next_value (export "next_value") (param $o (ref $obj)) (result i64)
    (struct.get $obj $value (struct.get $obj $next (local.get $o)))))
