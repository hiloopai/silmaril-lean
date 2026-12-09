;; ref.test and ref.cast to concrete and abstract heap types, nullable and
;; non-nullable, as a dynamic-language runtime uses them for type guards.
(module
  (type $str (array (mut i8)))
  (type $num (struct (field f64)))

  (func $is_string (export "is_string") (param $v anyref) (result i32)
    (ref.test (ref $str) (local.get $v)))

  (func $is_string_or_null (export "is_string_or_null") (param $v anyref) (result i32)
    (ref.test (ref null $str) (local.get $v)))

  (func $is_struct (export "is_struct") (param $v anyref) (result i32)
    (ref.test (ref struct) (local.get $v)))

  (func $is_array_or_null (export "is_array_or_null") (param $v anyref) (result i32)
    (ref.test (ref null array) (local.get $v)))

  (func $as_num (export "as_num") (param $v anyref) (result f64)
    (struct.get $num 0 (ref.cast (ref $num) (local.get $v))))

  (func $as_string_or_null (export "as_string_or_null") (param $v anyref) (result (ref null $str))
    (ref.cast (ref null $str) (local.get $v)))

  (func $as_eq (export "as_eq") (param $v anyref) (result eqref)
    (ref.cast eqref (local.get $v)))

  (func $length (export "length") (param $v anyref) (result i32)
    (array.len (ref.cast (ref array) (local.get $v)))))
