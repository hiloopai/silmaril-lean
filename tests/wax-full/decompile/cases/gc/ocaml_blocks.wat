;; wasm_of_ocaml-style value representation: immediates are i31, blocks are
;; arrays of (ref eq) whose slot 0 holds the tag, boxed floats are structs.
(module
  (type $block (array (mut (ref eq))))
  (type $float (struct (field f64)))
  (type $string (array (mut i8)))

  (func $cons (export "cons") (param $hd (ref eq)) (param $tl (ref eq)) (result (ref eq))
    (array.new_fixed $block 3 (ref.i31 (i32.const 0)) (local.get $hd) (local.get $tl)))

  (func $length (export "length") (param $l (ref eq)) (result i32)
    (local $n i32)
    (block $done
      (loop $next
        (br_if $done (ref.test (ref i31) (local.get $l)))
        (local.set $n (i32.add (local.get $n) (i32.const 1)))
        (local.set $l
          (array.get $block (ref.cast (ref $block) (local.get $l)) (i32.const 2)))
        (br $next)))
    (local.get $n))

  (func $box_float (export "box_float") (param $x f64) (result (ref eq))
    (struct.new $float (local.get $x)))

  (func $unbox_float (export "unbox_float") (param $v (ref eq)) (result f64)
    (struct.get $float 0 (ref.cast (ref $float) (local.get $v))))

  (func $tag_of (export "tag") (param $v (ref eq)) (result i32)
    (i31.get_u (ref.cast (ref i31)
      (array.get $block (ref.cast (ref $block) (local.get $v)) (i32.const 0)))))

  (func $string_get (export "string_get") (param $s (ref eq)) (param $i i32) (result i32)
    (array.get_u $string (ref.cast (ref $string) (local.get $s)) (local.get $i)))

  (func $int_add (export "int_add") (param $a (ref eq)) (param $b (ref eq)) (result (ref eq))
    (ref.i31 (i32.add
      (i31.get_s (ref.cast (ref i31) (local.get $a)))
      (i31.get_s (ref.cast (ref i31) (local.get $b)))))))
