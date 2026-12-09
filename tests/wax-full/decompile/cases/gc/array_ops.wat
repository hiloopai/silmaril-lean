;; Array operations of a growable buffer runtime: new, new_default, len, get,
;; get_s, set, fill and copy over packed and reference arrays.
(module
  (type $bytes (array (mut i8)))
  (type $shorts (array (mut i16)))
  (type $objs (array (mut (ref null struct))))

  (func $alloc (export "alloc") (param $n i32) (result (ref $bytes))
    (array.new $bytes (i32.const 0x20) (local.get $n)))

  (func $grow (export "grow") (param $old (ref $bytes)) (result (ref $bytes))
    (local $new (ref $bytes))
    (local.set $new
      (array.new_default $bytes (i32.shl (array.len (local.get $old)) (i32.const 1))))
    (array.copy $bytes $bytes (local.get $new) (i32.const 0)
      (local.get $old) (i32.const 0) (array.len (local.get $old)))
    (local.get $new))

  (func $clear (export "clear") (param $a (ref $objs))
    (array.fill $objs (local.get $a) (i32.const 0) (ref.null none)
      (array.len (local.get $a))))

  (func $sum_s (export "sum_s") (param $a (ref $shorts)) (result i32)
    (local $i i32) (local $s i32)
    (block $done
      (loop $loop
        (br_if $done (i32.ge_u (local.get $i) (array.len (local.get $a))))
        (local.set $s (i32.add (local.get $s)
          (array.get_s $shorts (local.get $a) (local.get $i))))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $loop)))
    (local.get $s))

  (func $poke (export "poke") (param $a (ref $shorts)) (param $i i32) (param $v i32)
    (array.set $shorts (local.get $a) (local.get $i) (local.get $v)))

  (func $slot (export "slot") (param $a (ref $objs)) (param $i i32) (result (ref null struct))
    (array.get $objs (local.get $a) (local.get $i))))
