;; Host-boundary conversions and null references: externref values cross into
;; the any hierarchy and back, compared with ref.eq, with bottom-typed
;; (none, noextern, nofunc) nulls in locals, globals and results.
(module
  (type $cell (struct (field (mut externref))))
  (import "host" "identity" (func $identity (param externref) (result externref)))

  (global $empty (mut nullref) (ref.null none))
  (global $no_host nullexternref (ref.null noextern))

  (func $internalize (export "internalize") (param $x externref) (result anyref)
    (any.convert_extern (local.get $x)))

  (func $externalize (export "externalize") (param $x anyref) (result externref)
    (extern.convert_any (local.get $x)))

  (func $same (export "same") (param $a externref) (param $b externref) (result i32)
    (ref.eq
      (ref.cast eqref (any.convert_extern (local.get $a)))
      (ref.cast eqref (any.convert_extern (call $identity (local.get $b))))))

  (func $wrap (export "wrap") (param $x externref) (result (ref $cell))
    (struct.new $cell (local.get $x)))

  (func $nulls (export "nulls") (result nullfuncref i32)
    (local $n nullref)
    (local.set $n (global.get $empty))
    (ref.null nofunc)
    (i32.and (ref.is_null (local.get $n)) (ref.is_null (global.get $no_host)))))
