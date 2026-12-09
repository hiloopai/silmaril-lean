;; Imported and exported tags with multi-value and reference payloads; an
;; exception carrying an exnref cause is thrown with all its values.
(module
  (import "rt" "js_error" (tag $js_error (param externref)))
  (tag $chained (export "chained") (param i32 f64 exnref))

  (func $wrap (export "wrap") (param $f funcref) (param $code i32)
    (local $cause exnref)
    (local.set $cause
      (block $h (result exnref)
        (try_table (catch_all_ref $h)
          (call_ref $thunk (ref.cast (ref $thunk) (local.get $f))))
        (return)))
    (throw $chained (local.get $code) (f64.const 1.5) (local.get $cause)))

  (type $thunk (func))

  (func $from_js (export "from_js") (param $e externref)
    (throw $js_error (local.get $e))))
