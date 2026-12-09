;; Partial application of continuation arguments in stages: cont.bind from a
;; three-argument continuation to a one-argument one, then to a nullary one,
;; before a plain resume with no handlers.
(module
  (type $f3 (func (param i32 i64 f64) (result f64)))
  (type $f1 (func (param f64) (result f64)))
  (type $f0 (func (result f64)))
  (type $k3 (cont $f3))
  (type $k1 (cont $f1))
  (type $k0 (cont $f0))
  (elem declare func $mix)

  (func $mix (param $a i32) (param $b i64) (param $c f64) (result f64)
    (f64.add (f64.add (f64.convert_i32_s (local.get $a)) (f64.convert_i64_s (local.get $b)))
      (local.get $c)))

  (func $staged (export "staged") (param $a i32) (param $b i64) (param $c f64) (result f64)
    (local $k1 (ref $k1))
    (local.set $k1
      (cont.bind $k3 $k1 (local.get $a) (local.get $b) (cont.new $k3 (ref.func $mix))))
    (resume $k0 (cont.bind $k1 $k0 (local.get $c) (local.get $k1)))))
