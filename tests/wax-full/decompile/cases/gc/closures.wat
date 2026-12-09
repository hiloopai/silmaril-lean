;; Closures as structs holding a typed funcref (the wasm_of_ocaml/dart2wasm
;; shape): a non-final closure base type and a final subtype carrying the
;; environment, applied with struct.get + call_ref.
(module
  (rec
    (type $code (func (param (ref $closure) i32) (result i32)))
    (type $closure (sub (struct (field (ref $code)))))
    (type $adder (sub final $closure (struct (field (ref $code)) (field i32)))))

  (elem declare func $add_env)

  (func $add_env (type $code) (param $self (ref $closure)) (param $x i32) (result i32)
    (i32.add (local.get $x)
      (struct.get $adder 1 (ref.cast (ref $adder) (local.get $self)))))

  (func $make_adder (export "make_adder") (param $n i32) (result (ref $closure))
    (struct.new $adder (ref.func $add_env) (local.get $n)))

  (func $apply (export "apply") (param $f (ref $closure)) (param $x i32) (result i32)
    (call_ref $code (local.get $f) (local.get $x)
      (struct.get $closure 0 (local.get $f))))

  (func (export "add5") (param $x i32) (result i32)
    (call $apply (call $make_adder (i32.const 5)) (local.get $x))))
