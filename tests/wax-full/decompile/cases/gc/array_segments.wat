;; Arrays initialised from passive data and element segments, as string and
;; vtable literals are materialised: new_data, new_elem, init_data, init_elem.
(module
  (type $str (array (mut i8)))
  (type $method (func (result i32)))
  (type $vtable_t (array (mut (ref null $method))))

  (func $one (type $method) (i32.const 1))
  (func $two (type $method) (i32.const 2))

  (data $hello_bytes "hello, world")
  (elem $methods (ref null $method) (ref.func $one) (ref.func $two))

  (func $hello (export "hello") (result (ref $str))
    (array.new_data $str $hello_bytes (i32.const 0) (i32.const 12)))

  (func $world (export "world") (param $dst (ref $str))
    (array.init_data $str $hello_bytes (local.get $dst) (i32.const 0) (i32.const 7) (i32.const 5)))

  (func $vtable (export "vtable") (result (ref $vtable_t))
    (array.new_elem $vtable_t $methods (i32.const 0) (i32.const 2)))

  (func $refill (export "refill") (param $t (ref $vtable_t))
    (array.init_elem $vtable_t $methods (local.get $t) (i32.const 0) (i32.const 1) (i32.const 1))))
