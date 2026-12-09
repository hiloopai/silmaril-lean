;; Virtual dispatch through a vtable struct of typed funcrefs stored in a
;; global initialised by a constant struct.new, as dart2wasm and Kotlin/Wasm
;; lay out classes; the object header points at its vtable.
(module
  (rec
    (type $Object (sub (struct (field $vt (ref $VT)))))
    (type $VT (sub (struct (field $describe (ref $describe_t)) (field $size (ref $size_t)))))
    (type $describe_t (func (param (ref $Object)) (result i32)))
    (type $size_t (func (param (ref $Object)) (result i32)))
    (type $List (sub final $Object (struct (field $vt (ref $VT)) (field $items (ref $items_t)))))
    (type $items_t (array (mut i32))))

  (elem declare func $list_describe $list_size)

  (global $list_vt (ref $VT)
    (struct.new $VT (ref.func $list_describe) (ref.func $list_size)))
  (global $empty_items (ref $items_t) (array.new_fixed $items_t 0))

  (func $list_describe (type $describe_t) (param $self (ref $Object)) (result i32)
    (i32.const 0x4c))

  (func $list_size (type $size_t) (param $self (ref $Object)) (result i32)
    (array.len (struct.get $List $items (ref.cast (ref $List) (local.get $self)))))

  (func $new_list (export "new_list") (result (ref $Object))
    (struct.new $List (global.get $list_vt) (global.get $empty_items)))

  (func $size (export "size") (param $o (ref $Object)) (result i32)
    (call_ref $size_t (local.get $o)
      (struct.get $VT $size (struct.get $Object $vt (local.get $o))))))
