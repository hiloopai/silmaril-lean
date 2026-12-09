;; A deep handler for a state effect, as an OCaml 5 effects lowering emits:
;; get and put are tags with results, and the handler loop resumes the
;; continuation with the answer each time it catches one.
(module
  (type $comp_fn (func (result i32)))
  (type $comp (cont $comp_fn))
  (type $get_k_fn (func (param i32) (result i32)))
  (type $get_k (cont $get_k_fn))
  (tag $get (result i32))
  (tag $put (param i32))
  (elem declare func $counter)

  (func $counter (result i32)
    (suspend $put (i32.add (suspend $get) (i32.const 1)))
    (i32.mul (suspend $get) (i32.const 2)))

  (func $run_state (export "run_state") (param $init i32) (result i32)
    (local $state i32)
    (local $k (ref $comp))
    (local $kg (ref $get_k))
    (local.set $state (local.get $init))
    (local.set $k (cont.new $comp (ref.func $counter)))
    (loop $handle (result i32)
      (block $on_put (result i32 (ref $comp))
        (block $on_get (result (ref $get_k))
          (return (resume $comp (on $get $on_get) (on $put $on_put) (local.get $k))))
        (local.set $kg)
        (local.set $k (cont.bind $get_k $comp (local.get $state) (local.get $kg)))
        (br $handle))
      (local.set $k)
      (local.set $state)
      (br $handle))))
