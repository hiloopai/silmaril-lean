;; Continuation references as ordinary values: nullable and abstract contref
;; slots, null tests and branches, a struct field holding a continuation, and
;; a resume through a supertype's continuation type.
(module
  (type $f (sub (func (param i32))))
  (type $k (sub (cont $f)))
  (type $k_final (sub final $k (cont $f)))
  (type $fiber (struct (field $id i32) (field $k (mut (ref null $k)))))
  (global $idle (mut contref) (ref.null cont))
  (global $none (ref null nocont) (ref.null nocont))

  (func $take (export "take") (param $fb (ref $fiber)) (result (ref null $k))
    (struct.get $fiber $k (local.get $fb))
    (struct.set $fiber $k (local.get $fb) (ref.null $k)))

  (func $has_idle (export "has_idle") (result i32)
    (i32.eqz (ref.is_null (global.get $idle))))

  (func $step (export "step") (param $fb (ref $fiber)) (param $kf (ref null $k_final))
    (block $empty
      (resume $k (struct.get $fiber $id (local.get $fb))
        (br_on_null $empty (call $take (local.get $fb))))
      (return))
    (block $absent
      (resume $k (i32.const -1) (br_on_null $absent (local.get $kf))))))
