;; Test caller. Both providers satisfy these imports.
(module
  (import "dict" "limit" (func $limit (result i32)))
  (import "dict" "assert" (func $assert (param i32)))
  (import "dict" "divmod" (func $divmod (param i32 i32) (result i32 i32)))
  (import "dict" "quot" (func $quot (param i32 i32) (result i32)))
  (func (export "word-max") (result i32) (call $limit))
  (func (export "assert") (param i32) (call $assert (local.get 0)))
  (func (export "/mod") (param i32 i32) (result i32 i32)
    (call $divmod (local.get 0) (local.get 1)))
  (func (export "quot") (param i32 i32) (result i32)
    (call $quot (local.get 0) (local.get 1))))
