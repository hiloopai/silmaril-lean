;; The handler ladder a structured try lowers to: one block per arm around a
;; try_table, each arm's code after its block, and the body's value escaping
;; past all arms through an outer join block.
(module
  (tag $overflow (param i32))
  (tag $div_zero)
  (import "env" "compute" (func $compute (param i32) (result i32)))

  (func $checked (export "checked") (param $x i32) (result i32)
    (block $join (result i32)
      (block $on_div_zero
        (block $on_overflow (result i32)
          (try_table (result i32) (catch $overflow $on_overflow) (catch $div_zero $on_div_zero)
            (call $compute (local.get $x)))
          (br $join))
        (drop) (br $join (i32.const 0x7fffffff)))
      (i32.const 0))))
