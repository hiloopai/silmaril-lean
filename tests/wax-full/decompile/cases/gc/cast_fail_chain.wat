;; A flat run of br_on_cast_fail blocks, as an optimiser emits a type switch:
;; each block reloads the scrutinee and falls out on a failed test. The
;; default decompile recovers a match (re-lowered as a nested ladder);
;; --faithful keeps the flat chain.
(module
  (type $leaf (struct (field i32)))
  (type $node (struct (field (ref null eq)) (field (ref null eq))))

  (func $weight (export "weight") (param $v (ref null eq)) (result i32)
    (drop (block $not_i31 (result (ref null eq))
      (return (i31.get_u
        (br_on_cast_fail $not_i31 (ref null eq) (ref i31) (local.get $v))))))
    (drop (block $not_leaf (result (ref null eq))
      (return (struct.get $leaf 0
        (br_on_cast_fail $not_leaf (ref null eq) (ref $leaf) (local.get $v))))))
    (drop (block $not_node (result (ref null eq))
      (drop (br_on_cast_fail $not_node (ref null eq) (ref $node) (local.get $v)))
      (return (i32.const 2))))
    (i32.const 0)))
