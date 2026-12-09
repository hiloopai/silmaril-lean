;; An i32 dot product over n elements, vectorized four lanes at a time with a scalar tail.
(module
  (memory (export "memory") 1)
  (func $dot (export "dot") (param $a i32) (param $b i32) (param $n i32) (result i32)
    (local $acc v128) (local $end i32) (local $sum i32)
    (local.set $end (i32.add (local.get $a) (i32.shl (i32.and (local.get $n) (i32.const -4)) (i32.const 2))))
    (block $vdone
      (br_if $vdone (i32.ge_u (local.get $a) (local.get $end)))
      (loop $vloop
        (local.set $acc
          (i32x4.add (local.get $acc)
            (i32x4.mul (v128.load align=4 (local.get $a)) (v128.load align=4 (local.get $b)))))
        (local.set $b (i32.add (local.get $b) (i32.const 16)))
        (br_if $vloop (i32.lt_u (local.tee $a (i32.add (local.get $a) (i32.const 16))) (local.get $end)))))
    (local.set $sum
      (i32.add
        (i32.add (i32x4.extract_lane 0 (local.get $acc)) (i32x4.extract_lane 1 (local.get $acc)))
        (i32.add (i32x4.extract_lane 2 (local.get $acc)) (i32x4.extract_lane 3 (local.get $acc)))))
    (local.set $n (i32.and (local.get $n) (i32.const 3)))
    (block $done
      (br_if $done (i32.eqz (local.get $n)))
      (loop $tail
        (local.set $sum (i32.add (local.get $sum) (i32.mul (i32.load (local.get $a)) (i32.load (local.get $b)))))
        (local.set $a (i32.add (local.get $a) (i32.const 4)))
        (local.set $b (i32.add (local.get $b) (i32.const 4)))
        (br_if $tail (local.tee $n (i32.sub (local.get $n) (i32.const 1))))))
    (local.get $sum))
)
