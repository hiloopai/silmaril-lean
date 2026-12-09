(module
  (func $walk (export "walk") (param $n i32) (result i32)
    (local $i i32) (local $acc i32)
    (block $exit
      (loop $outer
        (br_if $exit (i32.ge_u (local.get $i) (local.get $n)))
        (block $skip
          (if (i32.and (local.get $i) (i32.const 1))
            (then
              (block $inner
                (loop $spin
                  (br_if $inner (i32.gt_u (local.get $acc) (i32.const 1000)))
                  (if (i32.eqz (i32.rem_u (local.get $acc) (i32.const 7)))
                    (then (br $skip)))
                  (local.set $acc (i32.add (local.get $acc) (i32.const 3)))
                  (br $spin)))
              (br $exit))
            (else
              (local.set $acc (i32.sub (local.get $acc) (local.get $i))))))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $outer)))
    (local.get $acc)))
