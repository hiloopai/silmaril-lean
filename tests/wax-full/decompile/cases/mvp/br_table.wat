(module
  (func $classify (export "classify") (param $k i32) (result i32)
    (block $default
      (block $c2
        (block $c1
          (block $c0
            (br_table $c0 $c1 $c2 $c1 $default (local.get $k)))
          (return (i32.const 100)))
        (return (i32.const 200)))
      (return (i32.const 300)))
    (i32.const -1))
  (func $valued (export "valued") (param i32) (result i32)
    (block $out (result i32)
      (block $mid (result i32)
        (br_table $mid $out $mid (i32.const 7) (local.get 0)))
      (i32.const 1)
      (i32.add))))
