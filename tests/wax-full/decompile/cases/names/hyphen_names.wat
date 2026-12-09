(module
  (global $stack-pointer (mut i32) (i32.const 1024))
  (func $portable-int (export "portable-int") (param $in-val i32) (result i32)
    (local $tmp.0 i32)
    (local.set $tmp.0 (i32.shl (local.get $in-val) (i32.const 1)))
    (global.set $stack-pointer (local.get $tmp.0))
    (local.get $tmp.0))
  (func $std::vec::push (param $self* i32)
    (block $loop-exit (br $loop-exit))))
