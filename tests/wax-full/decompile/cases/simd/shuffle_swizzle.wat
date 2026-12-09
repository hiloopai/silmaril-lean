;; Byte permutations: a reverse shuffle, an interleave of two vectors, and a dynamic swizzle.
(module
  (func $reverse (export "reverse") (param $v v128) (result v128)
    (i8x16.shuffle 15 14 13 12 11 10 9 8 7 6 5 4 3 2 1 0 (local.get $v) (local.get $v)))
  (func $interleave_lo (export "interleave_lo") (param $a v128) (param $b v128) (result v128)
    (i8x16.shuffle 0 16 1 17 2 18 3 19 4 20 5 21 6 22 7 23 (local.get $a) (local.get $b)))
  (func $lookup (export "lookup") (param $table v128) (param $idx v128) (result v128)
    (i8x16.swizzle (local.get $table) (local.get $idx)))
)
