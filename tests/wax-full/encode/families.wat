(module
  (rec
    (type $ft (func (param i32) (result i32)))
    (type $ct (cont $ft)))
  (type $pt (struct (field $x (mut i32)) (field $y i8)))
  (type $arr (array (mut i64)))
  (rec
    (type $obj (descriptor $vt) (struct (field i32)))
    (type $vt (describes $obj) (struct (field (ref $ft)))))
  (tag $yield (param i32) (result i32))
  (tag $exn (param i32))
  (memory $m 1 2 shared)
  (memory $m64 i64 1)
  (table $tb 1 funcref)
  (func $id (type $ft) (local.get 0))

  ;; Stack switching
  (func $switching (param $k (ref $ct)) (result i32)
    (block $h (result i32 (ref $ct))
      (resume $ct (on $yield $h) (i32.const 7) (local.get $k))
      (return))
    (drop) (drop)
    (drop (cont.new $ct (ref.func $id)))
    (suspend $yield (i32.const 1)))

  ;; Wide arithmetic
  (func $wide (param i64 i64 i64 i64) (result i64 i64)
    (i64.add128 (local.get 0) (local.get 1) (local.get 2) (local.get 3))
    (i64.sub128 (local.get 2) (local.get 3))
    (drop) (drop)
    (i64.mul_wide_s (local.get 0) (local.get 1))
    (drop) (drop)
    (i64.mul_wide_u (local.get 0) (local.get 1)))

  ;; Threads
  (func $atomics (param $p i32) (result i32)
    (drop (i32.atomic.rmw.add $m (local.get $p) (i32.const 1)))
    (drop (i64.atomic.rmw16.cmpxchg_u $m offset=8 (local.get $p) (i64.const 1) (i64.const 2)))
    (i32.atomic.store8 $m (local.get $p) (i32.const 3))
    (atomic.fence)
    (drop (memory.atomic.notify $m (local.get $p) (i32.const 1)))
    (memory.atomic.wait32 $m (local.get $p) (i32.const 0) (i64.const -1)))

  ;; Custom descriptors and exact references
  (func $descriptors (param $v (ref (exact $vt))) (result (ref null $obj))
    (drop (ref.get_desc $obj (struct.new_desc $obj (i32.const 1) (local.get $v))))
    (ref.cast_desc_eq (ref null $obj) (ref.null none) (local.get $v)))

  ;; GC
  (func $gc (param $a (ref null $arr)) (param $o anyref) (result i32)
    (drop (struct.get_s $pt $y (struct.new $pt (i32.const 1) (i32.const 2))))
    (array.set $arr (local.get $a) (i32.const 0) (i64.const -5))
    (drop (array.new_fixed $arr 2 (i64.const 1) (i64.const 2)))
    (drop (block $l (result (ref i31))
      (br_on_cast $l anyref (ref i31) (local.get $o))
      (drop)
      (ref.i31 (i32.const 0))))
    (i31.get_u (ref.cast (ref i31) (local.get $o))))

  ;; Exceptions
  (func $exceptions (result i32)
    (block $c (result i32)
      (try_table (catch $exn $c) (throw $exn (i32.const 4)))
      (unreachable))
    (try (result i32)
      (do (i32.const 1))
      (catch $exn)
      (catch_all (i32.const 2)))
    (i32.add))

  ;; SIMD and relaxed SIMD
  (func $simd (param $p i32) (result i32)
    (v128.const i32x4 1 2 3 4)
    (v128.load $m64 offset=16 (i64.const 0))
    (i32x4.add)
    (f32x4.splat (f32.const 1.5))
    (f32x4.relaxed_madd (f32x4.splat (f32.const 2)) (f32x4.splat (f32.const 3)))
    (i8x16.shuffle 0 17 2 19 4 21 6 23 8 25 10 27 12 29 14 31)
    (i8x16.extract_lane_u 3)
    (i32x4.all_true (v128.const i64x2 0 -1))
    (i32.add))

  ;; Numeric and memory
  (func $numeric (param $p i32) (result f64)
    (i64.store32 $m offset=4 (local.get $p) (i64.extend_i32_u (i32.trunc_sat_f64_s (f64.const -2.5))))
    (f64.convert_i64_s (i64.load16_s $m64 align=1 (i64.const 3))))

  ;; Branch hints
  (func $hints (param $p i32) (result i32)
    (block $b
      (@metadata.code.branch_hint "\01")
      (br_if $b (local.get $p)))
    (@metadata.code.branch_hint "\00")
    (if (result i32) (local.get $p) (then (i32.const 1)) (else (i32.const 2))))
)
