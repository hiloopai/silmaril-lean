;; A generator: the producer suspends with each value on a yield tag, and the
;; consumer drives it with resume in a loop, handling the yield clause.
(module
  (type $gen_fn (func))
  (type $gen (cont $gen_fn))
  (tag $yield (param i32))
  (elem declare func $count_down)

  (func $count_down (param $n i32)
    (loop $next
      (suspend $yield (local.get $n))
      (local.set $n (i32.sub (local.get $n) (i32.const 1)))
      (br_if $next (i32.gt_s (local.get $n) (i32.const 0)))))

  (type $count_fn (func (param i32)))
  (type $count_k (cont $count_fn))

  (func $sum (export "sum") (param $n i32) (result i32)
    (local $k (ref null $gen))
    (local $total i32)
    (local.set $k
      (cont.bind $count_k $gen (local.get $n) (cont.new $count_k (ref.func $count_down))))
    (block $finished
      (loop $drive
        (block $on_yield (result i32 (ref $gen))
          (resume $gen (on $yield $on_yield) (local.get $k))
          (br $finished))
        (local.set $k)
        (local.set $total (i32.add (local.get $total)))
        (br $drive)))
    (local.get $total)))
