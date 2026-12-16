module

import Silmaril.SSA.HeapInterference.Thms

/-! Public clients for Neel Krishnaswami's *ssa-v2*, concurrent §4.13.
See `NOTICES/KrishnaswamiSSA`. -/

open SSA SSA.Nom SSA.SepAlg SSA.Ref SSA.Std SSA.HeapInterference
open scoped SSA.ProdAlg

-- At address 42 the input is 7. The writer wants 9. The competitor takes 0.
example :
    let l : ℤ := 42
    let k := takeBack l (some 9) (Tree.ret .unit)
    (model ℤ).Mt.ARuns (opponent ℤ) {l} (giveUp l none k)
      (Heap.single l (.num 7)) (waiting l) ∅ ∅ k emp (holding l) ∧
    (model ℤ).Mt.Blocked k ((opponent ℤ).frame (holding l)) ∧
    ¬ (model ℤ).Mt.ACovers (opponent ℤ) {l} (store l 9)
      (Heap.single l (.num 7)) (waiting l) (holding l) :=
  ⟨interference _ _ _ _ _ ⟨_, rfl⟩ (takeBack_support _ _ (done_support _)),
    inhale_blocked _ _ _ _ (mem_dom_single _ _), store_excludes _ _ _ (mem_dom_single _ _) _⟩

example (b : Bool) :
    ¬ CDer (specs ℤ) (eff ℤ) (ax ℤ) (.eqReg b (target ℤ 9)
      (write ℤ 9) (refill none (some 9) (done ℤ)) (liftA (thr ℤ) (cell ℤ none))) :=
  (write_refill 9).not_derivable b _

example :
    Counterexample none 9 (CTm.havoc (cell ℤ none) (write ℤ 9)) (write ℤ 9) :=
  havoc_write 9

-- Real code has a total derivation and the nonblocking effect.
example :
    CDer (specs ℤ) (eff ℤ) (ax ℤ)
      (.reg .tot (target ℤ 9) (write ℤ 9) (liftA (thr ℤ) (cell ℤ (some 7)))
        (Fx.both Fx.detNb Fx.one)) ∧ (Fx.both Fx.detNb Fx.one).nb :=
  ⟨write_exact .tot 7 9, ⟨trivial, trivial⟩⟩

example : Function.Surjective (model ℤ).ofName := fun a => ⟨a, rfl⟩

example : NoChoice (((cell ℤ (some 9)).wk (A := .base SBase.loc)).wk (A := .unit)) :=
  noChoice 9

example :
    Counterexample (some 7) 9 (write ℤ 9) (specification ℤ 7 9) :=
  HeapInterference.replace 7 9

example (l : ℤ) :
    let t := giveUp l (some 7) (takeBack l (some 7) (Tree.ret .unit))
    (model ℤ).Mt.Ro t {Heap.single l (.num 7)} ∧
      ¬ (model ℤ).Mt.psiRo PUnit {l} t (Heap.single l (.num 7)) :=
  ⟨fixed_readOnly l 7, not_moving_readOnly l 7⟩

example (b : Bool) :
    ¬ CDer (specs ℤ) (eff ℤ) (ax ℤ) (.eqReg b (target ℤ 7)
      (.slet (.lam (done ℤ).wk) (CTm.havoc (cell ℤ (some 7)) (done ℤ)))
      (done ℤ) (liftA (thr ℤ) (cell ℤ (some 7)))) :=
  (HeapInterference.discard 7).not_derivable b _

example :
    Counterexample (some 7) 9 (.slet (.lam (done ℤ).wk) (write ℤ 9)) (specification ℤ 7 9) :=
  (HeapInterference.replace (𝔸 := ℤ) 7 9).ignoreUnit
