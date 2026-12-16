module

import Silmaril.SSA.CASChoice.Thms

/-! Neel Krishnaswami's §6 program and primitive on the stage machine. -/

open SSA SSA.CASChoice SSA.RAV SSA.Nom SSA.SepAlg
open scoped SSA.ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

-- The statement can use source denotations directly.
example (V : RA.View A) (m : Mem A) :
    outR (machine A) (St.init (Tree.forget ((flipCas (A := A)).den .unit)), Views.init V) m =
      outR (machine A) (St.init (Tree.forget ((primitive (tested A)).den .unit)), Views.init V) m :=
  flipCas_eq_flip V m

-- The literal §6 postcondition, with any physical frame.
example : RPoolTripleTotalV (machine A) (casPool A)
    {z | z.2 = emp} {z | z.2.2 = emp} :=
  upward (fun _ _ _ _ _ h => h) (flip_triple_iff.2 fun _ _ h _ => h)

-- A timestamp test which is not upward-closed.
example (a : A) (P : Set (RA.View A × Mem A)) :
    let Q : Set (Bit × RA.View A × Mem A) := {z | z.2.1.ts a = 0}
    RPoolTripleTotalV (machine A) (casPool A) P Q ↔ RPoolTripleTotalV (machine A) (flipPool A) P Q := by
  apply triples_iff
  intro b V p
  exact ⟨{a}, fun U e => by change (U.ts a = 0 ↔ V.ts a = 0); rw [e a (by simp)]⟩

-- By contrast, inspecting the entire view can detect the hidden allocation.
example : ¬ FiniteView ({z | ∃ l, 0 < z.2.1.ts l} : Set (Bit × RA.View A × Mem A)) := by
  intro h
  exact separates.2 ((triples_iff h).1 separates.1)

-- Even with views left out of the exits, physical outR is not substitutive.
example : ¬ ∀ r s : Closed A,
    (∀ V m, outR (machine A) (St.init (Tree.forget (r.den .unit)), Views.init V) m =
      outR (machine A) (St.init (Tree.forget (s.den .unit)), Views.init V) m) →
    outR (machine A) (plugged r, Views.init RA.View.zero) emp =
      outR (machine A) (plugged s, Views.init RA.View.zero) emp :=
  fun h => publish_ne (h flipCas (primitive (tested A)) flipCas_eq_flip)
