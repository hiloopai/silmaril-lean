module

import Silmaril.SSA.CASContinuation.Thms

/-! Neel Krishnaswami's §6 choice, including the preceding physical
counterexample and a continuation capturing a literal name. -/

open SSA SSA.Nom SSA.SepAlg SSA.RAV SSA.CASChoice SSA.CASContinuation
open scoped SSA.ProdAlg
variable {A : Type} [DecidableEq A] [Infinite A]

-- The same two source pools. Erasing the return histories matters.
example :
    let c := (plugged (flipCas (A := A)), Views.init RA.View.zero)
    let d := (plugged (primitive (tested A)), Views.init RA.View.zero)
    outR (machine A) c emp ≠ outR (machine A) d emp ∧ observed c emp = observed d emp :=
  ⟨publish_ne, (publish_same _ _).observed⟩

-- A closed label in the original signature may itself fork or observe.
example {l : Atomic.sig.LTy}
    (t : Designated.Ref.CTm (Designated.RAV.Atomic.iThr A) [] .nil l (.lab (.arr (.base .val))))
    (V : RA.View A) (m : Mem A) :
    let C : Context (standard A) (.arr (.base .val)) l := .sletR t .hole
    Same (start _ C number V) m (start _ C pick V) m := by
  apply number_context
  intro h
  cases h with | seq under => cases under

-- One branch diverges. The other returns an arbitrary captured address.
private noncomputable def tail (a : A) : Bit → CASContinuation.Code A A
  | .inl _ => Tree.ret a
  | .inr _ => ⊥

example (a : A) (V : RA.View A) (m : Mem A) :
    Same (followed (Tree.forget ((flipCas (A := A)).den .unit)) (tail a) V) m
      (followed (Tree.forget ((primitive (tested A)).den .unit)) (tail a) V) m := by
  apply flipCas_bind (D := {a})
  intro π fix b
  cases b
  · exact (Tree.smul_ret π _).trans (congrArg Tree.ret (fix _ (Finset.mem_singleton_self _)))
  · exact Tree.smul_bot π
