module

public import Silmaril.Proofs.Logic.Isabelle.Logics.LK0.Derivations.Structural

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.LK0.Derivations

open Silmaril.Logic.Isabelle.Logics.LK0
open Silmaril.Logic.Institution.Examples
open Silmaril.Consequence (ProofTree)

variable {k : ℕ} {Γ : List FirstOrder.Judgment} {g : List (Formula k)} {a b : Formula k}

private theorem contradiction (ha : proves Γ g [a]) (hn : proves Γ g [.neg a]) : proves Γ g [] :=
  detach hn (one (.notL [] a g []) ha)

private theorem notIntro (ha : proves Γ (a :: g) [b]) (hn : proves Γ (a :: g) [.neg b]) :
    proves Γ g [.neg a] :=
  one (.notR g [] a []) (weakL (by grind) (contradiction ha hn))

private theorem dne (h : proves Γ g [.neg (.neg a)]) : proves Γ g [a] :=
  detach h (one (.notL [] (.neg a) g [a])
    (one (.notR g [a] a []) (basic (a := a) (by simp) (by simp))))

private theorem andElim (h : proves Γ g [.conj a b]) (x : Formula k) (hx : x = a ∨ x = b) :
    proves Γ g [x] :=
  detach h (one (.conjL [] a b g [x]) (basic (a := x) (by grind) (by simp)))

theorem spec {p : Formula (k + 1)} (t : Term k) (h : proves Γ g [.all p]) :
    proves Γ g [p.inst t] := by
  apply detach h
  apply infer (.allL [] [] p g [p.inst t] t)
  rw [List.forall_mem_singleton]
  exact basic (a := p.inst t) (by simp) (by simp)

theorem subst {s t : Term k} {p : Formula (k + 1)}
    (he : proves Γ g [.eq s t]) (ha : proves Γ g [p.inst s]) : proves Γ g [p.inst t] := by
  have d : proves Γ [.eq s t, p.inst s] [p.inst t] := by
    have step := FirstOrder.Step.subst [] [] [(p.inst s).shift] [p] s t
    simp only [FirstOrder.instSide, List.map_cons, List.map_nil, List.nil_append,
      Expr.inst_shift] at step
    exact infer step (List.forall_mem_singleton.mpr (basic (a := p.inst s) (by simp) (by simp)))
  apply detach ha
  exact detach (weakL (by simp) he) (weakL (by simp) d)

private theorem simulate (r : Silmaril.Consequence.FirstOrder.ND.Rule signature k)
    (hr : r.side = true)
    (hp : ∀ p ∈ r.prems, FirstOrder.system.derives Γ (Native.judgment p)) :
    FirstOrder.system.derives Γ (Native.judgment r.concl) := by
  cases r <;>
    simp only [Silmaril.Consequence.FirstOrder.ND.Rule.prems,
      Silmaril.Consequence.FirstOrder.ND.Rule.concl, List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true, and_true, Native.judgment, List.map_cons,
      Native.formula, Native.formula_inst] at hp ⊢
  case hyp g a =>
    exact basic (List.mem_map_of_mem (of_decide_eq_true hr)) (by simp)
  case weaken g d a =>
    have w : ∀ p ∈ g, p ∈ d := of_decide_eq_true hr
    exact weakL (by grind) hp
  case ttIntro g =>
    exact one (.impR _ [] .bot .bot []) (basic (a := .bot) (by simp) (by simp))
  case notIntro => exact notIntro hp.1 hp.2
  case notElim => exact weakR (by simp) (contradiction hp.1 hp.2)
  case dne => exact dne hp
  case andIntro => exact two (.conjR _ [] _ _ []) hp.1 hp.2
  case andLeft => exact andElim hp _ (.inl rfl)
  case andRight => exact andElim hp _ (.inr rfl)
  case allIntro g p =>
    apply infer (.allR [] _ [] _ [])
    rw [List.forall_mem_singleton]
    simpa [FirstOrder.shiftSide, List.map_map, Function.comp_def, UFOL.Formula.shift,
      Expr.shift, Native.formula_rename] using hp
  case allElim => exact spec _ hp
  case eqRefl => exact infer (.refl [] _ [] _ []) (by simp)
  case eqElim => exact subst hp.1 hp.2

theorem of_nd {γ : List (Silmaril.Consequence.FirstOrder.ND.Seq signature)} {j}
    (d : (Silmaril.Consequence.FirstOrder.ND.system signature).derives γ j) :
    FirstOrder.system.derives (γ.map Native.judgment) (Native.judgment j) := by
  obtain ⟨_, ht, rfl⟩ := d
  induction ht with
  | assume h => exact ⟨_, .assume (List.mem_map_of_mem h), rfl⟩
  | @infer r c ts hr _ ih =>
    obtain ⟨h, hp, rfl⟩ := hr
    apply simulate r.2 h
    rw [hp]
    exact List.forall_mem_map.mpr ih

end Silmaril.Proofs.Logic.Isabelle.Logics.LK0.Derivations
