module

public import Silmaril.SSA.HandlerChains.Walk.Defs

/-! # Compose stage comparisons and intersect framed postconditions

Independent work on Neel Krishnaswami's *ssa-v2* base record equations.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/handler-chains.md`.
-/

public section

namespace SSA.HandlerChains.Proofs
open SSA.Std Ref SepAlg Nom
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}
    {A B : sig.Ty} {l : sig.LTy}
local notation "I" => model N
variable {S : Specs (model N)} {L : LTyR (model N) Γ l}

variable {bs : List sig.Ty} {P Q : Assn (model N) (A :: Γ)}
  {p q u : Chain N Γ l A bs}

theorem walk_symm (h : Walk S L P p q) : Walk S L P q p := by
  induction bs generalizing A with
  | nil => exact ⟨h.last, h.first, h.eqn.symmReg⟩
  | cons B bs ih =>
    change Relation.TransGen _ _ _ at h
    induction h with
    | single e =>
      obtain ⟨R, a, b⟩ := e
      exact .single ⟨R, ⟨a.last, a.first, a.eqn.symmReg⟩, ih b⟩
    | tail _ e prev =>
      obtain ⟨R, a, b⟩ := e
      exact Relation.TransGen.trans (.single ⟨R, ⟨a.last, a.first, a.eqn.symmReg⟩, ih b⟩) prev

theorem walk_restrict (d : Walk S L P p q) (h : Q.Entails P) : Walk S L Q p q := by
  cases bs with
  | nil => exact ⟨d.first.conseq h, d.last.conseq h, d.eqn.conseqEq h⟩
  | cons =>
    change Relation.TransGen _ _ _ at d
    induction d with
    | single e =>
      obtain ⟨R, a, b⟩ := e
      exact .single ⟨R, ⟨a.first.conseq h, a.last.conseq h, a.eqn.conseqEq h⟩, b⟩
    | tail _ e prev =>
      obtain ⟨R, a, b⟩ := e
      exact .tail prev ⟨R, ⟨a.first.conseq h, a.last.conseq h, a.eqn.conseqEq h⟩, b⟩

theorem walk_typed (d : Walk S L P p q) :
    D S (.lab .part L (label p) (port P)) ∧ D S (.lab .part L (label q) (port P)) ∧
    D S (.eqLab L (label p) (label q) (port P)) := by
  induction bs generalizing A with
  | nil => exact ⟨.lam d.first, .lam d.last, .congLam d.eqn⟩
  | cons B bs ih =>
    change Relation.TransGen _ _ _ at d
    induction d with
    | single e =>
      obtain ⟨R, a, b⟩ := e
      obtain ⟨t, v, eq⟩ := ih b
      exact ⟨.sletLab t (.lam a.first), .sletLab v (.lam a.last), eq.congSletLab (.congLam a.eqn)⟩
    | tail _ e prev =>
      obtain ⟨R, a, b⟩ := e
      obtain ⟨_, v, eq⟩ := ih b
      exact ⟨prev.1, .sletLab v (.lam a.last), prev.2.2.transLab (eq.congSletLab (.congLam a.eqn))⟩

/-- All supported exit predicates can be intersected. For an exit in a
frame use a representative avoiding the frame and environment. Cancellation
identifies the *same* residual heap for every predicate. -/
theorem typ_least {f : RTm I (A :: Γ) (.arr B) .reg} {R : Assn I (B :: Γ)}
    (d : TypReg (port R).wk f P) : TypReg (port (least f P)).wk f P := by
  intro δ
  refine Machine.Triple.intro (Machine.withGhost_equivariant Std.equivariant)
    ((port (least f P)).wk.supports_post δ) ∅ ?_
  intro h hp g w j
  refine ⟨(d δ h hp g w j).1, ?_⟩
  intro X x w' run avoid
  have a := avoid.mono_right Finset.subset_union_left
  obtain ⟨u, hu, _⟩ := (d δ).exits ((port R).wk.supports_post δ) hp j run a
  refine ⟨u, hu, ?_⟩
  intro V hv
  obtain ⟨v, hv', ok⟩ := (hv δ).exits ((port V).wk.supports_post δ) hp j run a
  obtain rfl := join_cancel hu hv'
  exact ok

end SSA.HandlerChains.Proofs
