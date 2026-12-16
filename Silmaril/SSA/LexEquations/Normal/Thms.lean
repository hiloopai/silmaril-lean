module

public import Silmaril.SSA.LexEquations.Normal.Defs
import Silmaril.Proofs.SSA.LexEquations.Normal

/-! # Unextended reflection via constructor normal forms -/

public section

namespace SSA.LexEquations

open Tm

variable {S : Sig} {Γ Δ L : Ctx S} {A B C : S.Ty}

/-- Normalize a pure expression in a closing constructor environment. -/
theorem normalize [IsEmpty S.POp] (v : Tm S .pure Γ A) (σ : Subst Γ []) (h : NormalEnv σ) :
    ∃ n, Normal n ∧ ValueEq (v.subst σ) n :=
  Proofs.normalize v σ h

/-- A closed pure expression has a constructor normal form. -/
theorem normal_closed [IsEmpty S.POp] (v : Tm S .pure [] A) :
    ∃ n, Normal n ∧ ValueEq v n :=
  Proofs.normal_closed v

/-- Equal normal forms in the larger calculus are syntactically identical. -/
theorem Normal.unique [IsEmpty S.POp] {v w : Tm S .pure [] A}
    (hv : Normal v) (hw : Normal w) (h : Eqv v.up w.up) : v = w :=
  Proofs.normal_unique hv hw h

/-- Closed pure reflection all the way to the bottom-effect paper rules. -/
theorem closed_reflection [IsEmpty S.POp] {v w : Tm S .pure [] A} :
    Eqv v.up w.up ↔ ValueEq v w :=
  Proofs.closed_reflection

/-- The two translations of a branch compute exactly its sum tag and payload. -/
theorem D_br (x : Var L A) (a : Tm S .pure Γ A) :
    (Rgn.br x a).tr.D = (exitTag x a).up :=
  Proofs.D_br x a

/-- Inherited equality separates normalized exits, including repeated exit types. -/
theorem normal_exit_unique [IsEmpty S.POp] (x : Var L A) (y : Var L B)
    {v : Tm S .pure [] A} {w : Tm S .pure [] B} (hv : Normal v) (hw : Normal w)
    (h : Rgn.Eqv (.br x v) (.br y w)) : Rgn.br x v = Rgn.br y w :=
  Proofs.normal_exit_unique x y hv hw h

/-- Pure trees are in the restricted lexical syntax. -/
theorem PureTree.paper {r : Rgn S Γ L} (h : PureTree r) : IsPaper r :=
  Proofs.pure_tree_paper h

/-- Normalize all pure eliminators while preserving the list of exits. -/
theorem PureTree.normalize [IsEmpty S.POp] {r : Rgn S Γ L} (hr : PureTree r)
    (σ : Subst Γ []) (h : NormalEnv σ) :
    ∃ (A : S.Ty) (x : Var L A) (a : Tm S .pure [] A), Normal a ∧ RegionEq (r.subst σ) (.br x a) :=
  Proofs.tree_normalize hr σ h

/-- A closed pure tree reaches a unique constructor exit. -/
theorem PureTree.closed [IsEmpty S.POp] {r : Rgn S [] L} (hr : PureTree r) :
    ∃ (A : S.Ty) (x : Var L A) (a : Tm S .pure [] A), Normal a ∧ RegionEq r (.br x a) :=
  Proofs.tree_closed hr

/-- Reflection also holds for CFGs paper-equivalent to closed returns. -/
theorem returns_reflection [IsEmpty S.POp] {r s : Rgn S [] L} {x : Var L A} {y : Var L B}
    {v : Tm S .pure [] A} {w : Tm S .pure [] B}
    (hr : RegionEq r (.br x v)) (hs : RegionEq s (.br y w)) :
    Rgn.Eqv r s ↔ RegionEq r s :=
  Proofs.returns_reflection hr hs

/-- The unextended converse for closed pure trees, with arbitrary exit lists. -/
theorem PureTree.closed_iff [IsEmpty S.POp] {r s : Rgn S [] L} (hr : PureTree r) (hs : PureTree s) :
    Rgn.Eqv r s ↔ RegionEq r s :=
  Proofs.tree_reflection hr hs

end SSA.LexEquations
