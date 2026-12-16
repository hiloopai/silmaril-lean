module

public import Silmaril.SSA.SSAParameters.Dispatch.Defs
import Silmaril.Proofs.SSA.SSAParameters.Dispatch

/-! Dispatch at a first-order SSA receiver, including its exact static jump interface. -/

public section

namespace SSA.Parameters.Table

variable {S : Sig} {Γ Δ L : Ctx S} {n : Nat} {A B : S.Ty} {ε : Eff} (c : Table S L A n)

/-- An impure environment producer still executes once before the selected jump. -/
theorem invoke_pack_let (i : Fin n) (v : Tm S ε Γ (c.env i)) (a : Tm S .pure Γ A) :
    Rgn.Eqv (c.invoke (c.pack i v) a) (.let_ v (.br (c.target i) (.pair (.var .z) a.wk))) :=
  Indexed.Lex.cases_inj _ i v _

theorem invoke_pack (i : Fin n) (v : Tm S .pure Γ (c.env i)) (a : Tm S .pure Γ A) :
    Rgn.Eqv (c.invoke (c.pack i v) a) (.br (c.target i) (.pair v a)) :=
  Proofs.invoke_pack c i v a

theorem invoke_subst (f : Tm S ε Γ c.code) (a : Tm S .pure Γ A) (σ : Subst Γ Δ) :
    (c.invoke f a).subst σ = c.invoke (f.subst σ) (a.subst σ) :=
  Proofs.invoke_subst c f a σ

theorem pass_eqv (f : Tm S .pure Γ c.code) (a : Tm S .pure Γ A) :
    Rgn.Eqv (c.pass f a) (c.invoke f a) :=
  Proofs.pass_eqv c f a

theorem pass_pack (i : Fin n) (v : Tm S .pure Γ (c.env i)) (a : Tm S .pure Γ A) :
    Rgn.Eqv (c.pass (c.pack i v) a) (.br (c.target i) (.pair v a)) :=
  (c.pass_eqv _ _).trans (c.invoke_pack i v a)

theorem invokeVal_rgn (f : Ord.Val S Γ c.code) (a : Ord.Val S Γ A) :
    Rgn.Eqv (c.invokeVal f a).rgn (c.invoke f.tm a.tm) :=
  Proofs.invokeVal_rgn c f a

theorem invokeVal_pack (i : Fin n) (v : Ord.Val S Γ (c.env i)) (a : Ord.Val S Γ A) :
    Rgn.Eqv (c.invokeVal (c.packVal i v) a).rgn (.br (c.target i) (.pair v.tm a.tm)) := by
  refine (c.invokeVal_rgn _ _).trans ?_
  rw [packVal, Indexed.Ord.inj_tm]
  exact c.invoke_pack i _ _

/-- Even a statically known tag mentions *all* the generated destinations before folding. -/
theorem invokeVal_occ (f : Ord.Val S Γ c.code) (a : Ord.Val S Γ A) (x : Var L B) :
    (c.invokeVal f a).Occ x ↔ ∃ (i : Fin n) (h : .prod (c.env i) A = B), h ▸ c.target i = x :=
  Indexed.Ord.cases_occ _ _ _ _

end SSA.Parameters.Table
