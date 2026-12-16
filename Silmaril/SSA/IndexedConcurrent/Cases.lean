module

public import Silmaril.SSA.IndexedConcurrent.Labels
public import Silmaril.SSA.IndexedConcurrent.Substitution
import Silmaril.Proofs.SSA.IndexedConcurrent.Cases

/-!
# Switch selection and the β equation for an indexed injection
-/

@[expose] public section

namespace SSA.Indexed

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {d : Dialect}

variable {Γ : Ctx S} {l : S.LTy} {n : Nat} (f : Form d n) (A : Fin n → S.Ty)

theorem val_tag (i : Fin n) (v : Expr d S .pure Γ (A i)) (γ : I.env Γ) :
    I.val (Expr.tag f A i v).expand γ = dataAt I A i (I.val v.expand γ) :=
  Silmaril.Proofs.SSA.IndexedConcurrent.val_inj γ A i v.expand

namespace RControl

/-- Works for any scrutinee, including one whose tag depends on the environment. -/
theorem den_cases (v : Expr d S .pure Γ (sum.fold A)) (s : ∀ i, RControl d I (A i :: Γ) l .reg)
    (i : Fin n) (γ : I.env Γ) (z : I.ty (A i)) (h : I.val v.expand γ = dataAt I A i z) :
    (cases f A v s).den γ = (s i).den (γ, z) :=
  Silmaril.Proofs.SSA.IndexedConcurrent.RControl.den_cases γ A v.expand (fun i => (s i).expand) i z h

theorem cases_tag (i : Fin n) (v : Expr d S .pure Γ (A i)) (s : ∀ j, RControl d I (A j :: Γ) l .reg) :
    (cases f A (.tag f A i v) s).den = ((s i).subst ((Subst.id Γ).cons v.expand)).den := by
  funext γ
  rw [den_cases f A _ _ i γ _ (val_tag f A i v γ), den_subst, I.substEnv_cons, I.substEnv_id]

end RControl

namespace CControl

/-- Works for any scrutinee, including one whose tag depends on the environment. -/
theorem den_cases (v : Expr d S .pure Γ (sum.fold A)) (s : ∀ i, CControl d T (A i :: Γ) l .reg)
    (i : Fin n) (γ : I.env Γ) (z : I.ty (A i)) (h : I.val v.expand γ = dataAt I A i z) :
    (cases f A v s).den γ = (s i).den (γ, z) :=
  Silmaril.Proofs.SSA.IndexedConcurrent.CControl.den_cases γ A v.expand (fun i => (s i).expand) i z h

theorem cases_tag (i : Fin n) (v : Expr d S .pure Γ (A i)) (s : ∀ j, CControl d T (A j :: Γ) l .reg) :
    (cases f A (.tag f A i v) s).den = ((s i).subst ((Subst.id Γ).cons v.expand)).den := by
  funext γ
  rw [den_cases f A _ _ i γ _ (val_tag f A i v γ), den_subst, I.substEnv_cons, I.substEnv_id]

end CControl

end SSA.Indexed
