module

public import Silmaril.SSA.KrishnaswamiSyntax.Conc.Model.Defs
import Silmaril.Proofs.SSA.KrishnaswamiSyntax.Conc.Model

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/Model.lean
   Revision 146c6de8f986ac823e6d6bff7aee3a5f86d5a283. See docs/ssa/ssa-v2/krishnaswami-syntax.md. -/

@[expose] public section

namespace SSA.Interpreted

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]

namespace ThrModel

variable {I : Interpretation 𝔸 S W} (T : ThrModel I)

/-- The value of a term is the same in the two models. -/
theorem val_eq : {Γ : Ctx S} → {A : S.Ty} → (v : Tm S .pure Γ A) → (γ : I.env Γ) →
    T.parts.val v γ = I.val v γ :=
  @proof_val_eq 𝔸 _ _ S W _ I T

end ThrModel

variable {I : Interpretation 𝔸 S W} {T : ThrModel I} {Γ : Ctx S}

namespace FmlIn

@[simp] theorem wk_at {A : S.Ty} (Q : FmlIn T Γ) (γ : I.env (A :: Γ)) :
    (Q.wk (A := A)).at γ = Q.at γ.1 := rfl

@[simp] theorem wk_lv {A : S.Ty} (Q : FmlIn T Γ) : (Q.wk (A := A)).lv = Q.lv := rfl

/-- The names of the formula at an environment are names of the environment. -/
theorem supp_at (Q : FmlIn T Γ) (γ : I.env Γ) : supp (𝔸 := 𝔸) (Q.at γ) ⊆ supp γ :=
  supp_subset fun π hπ => by rw [← Q.at_smul, smul_eq_of_fixes_supp hπ]

@[simp] theorem mem_assn {Q : FmlIn T Γ} {γ : I.env Γ} {q : LPart 𝔸 W T.Fml} :
    q ∈ Q.assn.sat γ ↔ q.1 ∈ T.sem (Q.at γ) ∧ q.2 = Obs.none := Iff.rfl

end FmlIn

@[simp] theorem mem_liftA {P : Assn I Γ} {γ : I.env Γ} {q : LPart 𝔸 W T.Fml} :
    q ∈ (liftA T P).sat γ ↔ q.1.1 ∈ P.sat γ ∧ q.1.2 = emp ∧ q.2 = Obs.none := Iff.rfl

/-- What a cell says: the part is the cell, with no obligation token, and the formula of the lock
is precise. -/
theorem mem_cellA {q : ℚ} {hq : 0 < q} {hq' : q ≤ 1} {s : Bool} {v : Tm S .pure Γ (.base T.lck)}
    {R : FmlIn T Γ} {γ : I.env Γ} {p : LPart 𝔸 W T.Fml} :
    p ∈ (cellA q hq hq' s v R).sat γ ↔
      p.1 = cellAt q hq hq' s v R γ ∧ p.2 = Obs.none ∧ Precise T.sem (R.at γ) := Iff.rfl

end Ref

end SSA.Interpreted
