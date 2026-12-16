module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.Model.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.Model

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Model.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]

namespace ThrModelD16

variable {I : ModelD16 𝔸 S W} (T : ThrModelD16 I)

/-- The value of a term is the same in the two models. -/
theorem val_eq : {Γ : Ctx S} → {A : S.Ty} → (v : Tm S .pure Γ A) → (γ : I.env Γ) →
    T.parts.val v γ = I.val v γ :=
  @proof_val_eq 𝔸 _ _ S W _ I T

end ThrModelD16

variable {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S}

namespace FmlInD16

@[simp] theorem wk_at {A : S.Ty} (Q : FmlInD16 T Γ) (γ : I.env (A :: Γ)) :
    (Q.wk (A := A)).at γ = Q.at γ.1 := rfl

@[simp] theorem wk_lv {A : S.Ty} (Q : FmlInD16 T Γ) : (Q.wk (A := A)).lv = Q.lv := rfl

/-- The names of the formula at an environment are names of the environment. -/
theorem supp_at (Q : FmlInD16 T Γ) (γ : I.env Γ) : supp (𝔸 := 𝔸) (Q.at γ) ⊆ supp γ :=
  supp_subset fun π hπ => by rw [← Q.at_smul, smul_eq_of_fixes_supp hπ]

@[simp] theorem mem_assn {Q : FmlInD16 T Γ} {γ : I.env Γ} {q : LPart 𝔸 W T.Fml} :
    q ∈ Q.assn.sat γ ↔ q.1 ∈ T.sem (Q.at γ) ∧ q.2 = Obs.none := Iff.rfl

end FmlInD16

@[simp] theorem mem_liftAD16 {P : AssnD16 I Γ} {γ : I.env Γ} {q : LPart 𝔸 W T.Fml} :
    q ∈ (liftAD16 T P).sat γ ↔ q.1.1 ∈ P.sat γ ∧ q.1.2 = emp ∧ q.2 = Obs.none := Iff.rfl

/-- What a cell says: the part is the cell, with no obligation token, and the formula of the lock
is precise. -/
theorem mem_cellAD16 {q : ℚ} {hq : 0 < q} {hq' : q ≤ 1} {s : Bool} {v : Tm S .pure Γ (.base T.lck)}
    {R : FmlInD16 T Γ} {γ : I.env Γ} {p : LPart 𝔸 W T.Fml} :
    p ∈ (cellAD16 q hq hq' s v R).sat γ ↔
      p.1 = cellAtD16 q hq hq' s v R γ ∧ p.2 = Obs.none ∧ Precise T.sem (R.at γ) := Iff.rfl

end Ref

end SSA
