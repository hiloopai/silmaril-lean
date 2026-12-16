module

public import Silmaril.SSA.KrishnaswamiErasure.RA.Cons.Thms
public import Silmaril.SSA.KrishnaswamiCAS.RA.Atomic.SafeLoop.Thms
public import Silmaril.SSA.KrishnaswamiErasure.RA.SafeXNames.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Valid.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.SafetyNode.Thms
public import Silmaril.SSA.KrishnaswamiErasure.Conc.PostP.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafetyX.lean
   Revision 38a3f6c3eb04c11840c4aebe570a09fdc1219ede. See docs/ssa/ssa-v2/krishnaswami-erasure.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

end SSA.Designated

namespace SSA.RAV.Erasure

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type} [NomSepAlg 𝔸 W] {Mem : Type}
  [NomSepAlg 𝔸 Mem] (R : Erasure 𝔸 W Mem) {Fml : Type} [Nominal 𝔸 Fml]

/-- The erasure of a part is equivariant. -/
theorem eraseP_smul (π : FinPerm 𝔸) (p : Part 𝔸 Mem Fml) : R.eraseP (π • p) = π • R.eraseP p :=
  Prod.ext (R.erase_smul π p.1) rfl

end SSA.RAV.Erasure

namespace SSA.Designated

open Nom SepAlg _root_.SSA.Ref
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W] {I : Interpretation 𝔸 𝒟 W} {Mem : Type} [NomSepAlg 𝔸 Mem]
  {T : ThrModel I 𝒩} {l : S.LTy}

/-- RA-safety with the clauses of `E`, for a postcondition of the calculus, read through the
erasure. -/
def RSafeXP (Er : RAV.Erasure 𝔸 W Mem) (MR : Machine 𝔸 (I.sig.withView 𝔸) Mem)
    (E : RAV.XFam 𝔸 I.sig Mem T.Fml) (Post : PostL T l) (D : Finset 𝔸) (V : RA.View 𝔸)
    (c : T.Tr (I.lab l)) (q : LPart 𝔸 Mem T.Fml) : Prop :=
  RAV.RSafeX MR (Er.semUp T.sem) E (Er.upQ fun _ => poolPost Post q.2)
    (Er.upS fun _ => (∅ : Set (Part 𝔸 W T.Fml))) D V c q.1

/-- **RA-safety with clauses as a safety relation**: a holding is a view and an RA part of the
calculus, read through the erasure. -/
noncomputable def xPart (Er : RAV.Erasure 𝔸 W Mem) (MR : Machine 𝔸 (I.sig.withView 𝔸) Mem)
    (T : ThrModel I 𝒩) (E : RAV.XFam 𝔸 I.sig Mem T.Fml) : SafeRel T where
  Rs := RA.View 𝔸 × LPart 𝔸 Mem T.Fml
  er ρ := (Er.eraseP ρ.2.1, ρ.2.2)
  Kn D ρ := Er.Cur ρ.1 ρ.2.1.1 ∧ supp (𝔸 := 𝔸) ρ.1 ⊆ D ∧ supp (𝔸 := 𝔸) ρ.2.1 ⊆ D
  safe Post D c ρ := RSafeXP Er MR E Post D ρ.1 c ρ.2

variable {Er : RAV.Erasure 𝔸 W Mem} {MR : Machine 𝔸 (I.sig.withView 𝔸) Mem}
  {E : RAV.XFam 𝔸 I.sig Mem T.Fml}

/-- The meaning of a formula at a view, read through the erasure, is equivariant. -/
theorem semUp_smul_erasure (Er : RAV.Erasure 𝔸 W Mem) (T : ThrModel I 𝒩) (π : FinPerm 𝔸) (φ : T.Fml)
    (V : RA.View 𝔸) (p : Part 𝔸 Mem T.Fml) (hp : p ∈ Er.semUp T.sem φ V) :
    π • p ∈ Er.semUp T.sem (π • φ) (π • V) :=
  ⟨by rw [Er.eraseP_smul]; exact T.sem_smul π _ _ hp.1, Er.cur_smul hp.2 π⟩

end Ref

end SSA.Designated
