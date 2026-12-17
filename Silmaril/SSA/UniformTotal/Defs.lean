module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.ValidTot.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeR.Thms

/-! Independent Silmaril definitions for **Neel Krishnaswami**'s *ssa-v2*,
`notes/concurrent/total-runs.md` §§3.4–4 at
`d074be4b2ee66ad5192b7889c8ffc0100a9e300d`.
See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section

namespace SSA.Pool.TotalBounds

open Designated Designated.Ref Designated.SC Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}

/-- A specified upper tree at one holding and reservation. The second
conjunct is exactly SC's total triple at every allowed ceiling and lockset. -/
def Bounds (Post : PostL T l) (D : Finset A) (c b : T.Tr (I.lab l)) (q : LPart A W T.Fml) : Prop :=
  LeRet I.Mt T.sem D c b q.1 ∧ ∀ m O, q.2.Allows m O → SafePT Post D b q m O

/-- One tree before choosing a holding or a supporting reservation. -/
def Uniform (Post : PostL T l) (s : Finset A) (c : T.Tr (I.lab l)) (P : Set (LPart A W T.Fml)) : Prop :=
  ∃ b, ∀ q ∈ P, ∀ D, s ⊆ D → supp q.1 ⊆ D → Bounds Post D c b q

/-- One tree per holding, still valid for every supporting reservation. -/
def Pointwise (Post : PostL T l) (s : Finset A) (c : T.Tr (I.lab l)) (P : Set (LPart A W T.Fml)) : Prop :=
  ∀ q ∈ P, ∃ b, ∀ D, s ⊆ D → supp q.1 ⊆ D → Bounds Post D c b q

/-- The proposed uniform reading for a region, with effects left out. -/
def Reg (L : LTyR T.parts Γ l) (r : CTm T Γ ξ l .reg) (P : CAssn T Γ) : Prop :=
  ∀ γ, Uniform (T := T) (L.at γ) (supp γ) (r.den γ) (P.sat γ)

/-- For a label the input argument, like the environment, precedes the witness. -/
def Lab (L : LTyR T.parts Γ l) (t : CTm T Γ ξ l (.lab k)) (P : LTyR T.parts Γ k) : Prop :=
  ∀ γ e, Uniform (T := T) (L.at γ) (supp γ ∪ supp e) (t.den γ e) (P.at γ e)

end SSA.Pool.TotalBounds
