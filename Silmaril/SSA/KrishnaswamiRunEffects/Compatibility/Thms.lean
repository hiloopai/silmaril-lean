module

public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffRBind.Thms
public import Silmaril.SSA.KrishnaswamiRunEffects.Conc.EffOrder.Thms
public import Silmaril.SSA.RunEffects.Reserved.Thms

/-!
# Using Krishnaswami's pool effects in component typings

Silmaril compares its implementation of §7 at `0af874d6` with
**Neel Krishnaswami**’s pool predicates, start condition and typing clauses
at `8534662a`. The identifications require no machine laws. The implication
from determinacy to nonblocking applies his later theorem at `94785256`.
-/

public section

namespace SSA.RunEffects.Reserved

universe u

open Nom Pool Refinement
open scoped ProdAlg

variable {A F W X : Type u} [DecidableEq A] [Infinite A] [Nominal A F] {S : ActSig.{u}}
  [NomSepAlg A W] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {Sp : Finset A → Set (Part A W F)} {D : Finset A}
  {c : Tree (thrSigF A F S).R X} {p : Part A W F}

theorem roR_eq : RoR M sem D c p = Pool.RoR M sem D c p := rfl

theorem detR_eq : DetR M sem D c p = Pool.DetR M sem D c p := rfl

omit [∀ k, Nominal A (S.Arg k)] in
theorem nbR_eq : NbR M sem Sp D c p = Pool.NbR M sem Sp D c p := rfl

theorem unitR_eq (π : Pred) : UnitR M sem D c p π = Pool.UnitR M sem π D c p := by
  cases π <;> rfl

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] in
theorem Admits.hasStart (a : Admits sem c p) (D : Finset A) : Pool.HasStart S X sem D p :=
  let ⟨K, _, _, _, _, st, fit⟩ := a
  HasStart.of_start (D₁ := D ∪ K) Finset.subset_union_left (st.mono Finset.subset_union_right) fit

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] in
theorem Admits.of_hasStart (h : Pool.HasStart S X sem D p) : Admits sem c p :=
  let ⟨_, _, _, _, _, _, _, _, st, fit⟩ := h
  Admits.of_start st (fits_one_iff.mp fit)

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] in
/-- In particular the condition does not depend on the tree or reservation. -/
theorem Admits.iff_hasStart : Admits sem c p ↔ Pool.HasStart S X sem D p :=
  ⟨fun a => a.hasStart D, Admits.of_hasStart⟩

/-- Under I0 a deterministic witness rules out joint deadlock even at
the original reservation. This implication concerns the pool only. -/
theorem nb_of_author_det (hw : NomSepAlg.W1 A W) (he : M.Equivariant)
    (h0 : ∀ a w, M.step a w ≠ some ∅)
    (hs : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))
    (hc : Supports (↑D : Set A) c) (h : Pool.DetR M sem D c p) :
    Pool.NbR M sem (fun _ => ∅) D c p :=
  Pool.DetR.nbR hw he hs h0 hc h

end SSA.RunEffects.Reserved

namespace SSA.RunEffects.Reserved

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}
  {μ : Mode} {L : LTyR T.parts Γ l} {N : LTyR T.parts Γ k}
  {r : CTm T Γ ξ l .reg} {t : CTm T Γ ξ l (.lab k)} {P : CAssn T Γ}
  {δ : Fx} {π : Pred} {D : Finset A} {q : LPart A W T.Fml}
  {c : T.Tr (I.lab l)}

/-- The destination component is identical. The pool component reorders
the arguments of the predicate dispatcher. -/
theorem EffAtR.author_iff :
    EffAtR π L D c q ↔ Designated.SC.EffAtR π L D c q := by
  rw [EffAtR, unitR_eq]
  rfl

theorem CEffReg.author_iff : CEffReg L r P δ ↔ CEffRegR L r P δ := by
  simp only [CEffReg, CEffRegR, EffAtR.author_iff]

theorem CEffLab.author_iff : CEffLab L t N ↔ CEffLabR L t N := by
  simp only [CEffLab, CEffLabR, EffAtR.author_iff]

/-- Both safety modes use the same effect clause. -/
theorem Reg.author_iff :
    Reg μ L r P δ ↔ (safety T μ).ValidReg L r P ∧ CEffRegR L r P δ :=
  and_congr_right fun _ => CEffReg.author_iff

theorem Lab.author_iff :
    Lab μ L t N ↔ (safety T μ).ValidLab L t N ∧ CEffLabR L t N :=
  and_congr_right fun _ => CEffLab.author_iff

namespace Example

open RunEffects.Example

variable (x : ℚ) (hx : 0 < x) (hu : x ≤ 1)

/-- Only the whole share guarantees nonblocking acquisition. -/
theorem author_nb_iff :
    CEffRegR (after (A := A) x hx hu) takeLock (before x hx hu) Fx.nbOnly ↔ x = 1 :=
  ⟨fun h => (nb_iff x hx hu).mp ⟨(typed x hx hu).1, CEffReg.author_iff.mpr h⟩,
    fun h => CEffReg.author_iff.mp ((nb_iff x hx hu).mpr h).2⟩

/-- A proper share admits exactly the empty set of promises. -/
theorem author_share_iff (lt : x < 1) (δ : Fx) :
    CEffRegR (after (A := A) x hx hu) takeLock (before x hx hu) δ ↔ ∀ π, ¬ δ.has π :=
  ⟨fun h => (share_iff x hx hu lt δ).mp ⟨(typed x hx hu).1, CEffReg.author_iff.mpr h⟩,
    fun h => CEffReg.author_iff.mp ((share_iff x hx hu lt δ).mpr h).2⟩

end Example

end SSA.RunEffects.Reserved
