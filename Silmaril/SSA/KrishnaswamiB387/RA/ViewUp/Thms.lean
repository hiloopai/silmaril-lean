module

public import Silmaril.SSA.KrishnaswamiB387.RA.ViewUp.Defs
import Silmaril.Proofs.SSA.KrishnaswamiB387.RA.ViewUp

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/ViewUp.lean
   Revision b38772309c535fd1b8fd0c80639f50b3617641aa. See docs/ssa/guides/ssa-krishnaswami-b387.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

namespace Over

variable {S : ActSig.{0}} {W : Type} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {Mem : Type} [NomSepAlg 𝔸 Mem]

namespace MsgOrder

variable {R : Over M Mem} (L : R.MsgOrder) {Fml : Type} [Nominal 𝔸 Fml] {X : Type} [Nominal 𝔸 X]

/-- **RA-safety goes up.**  The meaning of the formulas is closed under `Up` (`hsem`), and a part
of a formula at a view has that view current (`hcur`).  The postconditions `Q'`, `Sp'` have what is
above the parts of `Q`, `Sp` (`hQ`, `hSp`).  Then a tree that is RA-safe at `V` with `p` for `Q`,
`Sp` is RA-safe at a view `V'` with a part `p'` above them for `Q'`, `Sp'`, knowing more names. -/
theorem rSafeD_up {semR : RSem 𝔸 Mem Fml}
    (hcur : ∀ (P : Fml) (V : RA.View 𝔸) (q : Part 𝔸 Mem Fml), q ∈ semR P V → R.Cur V q.1)
    (hsem : ∀ (P : Fml) (V₁ V₂ : RA.View 𝔸) (q₁ q₂ : Part 𝔸 Mem Fml), L.Up V₁ V₂ q₁ q₂ →
      q₁ ∈ semR P V₁ → q₂ ∈ semR P V₂)
    {Q Q' : RPostQ 𝔸 Mem Fml X} {Sp Sp' : RPostS 𝔸 Mem Fml}
    (hQ : ∀ D₁ D₂ x V₁ V₂ q₁ q₂, D₁ ⊆ D₂ → L.Up V₁ V₂ q₁ q₂ → (x, V₁, q₁) ∈ Q D₁ →
      (x, V₂, q₂) ∈ Q' D₂)
    (hSp : ∀ D₁ D₂ V₁ V₂ q₁ q₂, D₁ ⊆ D₂ → L.Up V₁ V₂ q₁ q₂ → (V₁, q₁) ∈ Sp D₁ →
      (V₂, q₂) ∈ Sp' D₂)
    {D D' : Finset 𝔸} {V V' : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p p' : Part 𝔸 Mem Fml} (hs : RSafeD R.MR semR Q Sp D V c p) (hD : D ⊆ D')
    (hV' : supp (𝔸 := 𝔸) V' ⊆ D') (hup : L.Up V V' p p') :
    RSafeD R.MR semR Q' Sp' D' V' c p' :=
  proof_rSafeD_up L hcur hsem hQ hSp hs hD hV' hup

/-- **RA-safety is monotone in the view**, among the views that are current for the part, if the
meaning of the formulas and the postconditions are closed under `Up`: under a larger view of the
thread and larger message views in the part, where the view is current for the part. -/
theorem rSafeD_mono_view {semR : RSem 𝔸 Mem Fml}
    (hcur : ∀ (P : Fml) (V : RA.View 𝔸) (q : Part 𝔸 Mem Fml), q ∈ semR P V → R.Cur V q.1)
    (hsem : ∀ (P : Fml) (V₁ V₂ : RA.View 𝔸) (q₁ q₂ : Part 𝔸 Mem Fml), L.Up V₁ V₂ q₁ q₂ →
      q₁ ∈ semR P V₁ → q₂ ∈ semR P V₂)
    {Q : RPostQ 𝔸 Mem Fml X} {Sp : RPostS 𝔸 Mem Fml}
    (hQ : ∀ D₁ D₂ x V₁ V₂ q₁ q₂, D₁ ⊆ D₂ → L.Up V₁ V₂ q₁ q₂ → (x, V₁, q₁) ∈ Q D₁ →
      (x, V₂, q₂) ∈ Q D₂)
    (hSp : ∀ D₁ D₂ V₁ V₂ q₁ q₂, D₁ ⊆ D₂ → L.Up V₁ V₂ q₁ q₂ → (V₁, q₁) ∈ Sp D₁ →
      (V₂, q₂) ∈ Sp D₂)
    {D : Finset 𝔸} {V V' : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml}
    (hs : RSafeD R.MR semR Q Sp D V c p) (hV : V ≤ V') (hV' : supp (𝔸 := 𝔸) V' ⊆ D)
    (hc : R.Cur V' p.1) : RSafeD R.MR semR Q Sp D V' c p :=
  L.rSafeD_up hcur hsem hQ hSp hs subset_rfl hV' (L.up_refl hV hc)

/-! ## Lifts are closed -/

variable {sem : Fml → Set (Part 𝔸 W Fml)}

omit [Nominal 𝔸 Fml] in
/-- The erasure of a part above a part is the same. -/
theorem eraseP_up {V V' : RA.View 𝔸} {q q' : Part 𝔸 Mem Fml} (h : L.Up V V' q q') :
    R.eraseP q' = R.eraseP q :=
  Prod.ext (L.erase_le h.2.1).symm h.2.2.1.symm

omit [Nominal 𝔸 Fml] in
/-- The lift of an SC meaning of the formulas is closed under `Up`. -/
theorem semUp_up (P : Fml) (V₁ V₂ : RA.View 𝔸) (q₁ q₂ : Part 𝔸 Mem Fml) (h : L.Up V₁ V₂ q₁ q₂)
    (hq : q₁ ∈ R.semUp sem P V₁) : q₂ ∈ R.semUp sem P V₂ :=
  ⟨(L.eraseP_up h).symm ▸ hq.1, h.2.2.2⟩

omit [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
/-- The lift of an SC postcondition that is monotone in the names known is closed under `Up`. -/
theorem upQ_up {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂)
    (D₁ D₂ : Finset 𝔸) (x : X) (V₁ V₂ : RA.View 𝔸) (q₁ q₂ : Part 𝔸 Mem Fml) (hD : D₁ ⊆ D₂)
    (h : L.Up V₁ V₂ q₁ q₂) (hq : (x, V₁, q₁) ∈ R.upQ Q D₁) : (x, V₂, q₂) ∈ R.upQ Q D₂ :=
  ⟨(L.eraseP_up h).symm ▸ hQ D₁ D₂ hD hq.1, h.2.2.2⟩

omit [Nominal 𝔸 Fml] in
theorem upS_up {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    (D₁ D₂ : Finset 𝔸) (V₁ V₂ : RA.View 𝔸) (q₁ q₂ : Part 𝔸 Mem Fml) (hD : D₁ ⊆ D₂)
    (h : L.Up V₁ V₂ q₁ q₂) (hq : (V₁, q₁) ∈ R.upS Sp D₁) : (V₂, q₂) ∈ R.upS Sp D₂ :=
  ⟨(L.eraseP_up h).symm ▸ hSp D₁ D₂ hD hq.1, h.2.2.2⟩

/-- RA-safety for lifted postconditions goes up: to a larger view and a part with larger message
views, for which the view is current.  Nothing is asked of the view and the part of the start. -/
theorem rSafeD_up_lift {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂)
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂) {D D' : Finset 𝔸} {V V' : RA.View 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p p' : Part 𝔸 Mem Fml}
    (hs : RSafeD R.MR (R.semUp sem) (R.upQ Q) (R.upS Sp) D V c p) (hD : D ⊆ D')
    (hV' : supp (𝔸 := 𝔸) V' ⊆ D') (hup : L.Up V V' p p') :
    RSafeD R.MR (R.semUp sem) (R.upQ Q) (R.upS Sp) D' V' c p' :=
  L.rSafeD_up (semR := R.semUp sem) (fun _ _ _ hq => hq.2) (L.semUp_up (sem := sem)) (L.upQ_up hQ) (L.upS_up hSp) hs hD
    hV' hup

end MsgOrder

end Over

end RAV

end SSA
