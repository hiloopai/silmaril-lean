module

public import Silmaril.SSA.KrishnaswamiB387.RA.ViewUp.Thms
public import Silmaril.SSA.KrishnaswamiDec16.RA.ConsTot.Thms
public import Silmaril.SSA.KrishnaswamiB387.RA.Mem.Thms
import Silmaril.Proofs.SSA.KrishnaswamiB387.RA.ViewUpTot

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/ViewUpTot.lean
   Revision b38772309c535fd1b8fd0c80639f50b3617641aa. See docs/ssa/guides/ssa-krishnaswami-b387.md. -/

/-!
# View monotonicity with levels

The RA-D comparison preserves the level and obligations. It uses induction
on total safety and the corresponding partial result for the other mode.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

namespace Over

namespace MsgOrder

variable {S : ActSig.{0}} {W : Type} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {Mem : Type} [NomSepAlg 𝔸 Mem] {R : Over M Mem}
  (L : R.MsgOrder) {Fml : Type} [Nominal 𝔸 Fml] {X : Type} [Nominal 𝔸 X] {tot : Prop}
  {lvl : Fml → ℕ}

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 Mem] [Nominal 𝔸 Fml] in
/-- A part with the tokens of a part that has no held cell has no held cell. -/
theorem noHeld_of_tok {q q' : Part 𝔸 Mem Fml} (htok : q.2 = q'.2) (h : NoHeld q) : NoHeld q' :=
  proof_noHeld_of_tok htok h

/-- **RA-safety with levels goes up.**  The hypotheses are those of `rSafeD_up`, with the
lockset. -/
theorem rSafeDTot_up {semR : RSem 𝔸 Mem Fml}
    (hcur : ∀ (P : Fml) (V : RA.View 𝔸) (q : Part 𝔸 Mem Fml), q ∈ semR P V → R.Cur V q.1)
    (hsem : ∀ (P : Fml) (V₁ V₂ : RA.View 𝔸) (q₁ q₂ : Part 𝔸 Mem Fml), L.Up V₁ V₂ q₁ q₂ →
      q₁ ∈ semR P V₁ → q₂ ∈ semR P V₂)
    {Q Q' : RPostQT 𝔸 Mem Fml X} {Sp Sp' : RPostST 𝔸 Mem Fml}
    (hQ : ∀ O D₁ D₂ x V₁ V₂ q₁ q₂, D₁ ⊆ D₂ → L.Up V₁ V₂ q₁ q₂ → (x, V₁, q₁) ∈ Q O D₁ →
      (x, V₂, q₂) ∈ Q' O D₂)
    (hSp : ∀ O D₁ D₂ V₁ V₂ q₁ q₂, D₁ ⊆ D₂ → L.Up V₁ V₂ q₁ q₂ → (V₁, q₁) ∈ Sp O D₁ →
      (V₂, q₂) ∈ Sp' O D₂)
    {D D' : Finset 𝔸} {V V' : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p p' : Part 𝔸 Mem Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hs : RSafeDTot R.MR tot semR lvl Q Sp D V c p m O) (hD : D ⊆ D')
    (hV' : supp (𝔸 := 𝔸) V' ⊆ D') (hup : L.Up V V' p p') :
    RSafeDTot R.MR tot semR lvl Q' Sp' D' V' c p' m O :=
  proof_rSafeDTot_up L hcur hsem hQ hSp hs hD hV' hup

/-- **RA-safety with levels is monotone in the view**, among the views that are current for the
part, if the meaning of the formulas and the postconditions are closed under `Up`. -/
theorem rSafeDTot_mono_view {semR : RSem 𝔸 Mem Fml}
    (hcur : ∀ (P : Fml) (V : RA.View 𝔸) (q : Part 𝔸 Mem Fml), q ∈ semR P V → R.Cur V q.1)
    (hsem : ∀ (P : Fml) (V₁ V₂ : RA.View 𝔸) (q₁ q₂ : Part 𝔸 Mem Fml), L.Up V₁ V₂ q₁ q₂ →
      q₁ ∈ semR P V₁ → q₂ ∈ semR P V₂)
    {Q : RPostQT 𝔸 Mem Fml X} {Sp : RPostST 𝔸 Mem Fml}
    (hQ : ∀ O D₁ D₂ x V₁ V₂ q₁ q₂, D₁ ⊆ D₂ → L.Up V₁ V₂ q₁ q₂ → (x, V₁, q₁) ∈ Q O D₁ →
      (x, V₂, q₂) ∈ Q O D₂)
    (hSp : ∀ O D₁ D₂ V₁ V₂ q₁ q₂, D₁ ⊆ D₂ → L.Up V₁ V₂ q₁ q₂ → (V₁, q₁) ∈ Sp O D₁ →
      (V₂, q₂) ∈ Sp O D₂)
    {D : Finset 𝔸} {V V' : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml}
    {m : WithTop ℕ} {O : Finset ℕ} (hs : RSafeDTot R.MR tot semR lvl Q Sp D V c p m O)
    (hV : V ≤ V') (hV' : supp (𝔸 := 𝔸) V' ⊆ D) (hc : R.Cur V' p.1) :
    RSafeDTot R.MR tot semR lvl Q Sp D V' c p m O :=
  L.rSafeDTot_up hcur hsem hQ hSp hs subset_rfl hV' (L.up_refl hV hc)

/-- RA-safety with levels for lifted postconditions goes up. -/
theorem rSafeDTot_up_lift {sem : Fml → Set (Part 𝔸 W Fml)} {Q : PostT 𝔸 W Fml X}
    {Sp : PostP 𝔸 W Fml} (hQ : ∀ O D₁ D₂, D₁ ⊆ D₂ → Q O D₁ ⊆ Q O D₂)
    (hSp : ∀ O D₁ D₂, D₁ ⊆ D₂ → Sp O D₁ ⊆ Sp O D₂) {D D' : Finset 𝔸} {V V' : RA.View 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p p' : Part 𝔸 Mem Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hs : RSafeDTot R.MR tot (R.semUp sem) lvl (R.upQT Q) (R.upST Sp) D V c p m O) (hD : D ⊆ D')
    (hV' : supp (𝔸 := 𝔸) V' ⊆ D') (hup : L.Up V V' p p') :
    RSafeDTot R.MR tot (R.semUp sem) lvl (R.upQT Q) (R.upST Sp) D' V' c p' m O :=
  L.rSafeDTot_up (semR := R.semUp sem) (fun _ _ _ hq => hq.2) (L.semUp_up (sem := sem))
    (fun O => L.upQ_up (hQ O)) (fun O => L.upS_up (hSp O)) hs hD hV' hup

end MsgOrder

end Over

end RAV

end SSA
