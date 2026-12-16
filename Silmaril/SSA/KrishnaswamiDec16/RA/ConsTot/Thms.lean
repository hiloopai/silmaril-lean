module

public import Silmaril.SSA.KrishnaswamiDec16.RA.ConsTot.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.RA.ConsTot

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/ConsTot.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

namespace Over

variable {S : ActSig.{0}} {W : Type} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {Mem : Type} [NomSepAlg 𝔸 Mem] (R : Over M Mem)
  {Fml : Type} [Nominal 𝔸 Fml] {X : Type} [Nominal 𝔸 X]

variable {tot : Prop} {sem : Fml → Set (Part 𝔸 W Fml)} {lvl : Fml → ℕ}

/-- **(RA-C) with levels, from SC to RA.**  The hypotheses are those of `rSafeD_of_safeD`. -/
theorem rSafeDTot_of_safeDTot {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml}
    (hQ : ∀ O D₁ D₂, D₁ ⊆ D₂ → Q O D₁ ⊆ Q O D₂) (hSp : ∀ O D₁ D₂, D₁ ⊆ D₂ → Sp O D₁ ⊆ Sp O D₂)
    {D : Finset 𝔸} {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml}
    {m : WithTop ℕ} {O : Finset ℕ} (hc : R.Cur V p.1) (hV : supp (𝔸 := 𝔸) V ⊆ D)
    (hs : M.SafeDTotRev tot sem lvl Q Sp D c (R.eraseP p) m O) :
    RSafeDTot R.MR tot (R.semUp sem) lvl (R.upQT Q) (R.upST Sp) D V c p m O :=
  proof_rSafeDTot_of_safeDTot R hQ hSp hc hV hs

/-- **(RA-C) with levels, from RA to SC.**  The hypotheses are those of `safeD_of_rSafeD`. -/
theorem safeDTot_of_rSafeDTot {Q : PostT 𝔸 W Fml X}
    {Sp : PostP 𝔸 W Fml} {D : Finset 𝔸} {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 Mem Fml} {m : WithTop ℕ} {O : Finset ℕ} (hc : R.Cur V p.1)
    (hp : supp (𝔸 := 𝔸) p.1 ⊆ D)
    (hs : RSafeDTot R.MR tot (R.semUp sem) lvl (R.upQT Q) (R.upST Sp) D V c p m O) :
    M.SafeDTotRev tot sem lvl Q Sp D c (R.eraseP p) m O :=
  proof_safeDTot_of_rSafeDTot R hc hp hs

/-- **(RA-C) with levels.**  At a view that is current for the part, with the names of the view and
of the memory of the part known, a thread tree is RA-safe with no infinite run, for the lifts of the
postconditions, exactly if it is SC-safe with no infinite run with the erasure of the part. -/
theorem rSafeDTot_iff {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml}
    (hQ : ∀ O D₁ D₂, D₁ ⊆ D₂ → Q O D₁ ⊆ Q O D₂) (hSp : ∀ O D₁ D₂, D₁ ⊆ D₂ → Sp O D₁ ⊆ Sp O D₂)
    {D : Finset 𝔸} {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml}
    {m : WithTop ℕ} {O : Finset ℕ} (hc : R.Cur V p.1) (hV : supp (𝔸 := 𝔸) V ⊆ D)
    (hp : supp (𝔸 := 𝔸) p.1 ⊆ D) :
    RSafeDTot R.MR tot (R.semUp sem) lvl (R.upQT Q) (R.upST Sp) D V c p m O ↔
      M.SafeDTotRev tot sem lvl Q Sp D c (R.eraseP p) m O :=
  ⟨R.safeDTot_of_rSafeDTot hc hp, R.rSafeDTot_of_safeDTot hQ hSp hc hV⟩

/-- (RA-C) with levels, for postconditions that grow with the names known (`MonoD`,
`Thread/Safe.lean`).  Those of a typing judgement do not read the names known (`Ref.SafeAtT`), and
those of a pool are monotone (`postQ_mono`, `postS_mono`). -/
theorem rSafeDTot_iff_monoD {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml}
    (hQ : MonoD Q) (hSp : MonoD Sp) {D : Finset 𝔸} {V : RA.View 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hc : R.Cur V p.1) (hV : supp (𝔸 := 𝔸) V ⊆ D) (hp : supp (𝔸 := 𝔸) p.1 ⊆ D) :
    RSafeDTot R.MR tot (R.semUp sem) lvl (R.upQT Q) (R.upST Sp) D V c p m O ↔
      M.SafeDTotRev tot sem lvl Q Sp D c (R.eraseP p) m O :=
  R.rSafeDTot_iff (fun O _ _ h => hQ O h) (fun O _ _ h => hSp O h) hc hV hp

end Over

end RAV

end SSA
