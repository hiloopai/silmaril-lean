module

public import Silmaril.SSA.KrishnaswamiStartedTotal.Thread.PoolTotClSeq.Thms
public import Silmaril.SSA.KrishnaswamiStartedTotal.Thread.PoolStartPart.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolValidNode.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidFrame.Thms
public import Silmaril.SSA.KrishnaswamiFrameRuns.Thread.PoolLeRFrameRuns.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolValidNames.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidForget.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDTotNames.Thms
import Silmaril.Proofs.SSA.KrishnaswamiStartedTotal.Thread.PoolTotClLaws

/-!
**Neel Krishnaswami**, SSA-v2, `lean/SSA/SC/Thread/PoolTotClLaws.lean` at `5f8fd950`.
See the [notice](../../../../../NOTICES/KrishnaswamiSSA/README.md) and
[version guide](../../../../../docs/ssa/ssa-v2/krishnaswami-started-total.md).
-/

public section

universe u

namespace SSA.V5f8fd950.SC.Pool

open _root_.SSA.Pool
open _root_.SSA.SC.Pool (TotClBelow)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {lvl : Fml → ℕ}

/-- Fold one unfolding with hereditary continuations. Return and stop posts must grow with the reservation. -/
theorem TotCl.fold (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml} {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hQ : ∀ O D₁ D₂, D₁ ⊆ D₂ → Q O D₁ ⊆ Q O D₂) (hSp : ∀ O D₁ D₂, D₁ ⊆ D₂ → Sp O D₁ ⊆ Sp O D₂)
    (hF : M.SafeDTFRev True sem lvl (TotCl M sem lvl) Q Sp D c p m O) :
    TotCl M sem lvl Q Sp D c p m O :=
  TotCl.proof_fold hW hM hE hI hsem hQ hSp hF

/-- Enlarge the reservation and weaken both posts along every inclusion of reservations. -/
theorem TotCl.weaken {Q Q' : PostT 𝔸 W Fml X} {Sp Sp' : PostP 𝔸 W Fml} {D D' : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hs : TotCl M sem lvl Q Sp D c p m O) (hD : D ⊆ D')
    (hQ : ∀ O D₁ D₂, D₁ ⊆ D₂ → Q O D₁ ⊆ Q' O D₂)
    (hSp : ∀ O D₁ D₂, D₁ ⊆ D₂ → Sp O D₁ ⊆ Sp' O D₂) :
    TotCl M sem lvl Q' Sp' D' c p m O :=
  TotCl.proof_weaken hs hD hQ hSp

/-- Weaken both posts at the same reservation and lockset. -/
theorem TotCl.conseq {Q Q' : PostT 𝔸 W Fml X} {Sp Sp' : PostP 𝔸 W Fml} {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hs : TotCl M sem lvl Q Sp D c p m O) (hQ : ∀ O D, Q O D ⊆ Q' O D)
    (hS : ∀ O D, Sp O D ⊆ Sp' O D) : TotCl M sem lvl Q' Sp' D c p m O :=
  TotCl.proof_conseq hs hQ hS

/-- Frame a compatible part when the stop post is empty. -/
theorem TotCl.frame (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Q : PostT 𝔸 W Fml X} {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p f pf : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hs : TotCl M sem lvl Q (fun _ _ => ∅) D c p m O) (hj : Join p f pf) :
    TotCl M sem lvl (Machine.framePostT Q f) (fun _ _ => ∅) D c pf m O :=
  TotCl.proof_frame hW hsem hs hj

/-- Record that the exit reservation supports the returned part. The stop post is empty. -/
theorem TotCl.names (hW1 : NomSepAlg.W1 𝔸 W) {Q : PostT 𝔸 W Fml X} {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hp : supp p ⊆ D) (hs : TotCl M sem lvl Q (fun _ _ => ∅) D c p m O) :
    TotCl M sem lvl (fun O D => {y | y ∈ Q O D ∧ supp y.2 ⊆ D}) (fun _ _ => ∅) D c p m O :=
  TotCl.proof_names hW1 hp hs

/-- Shrink the reservation for supported code, part and return post. Record support at exit. -/
theorem TotCl.forget_names (hW1 : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Q₀ : Finset ℕ → Set (X × Part 𝔸 W Fml)} {D s : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hQ : ∀ O, Supports (↑D : Set 𝔸) (Q₀ O)) (hc : Supports (↑D : Set 𝔸) c) (hp : supp p ⊆ D)
    (hs : TotCl M sem lvl (fun O _ => Q₀ O) (fun _ _ => ∅) (D ∪ s) c p m O) :
    TotCl M sem lvl (Machine.namesPostT Q₀) (fun _ _ => ∅) D c p m O :=
  TotCl.proof_forget_names hW1 hE hsem hQ hc hp hs

end SSA.V5f8fd950.SC.Pool
