module

public import Silmaril.SSA.KrishnaswamiStartedTotal.Thread.PoolTotBelow.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolValidSeq.Thms
import Silmaril.Proofs.SSA.KrishnaswamiStartedTotal.Thread.PoolTotClSeq

/-!
**Neel Krishnaswami**, SSA-v2, `lean/SSA/SC/Thread/PoolTotClSeq.lean` at `5f8fd950`.
See the [notice](../../../../../NOTICES/KrishnaswamiSSA/README.md) and
[version guide](../../../../../docs/ssa/ssa-v2/krishnaswami-started-total.md).
-/

public section

universe u

namespace SSA.V5f8fd950.SC.Pool

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {lvl : Fml → ℕ}

/-- `ret x` with a part of the postcondition is in (T⇓), for a postcondition that grows with the
names known. -/
theorem TotCl.ret {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml} {D : Finset 𝔸} {x : X}
    {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hQ : ∀ O D₁ D₂, D₁ ⊆ D₂ → Q O D₁ ⊆ Q O D₂)
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X))
    (hm : (x, p) ∈ Q O D) : TotCl M sem lvl Q Sp D (Tree.ret x) p m O :=
  TotCl.proof_ret hQ hx hm

/-- Sequence two trees in hereditary closure. Check the continuation on supported
returns at every larger reservation and lockset admitted by the first post. -/
theorem TotCl.bind (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {d : X → Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    {Q : PostT 𝔸 W Fml X} {Q' : PostT 𝔸 W Fml Y} {Sp : PostP 𝔸 W Fml}
    {sd : Finset 𝔸} (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D)
    (hc : TotCl M sem lvl Q Sp D c p m O)
    (hk : ∀ O' D' x p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) →
      (x, p') ∈ Q O' D' → TotCl M sem lvl Q' Sp D' (d x) p' m O') :
    TotCl M sem lvl Q' Sp D (Tree.bind c d) p m O :=
  TotCl.proof_bind hW hM hE hI hsem hd hsd hc hk

/-- Restrict the return post to parts admitting a start. The stop post is unchanged. -/
theorem TotCl.hasStart (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ}
    {O : Finset ℕ} {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml}
    (hQ : ∀ O D₁ D₂, D₁ ⊆ D₂ → Q O D₁ ⊆ Q O D₂) (h : TotCl M sem lvl Q Sp D c p m O) :
    TotCl M sem lvl (fun O D => {y | y ∈ Q O D ∧ HasStart S X sem ∅ y.2}) Sp D c p m O :=
  TotCl.proof_hasStart hW hM hE hI hsem hQ h

/-- Close a loop in hereditary safety with a well-founded variant. The next
variant may depend on the part and is existential in the body post. -/
theorem TotCl.dagger (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {ι : Type*} {r : ι → ι → Prop} (hr : WellFounded r)
    {c : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)} {sc : Finset 𝔸}
    (hcs : FunSupports (↑sc : Set 𝔸) c) {Q : PostT 𝔸 W Fml Y} {J : ι → PostT 𝔸 W Fml X}
    {Sp : PostP 𝔸 W Fml} {m : WithTop ℕ}
    (hQ : ∀ O D₁ D₂, D₁ ⊆ D₂ → Q O D₁ ⊆ Q O D₂)
    (hc : ∀ n O D x p, sc ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) → (x, p) ∈ J n O D →
      TotCl M sem lvl (fun O D => sumPost (Q O D) {y | ∃ n', r n' n ∧ y ∈ J n' O D}) Sp D
        (c x) p m O)
    {n : ι} {D : Finset 𝔸} {x : X} {p : Part 𝔸 W Fml} {O : Finset ℕ} (hsc : sc ⊆ D)
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X))
    (hm : (x, p) ∈ J n O D) :
    TotCl M sem lvl Q Sp D (Tree.dagger c x) p m O :=
  TotCl.proof_dagger hW hM hE hI hsem hr hcs hQ hc hsc hx hm

end SSA.V5f8fd950.SC.Pool
