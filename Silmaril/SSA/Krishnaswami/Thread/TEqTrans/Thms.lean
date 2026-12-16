module

public import Silmaril.SSA.Krishnaswami.Thread.TEqTrans.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.TEqTrans

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEqTrans.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]

section Gives

variable {sem : Fml → Set (Part 𝔸 W Fml)} {G G' G₂ : Finset 𝔸} {p p' : Part 𝔸 W Fml}
  {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k} {r : ThrKind.Ret 𝔸 k} {m : EndMode Fml}

/-- What the clause of a thread node gives does not depend on the names known, but for the names
it gives being apart from them: knowing `G₂`, it gives the same part. -/
theorem Gives.change (h : Gives sem G p k v r m G' p') (hd : Disjoint G' (G₂ \ G)) :
    ∃ G₂', Gives sem G₂ p k v r m G₂' p' ∧ G₂ ⊆ G₂' ∧ G' ⊆ G ∪ G₂' :=
  Gives.proof_change h hd

end Gives

namespace Machine

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Q Q₁ Q₂ : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp Sp₁ Sp₂ : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D D₁ D₂ : Finset 𝔸} {c c' c'' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- Two related pairs of ends with the same middle are related, for the names `G` that the two
outer ends know, at which their thread nodes are safe. -/
theorem TEq.endRel_comp (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hsemL : ∀ φ p, p ∈ sem φ → LocksPrecise sem p) (hQ : Monotone Q) (hSp : Monotone Sp)
    {G G₁ G₂ : Finset 𝔸} {e e' e'' : Tree.End 𝔸 Fml S X} (hG : G ⊆ G₁ ∪ G₂)
    (hp : supp p ⊆ G) (hL : LocksPrecise sem p)
    (h₁ : EndRel sem (M.TEq sem) Q₁ Sp₁ G₁ e e' p)
    (h₂ : EndRel sem (M.TEq sem) Q₂ Sp₂ G₂ e' e'' p)
    (hs : ∀ t : FsTree 𝔸 (thrSigF 𝔸 Fml S) X, e = Sum.inr t → M.SafeD sem Q Sp G t.1 p)
    (hs'' : ∀ t : FsTree 𝔸 (thrSigF 𝔸 Fml S) X, e'' = Sum.inr t → M.SafeD sem Q Sp G t.1 p) :
    EndRel sem (fun Q Sp D c c' p => M.TransRel sem Q Sp D c c' p ∨ M.TEq sem Q Sp D c c' p)
      Q Sp G e e'' p :=
  TEq.proof_endRel_comp hE hW hsem hsemL hQ hSp hG hp hL h₁ h₂ hs hs''

/-- The composite of two equalities at the type that know other names: `c ≈_T c'` knowing `D₁`
and `c' ≈_T c''` knowing `D₂` give `c ≈_T c''` knowing `D`, if `c` and `c''` are safe knowing
`D`.  The postconditions of the two equalities are any. -/
theorem TEq.trans' (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hsemL : ∀ φ p, p ∈ sem φ → LocksPrecise sem p) (hQ : Monotone Q) (hSp : Monotone Sp)
    (hD : D ⊆ D₁ ∪ D₂) (hp : supp p ⊆ D) (hL : LocksPrecise sem p)
    (h₁ : M.TEq sem Q₁ Sp₁ D₁ c c' p) (h₂ : M.TEq sem Q₂ Sp₂ D₂ c' c'' p)
    (hs : M.SafeD sem Q Sp D c p) (hs'' : M.SafeD sem Q Sp D c'' p) :
    M.TEq sem Q Sp D c c'' p :=
  TEq.proof_trans' hE hI hW hsem hsemL hQ hSp hD hp hL h₁ h₂ hs hs''

/-- (G5) (a), transitivity, at a part whose locks have precise formulas, for postconditions that
are monotone in the names known. -/
theorem TEq.trans (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hsemL : ∀ φ p, p ∈ sem φ → LocksPrecise sem p) (hQ : Monotone Q) (hSp : Monotone Sp)
    (hL : LocksPrecise sem p) (h₁ : M.TEq sem Q Sp D c c' p) (h₂ : M.TEq sem Q Sp D c' c'' p) :
    M.TEq sem Q Sp D c c'' p :=
  TEq.trans' hE hI hW hsem hsemL hQ hSp Finset.subset_union_left h₁.unfold.part hL h₁ h₂
    h₁.unfold.safe h₂.unfold.safe'

/-- Names can be forgotten: two trees that are equal at the type knowing `D₁`, for any
postconditions, and are safe knowing `D`, are equal at the type knowing `D`. -/
theorem TEq.forget (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hsemL : ∀ φ p, p ∈ sem φ → LocksPrecise sem p) (hQ : Monotone Q) (hSp : Monotone Sp)
    (hp : supp p ⊆ D) (hL : LocksPrecise sem p) (h : M.TEq sem Q₁ Sp₁ D₁ c c' p)
    (hs : M.SafeD sem Q Sp D c p) (hs' : M.SafeD sem Q Sp D c' p) : M.TEq sem Q Sp D c c' p :=
  TEq.proof_forget hE hI hW hsem hsemL hQ hSp hp hL h hs hs'

/-- (K3) (i) for `≈_T`: names that are not names of the trees, of the part or of the
postconditions are forgotten, and at the end the names of the part are known. -/
theorem TEq.forget_names (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hsemL : ∀ φ p, p ∈ sem φ → LocksPrecise sem p) {Q₀ : Set (X × Part 𝔸 W Fml)}
    {S₀ : Set (Part 𝔸 W Fml)} {s : Finset 𝔸} (hQ : Supports (↑D : Set 𝔸) Q₀)
    (hS : Supports (↑D : Set 𝔸) S₀) (hc : Supports (↑D : Set 𝔸) c)
    (hc' : Supports (↑D : Set 𝔸) c') (hp : supp p ⊆ D) (hL : LocksPrecise sem p)
    (h : M.TEq sem (fun _ => Q₀) (fun _ => S₀) (D ∪ s) c c' p) :
    M.TEq sem (namesPost Q₀) (namesStop S₀) D c c' p :=
  TEq.proof_forget_names hE hI hW hsem hsemL hQ hS hc hc' hp hL h

end Machine

end SSA
