module

public import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolValid.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolForget.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDNames.Thms
import Silmaril.Proofs.SSA.KrishnaswamiPoolLaws.Thread.PoolValidForget

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolValidForget.lean
   Revision 0073283811a26494f0d9949b79fb87b73d97a6fe. See docs/ssa/ssa-v2/krishnaswami-pool-laws.md. -/

/-!
# (forget), for a triple on runs (invariant-safety.md §4, (J5))

A tree that the names `D` support, and that is valid on runs knowing `D` and `s`, is valid knowing `D`
alone (`ValidRuns`, `PoolValid.lean`), for a postcondition and a set at `stop` that do not tell `s` from other
names.

A run of the pool knowing fewer names is, up to a renaming that fixes the names known at the
start, a run knowing `s` besides (`more_sim`, `PoolForget.lean`).  So a state of a run knowing `D` is the
renaming of a state of a run knowing `D ∪ s`, which is as validity asks.  What is asked is carried
back:

* `ThrFault.smul`: **a fault renamed is a fault**, if the machine and the formulas are equivariant.
* `ThrFault.more`: a fault of a thread whose tree the names known support is a fault knowing more:
  the outcome that does not keep the frame has its new names apart from the names known, and it
  is renamed so that they are apart from the others too.  (The converse is `ThrFault.mono`.)
* `LFault.rename`: so a pool with a fault, renamed and knowing more, has a fault.
* `ValidRuns.forget`: **(forget).**  `ValidRuns.forget_const`: for a postcondition and a set at `stop` that
  do not depend on the names known and that `D` supports, the form of the interface.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {o : Option Fml}
  {σ : Cfg 𝔸 S W Fml X}

/-! ## The fault of a thread, renamed -/

/-- **A fault renamed is a fault.** -/
theorem ThrFault.smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) (h : ThrFault M sem D c p o) :
    ThrFault M sem (D.map π.toEmbedding) (π • c) (π • p) (π • o) :=
  ThrFault.proof_smul hE hsem π h

/-- **A fault is a fault knowing more**, if the names known support the tree.  Only the outcome of
an action that does not keep the frame mentions the names known: its new names are apart from
them.  A renaming that fixes the names known, the state and the frame moves the new names off
the others, and the outcome renamed is an outcome that does not keep the frame. -/
theorem ThrFault.more (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    (hc : Supports (↑D : Set 𝔸) c) (s : Finset 𝔸) (h : ThrFault M sem D c p o) :
    ThrFault M sem (D ∪ s) c p o :=
  ThrFault.proof_more hE hW hc s h

/-- **A pool with a fault, renamed and knowing more, has a fault**, if the names known support its
trees. -/
theorem LFault.rename (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) (s : Finset 𝔸)
    (hsup : ∀ t c p, σ.pool.val t = some (c, p) → Supports (↑D : Set 𝔸) c)
    (h : LFault M sem D σ) : LFault M sem (D.map π.toEmbedding ∪ s) (π • σ) :=
  LFault.proof_rename hE hW hsem π s hsup h

/-! ## (forget) -/

variable {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

/-- **(forget), for validity on runs.**  Let `D` support the tree, and let the postcondition and the
set at `stop` not tell `s` from other names: a result, renamed by a permutation that fixes `D`, that is
in the postcondition knowing the names renamed and `s`, is in it knowing the names.  Then a tree
that is valid knowing `D` and `s` is valid knowing `D`. -/
theorem ValidRuns.forget (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {s : Finset 𝔸} (hc : Supports (↑D : Set 𝔸) c)
    (hPost : ∀ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) → ∀ (D' : Finset 𝔸) (x : X)
      (r : Part 𝔸 W Fml), (π • x, π • r) ∈ Post (D'.map π.toEmbedding ∪ s) → (x, r) ∈ Post D')
    (hSp : ∀ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) → ∀ (D' : Finset 𝔸) (r : Part 𝔸 W Fml),
      π • r ∈ Sp (D'.map π.toEmbedding ∪ s) → r ∈ Sp D')
    (hv : ValidRuns M sem Post Sp (D ∪ s) c p) : ValidRuns M sem Post Sp D c p :=
  ValidRuns.proof_forget hW hE hsem hc hPost hSp hv

/-- **(forget), for a postcondition that does not depend on the names known.**  If `D` supports the tree,
the postcondition and the set at `stop`, a tree that is valid knowing `D` and `s` is valid knowing `D`. -/
theorem ValidRuns.forget_const (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {s : Finset 𝔸} {Q₀ : Set (X × Part 𝔸 W Fml)} {S₀ : Set (Part 𝔸 W Fml)}
    (hc : Supports (↑D : Set 𝔸) c) (hQ : Supports (↑D : Set 𝔸) Q₀)
    (hS : Supports (↑D : Set 𝔸) S₀)
    (hv : ValidRuns M sem (fun _ => Q₀) (fun _ => S₀) (D ∪ s) c p) :
    ValidRuns M sem (fun _ => Q₀) (fun _ => S₀) D c p :=
  ValidRuns.proof_forget_const hW hE hsem hc hQ hS hv

end Pool

end SSA
