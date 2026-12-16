module

public import Silmaril.SSA.Refinement.NoFault.Bridge.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolSync.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolCong.Thms
import Silmaril.Proofs.SSA.Refinement.Context.SyncRoot
import Silmaril.Proofs.SSA.Refinement.Context.Until
import Silmaril.Proofs.SSA.Refinement.Context.Sync

/-!
# Synchronization and sequencing on the right

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §§4.2, 4.11–12,
revision `865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`. Uses his `SyncM` from
`0073283811a26494f0d9949b79fb87b73d97a6fe`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Refinement.Context

universe u

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {Y : Type u} [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}
  {E : Pool.Env 𝔸 W Fml Y}

variable {Z : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [MulAction (FinPerm 𝔸) E.Q] {d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y} {D : Finset 𝔸}
  {σ τ : Cfg 𝔸 S W Fml Y} {ρ : Cfg 𝔸 S W Fml (Y ⊕ Z)} {q : E.Q} {t : 𝔸}
  {Q : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

omit [MulAction (FinPerm 𝔸) E.Q] in
/-- Before a right return, the two pools in the original SyncM have the
same resources and outbox and matching live roots if the lower has no bottom. -/
theorem sync_heads (r : SyncM M sem d d' t Q D ρ σ τ (E.part q))
    (nr : ∀ z p, ρ.pool.val t ≠ some (Tree.ret (Sum.inr z), p)) (nb : ¬ σ.AtBot) :
    PRel (Head (fun _ _ => True) Eq) Eq τ σ :=
  Proofs.sync_heads r nr nb

/-- If the shadow never returns on the right, no continuation comparison is needed. -/
theorem sync_none (hw : NomSepAlg.W1 𝔸 W)
    (r : SyncM M sem d d' t (fun _ => ∅) D ρ σ τ (E.part q)) (kn : Known E D σ q) (id : t ∈ D) :
    Observations.PoolOrder M sem {Observations.dead} E D σ τ q :=
  Proofs.sync_none hw r kn id

/-- Transfer all five observations. Require fault freedom only of the upper
whole pool, and only beside the current observer. -/
theorem sync (hw : NomSepAlg.W1 𝔸 W) (hm : ∀ a, M.PersAct a) (he : M.Equivariant)
    (hi : M.NoInvent) (hs : ∀ (π : FinPerm 𝔸) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
    (mono : Monotone Q) (le : ∀ B z p, (z, p) ∈ Q B → NoFault.LeS M sem Sp B (d z) (d' z) p)
    (h : SyncM M sem d d' t Q D ρ σ τ (E.part q))
    (kl : Known E D σ q) (kr : Known E D τ q) (nf : NoFault.Free M sem E (D, τ, q))
    (id : t ∈ D) (token : StopOk sem Sp (σ.tok.val t)) :
    Observations.PoolOrder M sem {Observations.dead} E D σ τ q :=
  Proofs.sync hw hm he hi hs mono le h kl kr nf id token

/-- Change the continuation of right results, leaving left results untouched. -/
theorem bind_elim (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z)} {d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {p : Part 𝔸 W Fml} {Q : Finset 𝔸 → Set ((Y ⊕ Z) × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂) (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    (hc : M.SafeDRev sem Q Sp D c p)
    (hs : NoFault.Domain M sem Sp D (Tree.bind c (Sum.elim Tree.ret d)) p)
    (hs' : NoFault.Domain M sem Sp D (Tree.bind c (Sum.elim Tree.ret d')) p)
    (hle : ∀ D' z p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R Z) →
      (Sum.inr z, p') ∈ Q D' → NoFault.LeS M sem Sp D' (d z) (d' z) p') :
    NoFault.LeS M sem Sp D (Tree.bind c (Sum.elim Tree.ret d)) (Tree.bind c (Sum.elim Tree.ret d')) p :=
  Proofs.bind_elim hW hM hE hI hsem hQ hSpm hc hs hs' hle

/-- Change the continuation of a typed prefix. The two whole programs and
continuations are compared on the no-fault domain. -/
theorem bind_right (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R Z} {d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {p : Part 𝔸 W Fml} {Q : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂) (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    (hc : M.SafeDRev sem Q Sp D c p)
    (hs : NoFault.Domain M sem Sp D (Tree.bind c d) p)
    (hs' : NoFault.Domain M sem Sp D (Tree.bind c d') p)
    (hle : ∀ D' z p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R Z) →
      (z, p') ∈ Q D' → NoFault.LeS M sem Sp D' (d z) (d' z) p') :
    NoFault.LeS M sem Sp D (Tree.bind c d) (Tree.bind c d') p :=
  Proofs.bind_right hW hM hE hI hsem hQ hSpm hc hs hs' hle

end SSA.Refinement.Context
