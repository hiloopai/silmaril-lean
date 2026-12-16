module

public import Silmaril.SSA.ExecGhost.Trees.Thms

/-! # S12 on Neel Krishnaswami's scheduler states and pool steps -/

@[expose] public section

namespace SSA.ExecGhost

open Nom

variable {𝔸 W X : Type} {S : ActSig} [DecidableEq 𝔸]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

/-- The entire lock table, thread ids and join modes survive erasure. -/
structure Link (R : Thread 𝔸 S X → Thread 𝔸 S X → Prop) (σ τ : St 𝔸 S X) : Prop where
  locks : σ.lk = τ.lk
  modes : ∀ a, σ.mode a = τ.mode a
  ids : σ.threads = τ.threads
  atId : ∀ {i t u}, σ.tree i = some t → τ.tree i = some u → R t u

/-- Sum over the current pool, including the main thread. -/
noncomputable def weight (p : S.Kind → Kind) (σ τ : St 𝔸 S X) : ℕ :=
  ∑ i ∈ σ.threads, depth p ((σ.tree i).getD ⊥) ((τ.tree i).getD ⊥)

variable [Infinite 𝔸] [NomSepAlg 𝔸 W]

/-- Only actual observation heads on reachable states need the rule's
existence and uniqueness premise. Other actions may fault or block. -/
def Valid (p : S.Kind → Kind) (M : Machine 𝔸 S W) (σ : St 𝔸 S X) (w : W) : Prop :=
  ∀ τ v, M.PoolReaches σ w τ v →
    ∀ (i : Thr 𝔸) (k : S.Kind) (a : S.Arg k) (f : (thrSig 𝔸 S).R ⟨.inl k, a⟩ → Thread 𝔸 S X),
      τ.tree i = some (Tree.node ⟨.inl k, a⟩ f) → p k = .observe →
      ∃ b, M.step ⟨k, a⟩ v = some {Res.mk ∅ (b, v)}

/-- A single observation. Only the observing thread changes. -/
inductive Silent (p : S.Kind → Kind) (M : Machine 𝔸 S W) (w : W) :
    St 𝔸 S X → St 𝔸 S X → Prop
  | mk {σ i k a f b} :
      σ.tree i = some (Tree.node ⟨.inl k, a⟩ f) → p k = .observe →
      M.ActStep ⟨k, a⟩ w ∅ b w → Silent p M w σ (σ.setTree i (f b))

end SSA.ExecGhost
