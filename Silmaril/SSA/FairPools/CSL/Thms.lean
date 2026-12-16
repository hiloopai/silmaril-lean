module

public import Silmaril.SSA.FairPools.CSL.Defs
import Silmaril.Proofs.SSA.FairPools.CSL.Soundness
import Silmaril.Proofs.SSA.FairPools.CSL.Fork
import Silmaril.Proofs.SSA.FairPools.CSL.Waiting
import Silmaril.Proofs.SSA.FairPools.CSL.Rules

/-!
# Wait rules for Neel Krishnaswami's resource-annotated pools

New results for *ssa-v2*, fork plan §§4.2, 7 (stage 9).
See `docs/ssa/guides/ssa-fair-pools.md` for the extent of the rules.
-/

public section
universe u
namespace SSA.FairPools.CSL
open Nom Pool SepAlg
open scoped Pointwise ProdAlg
variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F X : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)]
  [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {G : Cfg A S W F X → Prop}
  {g p : Part A W F} {σ τ : Cfg A S W F X} {D B N : Finset A}
  {t s ℓ : A} {c : Tree (thrSigF A F S).R X} {n k : ℕ}
  {e : Execution M sem g X}

theorem Execution.good (e : Execution M sem g X) (k : ℕ) : Good M sem (e.known k) (e.pool k) g :=
  Proofs.good e k

/-- An obligation cannot be left with a returned, stopped or bottom thread. -/
theorem Duty.live (h : Duty M sem G n t c p) : ∃ a κ, c = Tree.node a κ ∧ a.kind ≠ .inr .stop :=
  Proofs.live h

/-- A good finite execution cannot be maximal with an undischarged obligation. -/
theorem Owed.ready (hg : Good M sem D σ g) (h : Owed M sem G σ) (hn : ¬ G σ) :
    ∃ t, Ready M sem g D σ t :=
  Proofs.owed_ready hg h hn

theorem Owed.step (hg : Good M sem D σ g) (h : Owed M sem G σ) (hn : ¬ G σ)
    (hs : Step M sem σ g s B N τ) (hf : Disjoint B D) : G τ ∨ Owed M sem G τ :=
  Proofs.owed_step hg h hn hs hf

/-- Interference from other threads preserves the owner's tree and part.
A weakly fair execution must observe the goal. -/
theorem Owed.eventual (hf : e.fair .weak) (h : Owed M sem G (e.pool k)) :
    ∃ j, k ≤ j ∧ G (e.pool j) :=
  Proofs.eventual hf h

/-- In a good pool safety supplies the held cell and the resource to publish. -/
theorem Duty.release {κ : (thrSigF A F S).R ⟨.inr .release, ℓ⟩ → Tree (thrSigF A F S).R X} :
    Duty M sem (Published sem ℓ) 1 t (Tree.node ⟨.inr .release, ℓ⟩ κ) p :=
  Proofs.release

/-- Hand the duty to the fresh child on its precise share of the parent part. -/
theorem Duty.fork {P Q : F} {κ : (thrSigF A F S).R ⟨.inr .fork, (P,Q)⟩ → Tree (thrSigF A F S).R X}
    (child : ∀ a pc pp, a ≠ t → pc ∈ sem P → Join pc pp p →
      Duty M sem G n a (κ (.inr PUnit.unit)) pc) :
    Duty M sem G (n+1) t (Tree.node ⟨.inr .fork, (P,Q)⟩ κ) p :=
  Proofs.fork child

/-- A framed machine action can discharge a duty or pass it to its continuation. -/
theorem Duty.base {b : S.Kind} {v : S.Arg b}
    {κ : (thrSigF A F S).R ⟨.inl b, v⟩ → Tree (thrSigF A F S).R X}
    (can : ∀ E z D, Join p E z → ∃ B r w, M.ActStep ⟨b,v⟩ z.1 B r w ∧ Disjoint B D)
    (after : ∀ E z B r w h, Join p E z → M.ActStep ⟨b,v⟩ z.1 B r w → Join h E.1 w →
      (∀ σ, σ.pool.val t = some (κ r,(h,p.2)) → G σ) ∨ Duty M sem G n t (κ r) (h,p.2)) :
    Duty M sem G (n+1) t (Tree.node ⟨.inl b, v⟩ κ) p :=
  Proofs.base can after

variable {κ : (thrSigF A F S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSigF A F S).R X}

/-- Under contention, provide a live publication duty whenever the lock is unavailable. -/
theorem Execution.acquire_strong (hf : e.fair .strong)
    (ht : (e.pool k).pool.val t = some (Tree.node ⟨.inr .acquire, ℓ⟩ κ,p))
    (backed : ∀ j, k ≤ j → (e.pool j).pool.val t = some (Tree.node ⟨.inr .acquire, ℓ⟩ κ,p) →
      Published sem ℓ (e.pool j) ∨ Owed M sem (Published sem ℓ) (e.pool j)) :
    ∃ j, k ≤ j ∧ e.acquired t ℓ κ p j :=
  Proofs.acquire_strong hf ht backed

/-- A single duty suffices if competitors respect the first free interval. -/
theorem Execution.acquire_weak (hf : e.fair .weak)
    (ht : (e.pool k).pool.val t = some (Tree.node ⟨.inr .acquire, ℓ⟩ κ,p))
    (backed : Published sem ℓ (e.pool k) ∨ Owed M sem (Published sem ℓ) (e.pool k))
    (reserved : ∀ j, k ≤ j → (e.pool j).pool.val t = some (Tree.node ⟨.inr .acquire, ℓ⟩ κ,p) →
      Published sem ℓ (e.pool j) → e.pick j ≠ t → Published sem ℓ (e.pool (j+1))) :
    ∃ j, k ≤ j ∧ e.acquired t ℓ κ p j :=
  Proofs.acquire_weak hf ht backed reserved

/-- The child of a fork releases the lock. Track the name chosen at fork,
the precise part it receives and both scheduling decisions. -/
theorem Execution.fork_release {P Q : F}
    {f : (thrSigF A F S).R ⟨.inr .fork, (P,Q)⟩ → Tree (thrSigF A F S).R X}
    {r : (thrSigF A F S).R ⟨.inr .release, ℓ⟩ → Tree (thrSigF A F S).R X}
    (hf : e.fair .weak) (ht : (e.pool k).pool.val t = some (Tree.node ⟨.inr .fork, (P,Q)⟩ f,p))
    (child : f (.inr PUnit.unit) = Tree.node ⟨.inr .release, ℓ⟩ r) :
    ∃ i j a pc pp, k ≤ i ∧ i < j ∧ a ≠ t ∧ a ∉ e.known i ∧ Precise sem P ∧ pc ∈ sem P ∧
      Join pc pp p ∧ e.pick i = t ∧ (e.pool (i+1)).pool.val a = some (f (.inr PUnit.unit),pc) ∧
      e.pick j = a ∧ (e.pool j).pool.val a = some (f (.inr PUnit.unit),pc) ∧
      Published sem ℓ (e.pool (j+1)) :=
  Proofs.fork_release hf ht child

end SSA.FairPools.CSL
