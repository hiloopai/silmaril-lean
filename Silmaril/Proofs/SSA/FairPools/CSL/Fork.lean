module

public import Silmaril.SSA.FairPools.CSL.Defs
import Silmaril.Proofs.SSA.FairPools.CSL.Soundness
import Silmaril.Proofs.SSA.FairPools.CSL.Rules
import Silmaril.SSA.Krishnaswami.Thread.PoolFork.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolClosed.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolLaw.Thms

/-! A fork transfers a concrete publication obligation. -/

public section
universe u
namespace SSA.FairPools.CSL.Proofs
open Nom Pool SepAlg
open scoped Pointwise ProdAlg
variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F X : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)]
  [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {G : Cfg A S W F X → Prop}
  {g p : Part A W F} {σ τ : Cfg A S W F X} {D B N : Finset A}
  {t s ℓ : A} {c : Tree (thrSigF A F S).R X} {n k : ℕ}
  {e : Execution M sem g X}

private theorem served (hf : e.fair .weak) (ht : (e.pool k).pool.val t = some (c,p))
    (can : ∀ j, (e.pool j).pool.val t = some (c,p) → Ready M sem g (e.known j) (e.pool j) t) :
    ∃ j, k ≤ j ∧ (e.pool j).pool.val t = some (c,p) ∧ e.pick j = t := by
  by_contra hn
  have still (j : ℕ) (hj : k ≤ j) : (e.pool j).pool.val t = some (c,p) := by
    induction j, hj using Nat.le_induction with
    | base => exact ht
    | succ j hj hi =>
      obtain ⟨_,_,hs,_⟩ := e.turn j
      exact keep hs hi (fun h => hn ⟨j,hj,hi,h.symm⟩)
  obtain ⟨j,hj,he⟩ := hf t k (fun j hj => can j (still j hj))
  exact hn ⟨j,hj,still j hj,he⟩

theorem fork_release {P Q : F}
    {f : (thrSigF A F S).R ⟨.inr .fork, (P,Q)⟩ → Tree (thrSigF A F S).R X}
    {r : (thrSigF A F S).R ⟨.inr .release, ℓ⟩ → Tree (thrSigF A F S).R X}
    (hf : e.fair .weak) (ht : (e.pool k).pool.val t = some (Tree.node ⟨.inr .fork, (P,Q)⟩ f,p))
    (child : f (.inr PUnit.unit) = Tree.node ⟨.inr .release, ℓ⟩ r) :
    ∃ i j a pc pp, k ≤ i ∧ i < j ∧ a ≠ t ∧ a ∉ e.known i ∧ Precise sem P ∧ pc ∈ sem P ∧
      Join pc pp p ∧ e.pick i = t ∧ (e.pool (i+1)).pool.val a = some (f (.inr PUnit.unit),pc) ∧
      e.pick j = a ∧ (e.pool j).pool.val a = some (f (.inr PUnit.unit),pc) ∧
      Published sem ℓ (e.pool (j+1)) := by
  obtain ⟨i,hi,hv,he⟩ := served hf ht (fun j h => ready_fork (good e j) h)
  obtain ⟨B,_,hs,hB,_⟩ := e.turn i
  rw [he] at hs
  obtain ⟨pc,pp,_,_,a,_,rfl,_,prec,mem,hj,ha,_,_,_,_,eq⟩ := hs.fork_inv hv
  have ne : a ≠ t := fun h => ha (h.symm ▸ FMap.mem_dom_of_eq_some hv)
  have owner : (e.pool (i+1)).pool.val a = some (f (.inr PUnit.unit),pc) := by
    rw [eq]
    exact (FMap.val_insert_of_ne _ ne _).trans (FMap.val_insert_self _ _ _)
  have duty : Duty M sem (Published sem ℓ) 1 a (f (.inr PUnit.unit)) pc := child.symm ▸ release
  have pending (j) (h : (e.pool j).pool.val a = some (f (.inr PUnit.unit),pc)) :
      ¬ Published sem ℓ (e.pool j) := by
    rw [child] at h
    obtain ⟨_,held⟩ := held (good e j) h
    rintro ⟨_,_,openLock,_⟩
    rw [held] at openLock
    cases openLock
  obtain ⟨j,hij,hc,hp⟩ := served hf owner (fun j h => (duty.2 _ _ _ (good e j) h (pending j h)).1)
  obtain ⟨_,_,hr,hd,_⟩ := e.turn j
  rw [hp] at hr
  refine ⟨i,j,a,pc,pp,hi,hij,ne,Finset.disjoint_singleton_left.mp hB,prec,mem,hj,he,owner,hp,hc,?_⟩
  rcases (duty.2 _ _ _ (good e j) hc (pending j hc)).2 _ _ _ hr hd with h | ⟨_,_,_,_,h⟩
  · exact h
  · exact h.elim

end SSA.FairPools.CSL.Proofs
