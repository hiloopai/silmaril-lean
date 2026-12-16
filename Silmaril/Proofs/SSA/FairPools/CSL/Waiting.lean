module

public import Silmaril.SSA.FairPools.CSL.Defs
import Silmaril.Proofs.SSA.FairPools.CSL.Soundness
import Silmaril.SSA.Krishnaswami.Thread.PoolClosed.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolLaw.Thms

/-! Acquisition of an invariant resource under contention. -/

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
  {κ : (thrSigF A F S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSigF A F S).R X}

private theorem available (ht : (e.pool k).pool.val t = some (Tree.node ⟨.inr .acquire, ℓ⟩ κ,p))
    (hp : Published sem ℓ (e.pool k)) : Ready M sem g (e.known k) (e.pool k) t := by
  obtain ⟨_,_,hl,_⟩ := hp
  obtain ⟨_,h⟩ := (good e k).fits
  obtain ⟨_,hs⟩ := can_acquire h ht ((good e k).safe _ _ _ ht) hl
  exact ⟨_,_,_,hs,Finset.disjoint_empty_left _⟩

private theorem acquires (ht : (e.pool k).pool.val t = some (Tree.node ⟨.inr .acquire, ℓ⟩ κ,p))
    (he : e.pick k = t) : e.acquired t ℓ κ p k := by
  obtain ⟨_,_,hs,_⟩ := e.turn k
  rw [he] at hs
  obtain ⟨r,p',T,_,_,ha,hu⟩ := hs.acquire_inv ht
  obtain ⟨cl,q,q',hh,hq,hr,hq',hp',rfl⟩ := ha.acquire_inv
  obtain ⟨_,hz⟩ := (good e k).fits
  refine ⟨he,ht,cl,q,r,q',p',hh,hq,hz.good.precise _ _ hr,
    hz.good.free _ _ _ hr,hr,hq',hp',?_⟩
  rw [hu]
  exact ⟨FMap.val_insert_self _ _ _,FMap.val_insert_self _ _ _⟩

private theorem persists (ht : (e.pool k).pool.val t = some (Tree.node ⟨.inr .acquire, ℓ⟩ κ,p))
    (hn : ¬ ∃ j, k ≤ j ∧ e.acquired t ℓ κ p j) (j : ℕ) (hj : k ≤ j) :
    (e.pool j).pool.val t = some (Tree.node ⟨.inr .acquire, ℓ⟩ κ,p) ∧ e.pick j ≠ t := by
  have hx : (e.pool j).pool.val t = some (Tree.node ⟨.inr .acquire, ℓ⟩ κ,p) := by
    induction j, hj using Nat.le_induction with
    | base => exact ht
    | succ j hj ih =>
      obtain ⟨_,_,hs,_⟩ := e.turn j
      exact keep hs ih (fun h => hn ⟨j,hj,acquires ih h.symm⟩)
  exact ⟨hx,fun h => hn ⟨j,hj,acquires hx h⟩⟩

theorem acquire_strong (hf : e.fair .strong)
    (ht : (e.pool k).pool.val t = some (Tree.node ⟨.inr .acquire, ℓ⟩ κ,p))
    (backed : ∀ j, k ≤ j → (e.pool j).pool.val t = some (Tree.node ⟨.inr .acquire, ℓ⟩ κ,p) →
      Published sem ℓ (e.pool j) ∨ Owed M sem (Published sem ℓ) (e.pool j)) :
    ∃ j, k ≤ j ∧ e.acquired t ℓ κ p j := by
  by_contra hn
  have path := persists ht hn
  have weak : e.fair .weak := Strong.weak hf
  have often : Often (fun j => Ready M sem g (e.known j) (e.pool j) t) := by
    intro i
    let l := max i k
    have hk : k ≤ l := le_max_right _ _
    rcases backed l hk (path l hk).1 with hp | hd
    · exact ⟨l,le_max_left _ _,available (path l hk).1 hp⟩
    obtain ⟨j,hj,hp⟩ := eventual weak hd
    exact ⟨j,(le_max_left _ _).trans hj,available (path j (hk.trans hj)).1 hp⟩
  obtain ⟨j,hj,he⟩ := hf t often k
  exact (path j hj).2 he

theorem acquire_weak (hf : e.fair .weak)
    (ht : (e.pool k).pool.val t = some (Tree.node ⟨.inr .acquire, ℓ⟩ κ,p))
    (backed : Published sem ℓ (e.pool k) ∨ Owed M sem (Published sem ℓ) (e.pool k))
    (reserved : ∀ j, k ≤ j → (e.pool j).pool.val t = some (Tree.node ⟨.inr .acquire, ℓ⟩ κ,p) →
      Published sem ℓ (e.pool j) → e.pick j ≠ t → Published sem ℓ (e.pool (j+1))) :
    ∃ j, k ≤ j ∧ e.acquired t ℓ κ p j := by
  by_contra hn
  have path := persists ht hn
  obtain ⟨l,hl,hp⟩ : ∃ l, k ≤ l ∧ Published sem ℓ (e.pool l) :=
    backed.elim (fun h => ⟨k,le_rfl,h⟩) (eventual hf)
  have openLock (j : ℕ) (hj : l ≤ j) : Published sem ℓ (e.pool j) := by
    induction j, hj using Nat.le_induction with
    | base => exact hp
    | succ j hj ih =>
      obtain ⟨hq,he⟩ := path j (hl.trans hj)
      exact reserved j (hl.trans hj) hq ih he
  obtain ⟨j,hj,he⟩ := hf t l fun j hj => available (path j (hl.trans hj)).1 (openLock j hj)
  exact (path j (hl.trans hj)).2 he

end SSA.FairPools.CSL.Proofs
