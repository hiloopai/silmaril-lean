module

public import Silmaril.SSA.FairPools.CSL.Defs

/-! Soundness of waiting obligations beside an arbitrary compatible frame. -/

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

theorem good (e : Execution M sem g X) (k : ℕ) : Good M sem (e.known k) (e.pool k) g := by
  induction k with
  | zero => exact e.start
  | succ k ih =>
    obtain ⟨_,_,h,hd,eq⟩ := e.turn k
    rw [eq]
    exact Good.step ih h hd

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
theorem keep (h : Step M sem σ g s B N τ) (ht : σ.pool.val t = some (c,p)) (hne : t ≠ s) :
    τ.pool.val t = some (c,p) := by
  by_cases hn : t ∉ B
  · rwa [h.pool_val_other hne hn]
  cases h with
  | base | newlock => exact (FMap.val_insert_of_ne σ.pool hne _).trans ht
  | fork _ _ _ _ ha _ _ _ _ =>
    have eq := Finset.mem_singleton.mp (not_not.mp hn)
    exact (ha (eq ▸ FMap.mem_dom_of_eq_some ht)).elim
  | _ => simp at hn

theorem live (h : Duty M sem G n t c p) : ∃ a κ, c = Tree.node a κ ∧ a.kind ≠ .inr .stop := by
  cases n with
  | zero => exact h.elim
  | succ n => exact h.1

theorem owed_ready (hg : Good M sem D σ g) (h : Owed M sem G σ) (hn : ¬ G σ) :
    ∃ t, Ready M sem g D σ t := by
  obtain ⟨_ | n,t,c,p,ht,hd⟩ := h
  · exact hd.elim
  · exact ⟨t,(hd.2 _ _ _ hg ht hn).1⟩

theorem owed_step (hg : Good M sem D σ g) (h : Owed M sem G σ) (hn : ¬ G σ)
    (hs : Step M sem σ g s B N τ) (hf : Disjoint B D) : G τ ∨ Owed M sem G τ := by
  obtain ⟨_ | n,t,c,p,ht,hd⟩ := h
  · exact hd.elim
  by_cases he : t = s
  · subst s
    rcases (hd.2 _ _ _ hg ht hn).2 B N τ hs hf with h | h
    · exact .inl h
    · exact .inr ⟨n,h⟩
  exact .inr ⟨n+1,t,c,p,keep hs ht he,hd⟩

theorem eventual (hf : e.fair .weak) (h : Owed M sem G (e.pool k)) :
    ∃ j, k ≤ j ∧ G (e.pool j) := by
  by_contra hn
  obtain ⟨n,t,c,p,ht,hd⟩ := h
  induction n generalizing k t c p with
  | zero => exact hd.elim
  | succ n ih =>
    have never (j : ℕ) (hj : k ≤ j) : ¬ G (e.pool j) := fun h => hn ⟨j,hj,h⟩
    have keep_owner (j : ℕ) (hj : k ≤ j) (ho : (e.pool j).pool.val t = some (c,p)) :
        e.pick j ≠ t := by
      intro eq
      obtain ⟨B,N,hs,hB,_⟩ := e.turn j
      rw [eq] at hs
      have h := (hd.2 _ _ _ (good e j) ho (never j hj)).2 B N _ hs hB
      obtain ⟨_,_,_,ht',hd'⟩ := h.resolve_left (never _ (by omega))
      exact ih (k := j+1) (fun ⟨i,hi,hg⟩ => never i (by omega) hg) _ _ _ ht' hd'
    have still (j : ℕ) (hj : k ≤ j) : (e.pool j).pool.val t = some (c,p) := by
      induction j, hj using Nat.le_induction with
      | base => exact ht
      | succ j hj h =>
        obtain ⟨_,_,hs,_⟩ := e.turn j
        exact keep hs h (keep_owner j hj h).symm
    obtain ⟨j,hj,he⟩ := hf t k (fun i hi => (hd.2 _ _ _ (good e i) (still i hi) (never i hi)).1)
    exact keep_owner j hj (still j hj) he

end SSA.FairPools.CSL.Proofs
