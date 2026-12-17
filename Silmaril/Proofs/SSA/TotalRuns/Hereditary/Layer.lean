module

public import Silmaril.SSA.KrishnaswamiTotalClosures.Thread.PoolTotBelow.Thms
public import Silmaril.SSA.KrishnaswamiPoolRunsTot.Thread.PoolTotDiv.Thms

/-! Per-thread contracts and the table invariant for hereditary total safety.
For **Neel Krishnaswami**’s SC semantics, *ssa-v2*, concurrent total runs §10.4. -/

@[expose] public section
universe u
namespace SSA.TotalRuns.Hereditary.Proofs

open Pool SC.Pool Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {lvl : F → ℕ}

variable {cl : Prop} {D U : Finset A} {σ τ : Cfg A S W F X} {i : A}
  {p g : Part A W F} {o : Option F} {c : Tree (thrSigF A F S).R X} {rk : A → Ordinal.{u}}

/-- Open pools need only the stop guarantee. The other fields are
used for progress with a still, lock-free frame. -/
structure Contract (sem : F → Set (Part A W F)) (lvl : F → ℕ) (cl : Prop) (o : Option F)
    (Q : PostT A W F X) (Sp : PostP A W F) (m : WithTop ℕ) : Prop where
  stop : StopOk sem (fun D => {p | ∃ O, p ∈ Sp O D}) o
  ending : cl → ∀ O D x, x ∈ Q O D → O = ∅ ∧ o = none
  stopping : cl → ∀ O D p, p ∈ Sp O D → O = ∅
  level : cl → ∀ f, o = some f → m = lvl f

def At (M : Machine A S W) (sem : F → Set (Part A W F)) (lvl : F → ℕ) (cl : Prop)
    (D : Finset A) (o : Option F) (α : Ordinal.{u}) (c : Tree (thrSigF A F S).R X) (p : Part A W F) :=
  ∃ Q Sp m O V, V ⊆ D ∧ Contract sem lvl cl o Q Sp m ∧ (cl → HeldInv lvl p O) ∧
    TotClO M sem lvl α Q Sp V c p m O

def Ready (M : Machine A S W) (sem : F → Set (Part A W F)) (lvl : F → ℕ) (cl : Prop)
    (D : Finset A) (o : Option F) (α : Ordinal.{u}) (c : Tree (thrSigF A F S).R X) (p : Part A W F) :=
  ∃ Q Sp m O V β, V ⊆ D ∧ β < α ∧ Contract sem lvl cl o Q Sp m ∧ (cl → HeldInv lvl p O) ∧
    M.SafeDTFRev True sem lvl (TotClO M sem lvl β) Q Sp V c p m O

def Ranked (M : Machine A S W) (sem : F → Set (Part A W F)) (lvl : F → ℕ) (cl : Prop)
    (D : Finset A) (σ : Cfg A S W F X) (rk : A → Ordinal.{u}) :=
  ∀ i c p, σ.pool.val i = some (c, p) → At M sem lvl cl D (σ.tok.val i) (rk i) c p

/-- All owners that can unblock a wait are live. No held cell
has been deposited in the table, outbox or residual part. -/
structure Stored (T : Tbl A W F) (live : Finset A) (tok : FMap A F) : Prop where
  running : ∀ i f, T.th.val i = some (f, .running) → i ∈ live ∧ tok.val i = some f
  stopped : ∀ i f p, T.th.val i = some (f, .stopped p) → NoHeld p
  free : ∀ i f p, T.lk.val i = some (f, .free p) → NoHeld p

structure Owners (σ : Cfg A S W F X) : Prop where
  table : Stored σ.toTbl σ.pool.dom σ.tok
  sent : ∀ i x p, σ.out.val i = some (x, p) → NoHeld p
  rest : NoHeld σ.rest

theorem At.mono {α : Ordinal.{u}} (h : At M sem lvl cl D o α c p) (sub : D ⊆ U) :
    At M sem lvl cl U o α c p := by
  obtain ⟨Q, Sp, m, O, V, names, rest⟩ := h
  exact ⟨Q, Sp, m, O, V, names.trans sub, rest⟩

theorem Ranked.mono (h : Ranked M sem lvl cl D σ rk) (sub : D ⊆ U) : Ranked M sem lvl cl U σ rk :=
  fun i c p ht => (h i c p ht).mono sub

def Smaller (M : Machine A S W) (sem : F → Set (Part A W F)) (lvl : F → ℕ) (cl : Prop)
    (D : Finset A) (σ τ : Cfg A S W F X) (rk : A → Ordinal.{u}) :=
  ∃ rk', Ranked M sem lvl cl D τ rk' ∧ Relation.CutExpand (· < ·) (τ.pool.dom.val.map rk') (σ.pool.dom.val.map rk)

namespace Ranked
variable (h : Ranked M sem lvl cl D σ rk) (has : i ∈ σ.pool.dom)
include h has

theorem change {β : Ordinal.{u}} (lt : β < rk i) (put : τ.pool = σ.pool.insert i (c, p))
    (tok : τ.tok = σ.tok) (next : At M sem lvl cl D (σ.tok.val i) β c p) : Smaller M sem lvl cl D σ τ rk := by
  refine ⟨Function.update rk i β, ?_, ?_⟩
  · intro a b r hit
    rw [put] at hit
    rw [tok]
    by_cases eq : a = i
    · subst a
      rw [FMap.val_insert_self] at hit
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hit)
      rw [Function.update_self]
      exact next
    rw [FMap.val_insert_of_ne _ eq] at hit
    rw [Function.update_of_ne eq]
    exact h _ _ _ hit
  rw [put, FMap.dom_insert, Finset.insert_eq_of_mem has]
  exact cutExpand_update _ rk _ has lt

theorem finish (endPool : τ.pool = σ.pool.erase i) (tok : ∀ j, j ≠ i → τ.tok.val j = σ.tok.val j) :
    Smaller M sem lvl cl D σ τ rk := by
  refine ⟨rk, ?_, ?_⟩
  · intro j b r hit
    rw [endPool] at hit
    have ne := Finset.ne_of_mem_erase (FMap.mem_dom_of_eq_some hit)
    rw [FMap.val_erase_of_ne _ ne] at hit
    rw [tok _ ne]
    exact h _ _ _ hit
  exact endPool ▸ cutExpand_erase _ rk _ has

theorem spawn {a : A} {β : Ordinal.{u}} {f : F} {b : Tree (thrSigF A F S).R X} {r : Part A W F}
    (lt : β < rk i) (fresh : a ∉ σ.pool.dom) (put : τ.pool = (σ.pool.insert a (b, r)).insert i (c, p))
    (tok : τ.tok = σ.tok.insert a f) (next : At M sem lvl cl D (σ.tok.val i) β c p)
    (child : At M sem lvl cl D (some f) β b r) : Smaller M sem lvl cl D σ τ rk := by
  have ne : i ≠ a := fun e => fresh (e ▸ has)
  refine ⟨Function.update (Function.update rk a β) i β, ?_, ?_⟩
  · intro j d v hit
    rw [put] at hit
    rw [tok]
    by_cases eq : j = i
    · subst j
      rw [FMap.val_insert_self] at hit
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hit)
      rw [Function.update_self, FMap.val_insert_of_ne _ ne]
      exact next
    rw [FMap.val_insert_of_ne _ eq] at hit
    rw [Function.update_of_ne eq]
    by_cases e : j = a
    · subst j
      rw [FMap.val_insert_self] at hit
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hit)
      rw [Function.update_self, FMap.val_insert_self]
      exact child
    rw [FMap.val_insert_of_ne _ e] at hit
    rw [Function.update_of_ne e, FMap.val_insert_of_ne _ e]
    exact h _ _ _ hit
  rw [put, FMap.dom_insert, FMap.dom_insert, Finset.insert_eq_of_mem (Finset.mem_insert_of_mem has)]
  exact cutExpand_fork _ rk _ has fresh lt

end Ranked

end SSA.TotalRuns.Hereditary.Proofs
