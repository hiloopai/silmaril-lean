module

public import Silmaril.SSA.Refinement.NaturalOrder.CounterDefs
public import Silmaril.Proofs.SSA.Refinement.NaturalOrder.ParentStep
public import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Progress

/-! Standard-model calculations for Neel Krishnaswami's *ssa-v2* §§N6–N8.
The singleton and handle arguments adapt Silmaril's `Refinement.Outbox.N5`. -/

@[expose] public section
noncomputable section

namespace SSA.Refinement.NaturalOrder.N8.Proofs

open Nom SepAlg Pool
open Outbox.N5 (part occupied Resources)
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {D : Finset A} {l : A} {P : Finset A → Set (Val A × Resources A)}
  {Sp : Finset A → Set (Resources A)}

local notation "M" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "sem" => Std.Fml.sem
local notation "Tsig" => thrSigF A (Std.Fml A) (Ref.ModelD16.sig (Std.modelD16 A))

variable {σ τ : Config A} {a i j t : A} {k k' : Count A} {u v : ℕ}
  {g z : Resources A} {B N : Finset A}

variable {n : ℕ} {T : Table A} {o : Option (Std.Fml A)}
  {E : Pool.Env A (Heap A) (Std.Fml A) (Val A)} {q : E.Q}

private theorem only_thread {c : Code A} {p : Resources A}
    (hs : Step M sem (Cfg.one T t c p o) g i B N τ) : i = t := by
  have h := hs.mem_pool
  change i ∈ (FMap.single t _).dom at h
  simpa using h

theorem Stage.live (h : Stage T l t o σ n) : t ∈ σ.pool.dom := by
  cases h with
  | active _ ph _ _ => exact ph.live
  | start | read | write | done => exact FMap.mem_dom_of_eq_some (FMap.val_single_self ..)

theorem Stage.zero (h : Stage T l t o σ 0) : σ = readyPool T l t o := by
  cases h with
  | done => rfl
  | active _ ph _ _ =>
    generalize hn : 0 = n at ph
    cases ph <;> omega

theorem Stage.step (h : Stage T l t o σ n) (hn : n ≠ 0) (hs : Step M sem σ g i B N τ) :
    ∃ m, n = m+1 ∧ Stage T l t o τ m := by
  cases h with
  | done => exact (hn rfl).elim
  | start =>
    have eq := only_thread hs
    subst i
    exact ⟨16, rfl, start_step hs⟩
  | active hl ph hc sh =>
    by_cases eq : i = t
    · subst i; exact ph.parent hl hc sh hs
    · exact ph.child hl hc sh (by
        by_contra e
        exact FMap.not_mem_dom_iff.mpr (hc i eq e) hs.mem_pool) hs
  | read =>
    have eq := only_thread hs
    subst i
    rw [read_step hs (FMap.val_single_self ..), Cfg.one_setThr']
    exact ⟨0, rfl, .done⟩
  | write =>
    have eq := only_thread hs
    subst i
    rw [write_step hs (FMap.val_single_self ..), Cfg.one_setThr']
    exact ⟨0, rfl, .done⟩

theorem Stage.can (h : Stage T l t o σ n) (hn : n ≠ 0) (hf : FitsAt sem σ g z) : Can D σ g z := by
  cases h with
  | done => exact (hn rfl).elim
  | active hl ph _ _ => exact ph.can hf hl
  | start => exact can_start (FMap.val_single_self ..) hf
  | read => exact can_read (FMap.val_single_self ..) hf
  | write => exact can_write (FMap.val_single_self ..) hf

/-- Finish without any moves by the environment. The projected pool
fits, and its framed heap has exactly the same nominal support. -/
theorem Stage.schedule (h : Stage T l t o σ n) (hf : FitsAt sem σ (E.part q) z) (D : Finset A) :
    ∃ K z', D ⊆ K ∧ (sys M sem E).SReach (D, σ, q) (K, readyPool T l t o, q) ∧
      FitsAt sem (readyPool T l t o) (E.part q) z' ∧ supp (𝔸 := A) z'.1 = supp z.1 := by
  induction n generalizing σ z D with
  | zero =>
    rw [h.zero] at hf ⊢
    exact ⟨D, z, Finset.Subset.refl _, Relation.ReflTransGen.refl, hf, rfl⟩
  | succ n ih =>
    obtain ⟨_, _, N, τ, z', st, hd, hf', he⟩ := h.can (D := D ∪ supp z.1) (by omega) hf
    obtain ⟨m, dec, h'⟩ := h.step (by omega) st
    have hm : m = n := by omega
    subst m
    obtain ⟨K, z'', hK, hr, hf'', he'⟩ := ih h' hf' (D ∪ N ∪ supp z.1)
    exact ⟨K, z'', (Finset.subset_union_left.trans Finset.subset_union_left).trans hK,
      Relation.ReflTransGen.head (.mk hf st hd) hr, hf'', he'.trans he⟩

end SSA.Refinement.NaturalOrder.N8.Proofs
