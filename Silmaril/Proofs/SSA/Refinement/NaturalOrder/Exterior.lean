module

public import Silmaril.SSA.Refinement.NaturalOrder.CounterDefs
public import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Workers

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

abbrev Table (A : Type) := Tbl A (Heap A) (Std.Fml A)

/-- Table visible outside a private lock and the outstanding handles. -/
structure Exterior (U T : Table A) (a : A) (I : Finset A) : Prop where
  lock : T.lk.val a = none
  locks : ∀ b, b ≠ a → T.lk.val b = U.lk.val b
  hidden : ∀ i ∈ I, T.th.val i = none
  handles : ∀ i ∉ I, T.th.val i = U.th.val i

structure Shadow (σ : Config A) (T : Table A) (t : A) (o : Option (Std.Fml A)) (a : A) (I : Finset A) :
    Prop extends Exterior σ.toTbl T a I where
  out : σ.out = FMap.empty
  rest : σ.rest = emp
  tok : ∀ i ∉ I, σ.tok.val i = (tokOne t o).val i

variable {T U : Table A} {o : Option (Std.Fml A)} {I : Finset A}

theorem Shadow.child (h : Shadow σ T t o a I) (hi : i ∈ I)
    (hview : ∀ j, j ≠ i → View σ τ j) (he : τ.out = σ.out ∧ τ.rest = σ.rest ∧
      ∀ b, b ≠ a → τ.lk.val b = σ.lk.val b) : Shadow τ T t o a I := by
  have hv : ∀ j ∉ I, View σ τ j := fun j hn => hview j (fun eq => hn (eq.symm ▸ hi))
  exact ⟨⟨h.lock, fun b hn => (h.locks b hn).trans (he.2.2 b hn).symm, h.hidden,
    fun j hn => (h.handles j hn).trans (hv j hn).2.2.symm⟩, he.1.trans h.out, he.2.1.trans h.rest,
    fun j hn => (hv j hn).2.1.trans (h.tok j hn)⟩

theorem Shadow.spawn (h : Shadow σ T t o a I) (hi : σ.th.val i = none)
    (hout : τ.out = σ.out) (hr : τ.rest = σ.rest) (hl : τ.lk = σ.lk)
    (hth : ∀ j ≠ i, τ.th.val j = σ.th.val j) (htk : ∀ j ≠ i, τ.tok.val j = σ.tok.val j) :
    Shadow τ T t o a (insert i I) := by
  have e : T.th.val i = none := by
    by_cases hi' : i ∈ I
    · exact h.hidden i hi'
    · exact (h.handles i hi').trans hi
  refine ⟨⟨h.lock, fun b hn => by rw [hl]; exact h.locks b hn, ?_, ?_⟩,
    hout.trans h.out, hr.trans h.rest, ?_⟩
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact e
    · exact h.hidden _ hj
  · intro j hj
    simp only [Finset.mem_insert, not_or] at hj
    exact (h.handles j hj.2).trans (hth j hj.1).symm
  · intro j hj
    simp only [Finset.mem_insert, not_or] at hj
    exact (htk j hj.1).trans (h.tok j hj.2)

theorem Shadow.join (h : Shadow σ T t o a (insert i I)) (hi : i ≠ t) (htk : σ.tok.val i = none)
    (hout : τ.out = σ.out) (hr : τ.rest = σ.rest) (hl : τ.lk = σ.lk)
    (hth : τ.th = σ.th.erase i) (htok : τ.tok = σ.tok) : Shadow τ T t o a I := by
  refine ⟨⟨h.lock, fun b hn => by rw [hl]; exact h.locks b hn,
    fun j hj => h.hidden j (Finset.mem_insert_of_mem hj), ?_⟩, hout.trans h.out, hr.trans h.rest, ?_⟩
  · intro j hj
    by_cases e : j = i
    · subst j; rw [hth, FMap.val_erase_self]; exact h.hidden i (Finset.mem_insert_self ..)
    · rw [hth, FMap.val_erase_of_ne _ e]
      exact h.handles j (by simp [e, hj])
  · intro j hj
    by_cases e : j = i
    · subst j; rw [htok, htk, tokOne_val_of_ne hi]
    · rw [htok]
      exact h.tok j (by simp [e, hj])

omit [Infinite A] in
theorem Exterior.done (h : Exterior U T a ∅) : U.lkDel a = T := by
  have e : U.lk.erase a = T.lk := by
    apply FMap.ext_val
    funext b
    by_cases eq : b = a
    · subst b; rw [FMap.val_erase_self, h.lock]
    · rw [FMap.val_erase_of_ne _ eq, h.locks _ eq]
  have f := FMap.ext_val (funext fun b => (h.handles b (by simp)).symm)
  change (⟨U.lk.erase a, U.th⟩ : Table A) = T
  rw [e, f]

end SSA.Refinement.NaturalOrder.N8.Proofs
