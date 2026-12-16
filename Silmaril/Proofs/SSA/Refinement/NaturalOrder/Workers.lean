module

public import Silmaril.SSA.Refinement.NaturalOrder.CounterDefs
public import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Shares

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

abbrev Config (A : Type) [DecidableEq A] [Infinite A] :=
  Pool.Cfg A (Std.modelD16 A).sig (Heap A) (Std.Fml A) (Val A)

abbrev owned (l a : A) (n : ℕ) : Resources A :=
  (Heap.single l (.num n), (heldShare a (occupied l)).2)

abbrev readInc (l a : A) := read l fun v => write l (next v) (deposit a)
abbrev stop (A : Type) [DecidableEq A] [Infinite A] : Code A := stopN fun _ => ⊥

/-- Count completed releases. While held, only the owner may use the count. -/
abbrev Count (A : Type) := ℕ × Option A

def Lock (σ : Config A) (l a : A) (k : Count A) : Prop :=
  σ.lk.val a = some (occupied l, match k.2 with
    | none => .free (part l (.num k.1))
    | some _ => .held)

def View (σ τ : Config A) (i : A) : Prop :=
  τ.pool.val i = σ.pool.val i ∧ τ.tok.val i = σ.tok.val i ∧ τ.th.val i = σ.th.val i

def Running (σ : Config A) (l a i : A) : Prop :=
  σ.th.val i = some (half a (occupied l), .running) ∧ σ.tok.val i = some (half a (occupied l))

/-- The indices count completed releases and remaining worker steps. -/
inductive Worker (σ : Config A) (l a i : A) (k : Count A) : ℕ → ℕ → Prop
  | waiting : Running σ l a i → σ.pool.val i = some (increment l a, share a (occupied l)) →
      Worker σ l a i k 0 5
  | reading : Running σ l a i → k.2 = some i →
      σ.pool.val i = some (readInc l a, owned l a k.1) → Worker σ l a i k 0 4
  | writing : Running σ l a i → k.2 = some i →
      σ.pool.val i = some (write l (.num (k.1+1)) (deposit a), owned l a k.1) → Worker σ l a i k 0 3
  | leaving : Running σ l a i → k.2 = some i →
      σ.pool.val i = some (deposit a, owned l a (k.1+1)) → Worker σ l a i k 0 2
  | stopping : Running σ l a i → σ.pool.val i = some (stop A, share a (occupied l)) →
      Worker σ l a i k 1 1
  | stopped : σ.th.val i = some (half a (occupied l), .stopped (share a (occupied l))) →
      σ.pool.val i = none → σ.tok.val i = none → Worker σ l a i k 1 0

variable {σ τ : Config A} {a i j : A} {k k' : Count A} {u f : ℕ}

theorem Worker.transport (w : Worker σ l a i k u f) (h : View σ τ i) (hk : k.2 = some i → k' = k) :
    Worker τ l a i k' u f := by
  have run : Running σ l a i → Running τ l a i := fun r => ⟨h.2.2.trans r.1, h.2.1.trans r.2⟩
  cases w with
  | waiting r ht => exact .waiting (run r) (h.1.trans ht)
  | reading r ho ht => rw [hk ho]; exact .reading (run r) ho (h.1.trans ht)
  | writing r ho ht => rw [hk ho]; exact .writing (run r) ho (h.1.trans ht)
  | leaving r ho ht => rw [hk ho]; exact .leaving (run r) ho (h.1.trans ht)
  | stopping r ht => exact .stopping (run r) (h.1.trans ht)
  | stopped hs ht tk => exact .stopped (h.2.2.trans hs) (h.1.trans ht) (h.2.1.trans tk)

theorem Worker.table (w : Worker σ l a i k u f) :
    Running σ l a i ∨
      (σ.th.val i = some (half a (occupied l), .stopped (share a (occupied l))) ∧
        σ.pool.val i = none ∧ σ.tok.val i = none ∧ u = 1 ∧ f = 0) := by
  cases w with
  | waiting h _ | reading h _ _ | writing h _ _ | leaving h _ _ | stopping h _ => exact .inl h
  | stopped h ht tk => exact .inr ⟨h, ht, tk, rfl, rfl⟩

/-- Flip even a proper subshare selected by a table action. The combined
fraction is unchanged and the other component must be unheld. -/
theorem flip_share {h : Heap A} {c d : LCell (Std.Fml A)} {e : Resources A} {b : Bool}
    (hj : Join e (cell (Heap A) a c) (h, (cell (Heap A) a d).2))
    (hc : c.held = true ∨ d.held = false) :
    Join e (cell (Heap A) a (c.setHeld b)) (h, (cell (Heap A) a (d.setHeld b)).2) := by
  refine ⟨hj.1, hj.2.1, fun i => ?_, hj.2.2.2⟩
  have hi := hj.2.2.1 i
  by_cases eq : i = a
  · subst i
    simp only [cell, FMap.val_single_self] at hi ⊢
    cases hv : e.2.2.1.val a with
    | none => rw [hv] at hi; cases Option.some.inj hi; rfl
    | some z =>
      rw [hv] at hi
      obtain ⟨k₁, k₂, k₃, k₄, k₅⟩ := OJoin.some_iff.mp hi
      have hz : z.held = false := by
        cases hb : z.held
        · rfl
        · rcases hc with hc | hd
          · exact (k₄ ⟨hb, hc⟩).elim
          · rw [hd, hb, Bool.true_or] at k₅
            cases k₅
      exact OJoin.some_iff.mpr ⟨k₁, k₂, k₃, by simp [hz], by simp [hz]⟩
  · simpa only [cell, FMap.val_single_of_ne eq] using hi

end SSA.Refinement.NaturalOrder.N8.Proofs
