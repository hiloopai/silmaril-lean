module

public import Silmaril.SSA.BasePreservation.IsolatedCell.Thms

/-! # Heap keys across observations and ghost choices

New proofs for Neel Krishnaswami's *ssa-v2*, base S2.
See `NOTICES/KrishnaswamiSSA`. No changes to the contracts or rules.
-/

@[expose] public section
namespace SSA.BasePreservation.AllocationKeys
open Ref SSA.Std Escape

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}

/-- At fixed parameters and witness, every admitted heap has the same
keys. The contents need not be unique or supported by the parameters. -/
def FixedKeys (P : Assn (model N) Γ) : Prop :=
  ∀ γ x w, x ∈ P.sat γ → w ∈ P.sat γ → x.dom = w.dom

/-- With `reading = true`, only reads and observations before jumping
to an exit. Otherwise all five actions, exhale, generation and location
inhale of the empty heap are allowed. An observation may have arbitrary
footprints if its continuation is a read-only stage. -/
def Check (reading : Bool) : {Γ : Ctx sig} → {l : sig.LTy} → {i : sig.CTy} →
    RTm (model N) Γ l i → Prop
  | _, _, _, .stoup | _, _, _, .top | _, _, _, .abort _ | _, _, _, .par .. => True
  | _, _, _, .fst t | _, _, _, .snd t | _, _, _, .app t _ => Check reading t
  | _, _, _, .slet t u | _, _, _, .fix t u | _, _, _, .pair t u => Check reading t ∧ Check reading u
  | _, _, _, .lam r | _, _, _, .let_ _ r | _, _, _, .letpair _ r => Check reading r
  | _, _, _, .op f _ r => (reading = true → f = .read) ∧ Check reading r
  | _, _, _, .exhale _ _ r | _, _, _, .new r => reading = false ∧ Check reading r
  | _, _, _, .case _ r s => Check reading r ∧ Check reading s
  | _, _, _, .observe _ P r => Check true r ∨ FixedKeys P ∧ Check reading r
  | _, _, _, .inhale A P r => reading = false ∧ A = Addr ∧ P = .emp ∧ Check reading r

/-- Every fresh witness occurs as an owned key on enabled inputs. -/
def Allocated {A : sig.Ty} (P : Assn (model N) Γ) (Q : Assn (model N) (A :: Addr :: Γ)) : Prop :=
  ∀ γ, (P.sat γ).Nonempty → ∀ (y : N) (a : (model N).ty A) (w : Heap N),
    y ∉ Nom.supp γ → w ∈ Q.sat ((γ, y), a) → y ∈ w.dom

namespace Overwrite

/-- Observe the most recent address. Its cell can contain any number or pointer. -/
noncomputable def footprint (N : Type) [DecidableEq N] [Infinite N] (Γ : Ctx sig) :
    Assn (model N) (Addr :: Addr :: Γ) :=
  (Assn.eqTop (.var .z)).and (ptAny (.var .z))

/-- Inhale an address, store its pointer in a newly allocated cell, observe
the cell's key and use the observed address to overwrite the pointer. -/
noncomputable def program (N : Type) [DecidableEq N] [Infinite N] (Γ : Ctx sig) (k : ℕ) :
    RTm (model N) Γ (.arr .unit) .reg :=
  .inhale Addr .emp (.op .alloc (BaseStructure.Weakening.ptr .z)
    (.observe Addr (footprint N (Addr :: Γ)) (.op .write (.pair (.var .z) (numT k)) (.app .stoup .unit))))

/-- Return unit and leave the isolated cell containing the number. -/
noncomputable def code (N : Type) [DecidableEq N] [Infinite N] (k : ℕ) : Parameters.Code N [] :=
  { IsolatedCell.allocateOnly N k with c := program N [] k }

end Overwrite

end SSA.BasePreservation.AllocationKeys
