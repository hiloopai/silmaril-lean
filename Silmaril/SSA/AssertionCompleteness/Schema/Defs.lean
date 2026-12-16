module

public import Silmaril.SSA.AssertionCompleteness.Defs
public import Silmaril.SSA.AssertionCompleteness.Targets.Defs

/-!
# Neel Krishnaswami's schematic class K2

Three uninterpreted, total pure symbols suffice. The programs use
no heap actions, preconditions, postconditions, or data equations.
An instance of a fixed template repeats one fixed piece of syntax.
-/

@[expose] public section

namespace Silmaril.SSA.AssertionCompleteness.Schema

open _root_.SSA

inductive Symbol
  | start | next | view

abbrev S : Sig :=
  { Std.sig with
    POp := Symbol
    psrc := fun p => match p with | .start => .unit | .next | .view => V
    ptrg := fun p => match p with | .start | .next => V | .view => .sum .unit V }

abbrev World := Interpretation S

/-- One witness interpretation. All heap actions and the scheduler are unchanged. -/
def naturalOp : (p : S.POp) → Ref.TyDen (Std.base ℕ) (S.psrc p) →
    Ref.TyDen (Std.base ℕ) (S.ptrg p)
  | .start, _ => .num 0
  | .next, v => .num (number v + 1)
  | .view, v => match number v with
    | 0 => .inl .unit
    | n + 1 => .inr (.num n)

theorem natural_smul (p : S.POp) (π : Nom.FinPerm ℕ) (v : Ref.TyDen (Std.base ℕ) (S.psrc p)) :
    naturalOp p (π • v) = π • naturalOp p v := by
  cases p <;> cases v <;> try rfl
  rename_i k
  cases k <;> rfl

noncomputable abbrev naturals : World :=
  ⟨ℕ, Heap ℕ,
    { base := Std.base ℕ, pop := naturalOp, pop_smul := natural_smul,
      mach := Std.mach ℕ, sched := Std.sched, loc := .loc, ofName := id,
      ofName_smul := fun _ _ => rfl }⟩

abbrev Arrow (A B : S.Ty) := Lbl S [] (.arr B) (.arr A)

/-- A tuple of three *finite* sequential label terms. -/
structure Template where
  zero : Arrow .unit V
  succ : Arrow V V
  run : Arrow V .unit

def Template.literal (t : Template) : ℕ → Arrow .unit V
  | 0 => t.zero
  | n + 1 => .slet t.succ (t.literal n)

/-- Unary repetition is the only syntax depending on the code number. -/
def Template.region (t : Template) (n : ℕ) : Reg S [] (.arr .unit) :=
  .app (.slet t.run (t.literal n)) .unit

/-- In particular, exclude scheduler choice. -/
def Pure {Γ : Ctx S} {l : S.LTy} {p : S.CTy} (t : LTm S Γ l p) :=
  fragment True (fun _ => False) t

/-- K2 for a class of interpretations of the common signature. -/
def Template.Valid (t : Template) (K : World → Prop) (n : ℕ) : Prop :=
  ∀ w, K w → Equivalent (realize w.model (t.region n)) spin

end Silmaril.SSA.AssertionCompleteness.Schema
