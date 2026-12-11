module

public import Silmaril.Logic.Lem.Indreln.Positive.Seen.Defs
import Silmaril.Logic.Lem.Library.Standard.Numeral.Thms
import all Silmaril.Logic.Lem.Library.Standard.Numeral.Defs
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Standard dictionary arithmetic in the three rule environments -/

public section
namespace Silmaril.Logic.Lem.Indreln.Positive.Seen.Proofs

open Core Reconstruction.Expression Read.Combined
open scoped Shallow

set_option maxRecDepth 48000
variable (isa : Bool)

theorem meets : (group isa).Meets (ok isa) := by
  change ∀ k : Fin 3, (premise isa k).Meets (emit isa) (ok isa) ∧
    ∀ j : Fin 2, (heads isa k j).Meets (emit isa) (ok isa)
  intro k
  constructor
  · rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · exact True.intro
    · exact ⟨⟨trivial, trivial⟩, trivial⟩
    · exact ⟨trivial, fun _ => ⟨⟨trivial, trivial⟩, trivial⟩⟩
  · intro j
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    all_goals first
      | exact True.intro
      | exact ⟨trivial, fun i => Fin.elim0 i⟩
      | exact ⟨⟨(add isa).property, trivial⟩, trivial, fun i => Fin.elim0 i⟩

variable (δ : TyEnv 0)

theorem agrees :
    letI := (world isa).types
    (group isa).Agrees (runtime isa) δ (meaning isa δ) (ok isa) :=
  have on : (world isa).rules.isSome := by exact congrArg Option.isSome (site isa).rules_eq
  ⟨(world isa).dataLaw on, (world isa).listsLaw on,
    Guarded.realizes (plan isa) (world isa) (ns isa) [] δ, meets isa⟩

private abbrev conv := Library.Adapter.Symbol.scalar (.fromNumeral .nat)
private abbrev plusOp := Library.Adapter.Symbol.scalar (.arithmetic .nat .add)

private noncomputable def convRef :=
  (Shallow.value? (linked isa).development conv.key conv.scheme).get (by cases isa <;> lem_rfl)
private noncomputable def addRef :=
  (Shallow.value? (linked isa).development plusOp.key plusOp.scheme).get (by cases isa <;> lem_rfl)

-- Substitutions used by the selected monomorphic instance bodies.
private def empty : TyEnv 0 := fun _ => ⟨Bool, false⟩
private noncomputable def inst : TyEnv 0 :=
  letI := (plan isa).types
  fun i => (Fin.elim0 i : Ty 0).denote δ

private noncomputable def literal (n : Nat) : Nat :=
  Library.Standard.Numeral.number (linked isa) (convRef isa)
    ⟨world isa, (linked isa).development.files.extension⟩ empty δ n

private noncomputable def current (n : Nat) : Nat :=
  letI := Library.Scalar.types (plan isa).types
  let lib := At.scalars (plan isa) (site isa)
  let u := (Library.Scalar.payload (Γ := Fin.elim0) n).map lib.scalar.hom
  (convRef isa).apply empty (@Term.value _ (plan isa).types _ _ ((world isa).runtimeAt (site isa).types_eq) u δ)

private theorem castComp {a b D E} (i : Elaboration.Component a b D) (e : D = E) :
    cast (congrArg (Elaboration.Component a b) e) (i.trans (.refl b)) = e ▸ i := by cases e; rfl

private theorem current_eq (n : Nat) : current isa δ n = literal isa δ n := by
  unfold current At.scalars Under.scalars
  rw [Library.Adapter.importsAt_eq, castComp _ (plan isa).scalars.eq_types.symm]
  rfl

theorem numeral (k : Fin 3) (raw : String) (n : Nat) :
    letI := (world isa).types
    ∀ ρ, ((number isa k raw n).emit (emit isa)).eval (runtime isa) δ ρ = n := by
  intro ρ
  calc
    _ = current isa δ n := by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> cases isa <;> lem_rfl
    _ = literal isa δ n := current_eq isa δ n
    _ = n := Library.Standard.Numeral.number_eq (linked isa) (convRef isa)
      (by cases isa <;> lem_rfl) (by cases isa <;> lem_rfl) _ _ _ _

theorem addition :
    letI := (world isa).types
    ∀ ρ, ((add isa).val.emit (emit isa)).eval (runtime isa) δ ρ = Nat.add := by
  intro ρ
  calc
    _ = (show Nat → Nat → Nat from (addRef isa).apply (inst isa empty)) := by cases isa <;> lem_rfl
    _ = Nat.add := plusOp.standardValue (linked isa) (addRef isa)
      (by cases isa <;> lem_rfl) (by cases isa <;> lem_rfl) (inst isa empty)

end Silmaril.Logic.Lem.Indreln.Positive.Seen.Proofs
