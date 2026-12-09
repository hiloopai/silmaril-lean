module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.SumCase.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Traits.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

variable {Γ : List VarSort}
variable {A : TraitContext Γ} {E : Edges Γ} {L : LocalLifetimes Γ} {ty : Ty Γ}

/-- Access to a pointee and the source state after closing the read.
Copy and aliveness are source evidence. A move from an owner leaves
uninitialized storage at the same width and allocation denominator. -/
inductive LayoutRead (A : TraitContext Γ) (E : Edges Γ) (L : LocalLifetimes Γ) (ty : Ty Γ) where
  | ownMove (allocation : LayoutWidth Γ)
  | ownCopy (allocation : LayoutWidth Γ) (copy : HasTrait A .copy ty)
  | uniqueCopy (κ : LftTerm Γ) (copy : HasTrait A .copy ty) (alive : LifetimeAlive E L κ)
  | sharedCopy (κ : LftTerm Γ) (copy : HasTrait A .copy ty) (alive : LifetimeAlive E L κ)

def LayoutRead.input (read : LayoutRead A E L ty) (path : LayoutPath Γ) : LayoutResource Γ :=
  match read with
  | .ownMove n | .ownCopy n _ => .owned path n (.typed ty)
  | .uniqueCopy κ _ _ => .hasty path (.unique κ ty)
  | .sharedCopy κ _ _ => .hasty path (.shared κ ty)

def LayoutRead.output (read : LayoutRead A E L ty) (path : LayoutPath Γ) : LayoutResource Γ :=
  match read with
  | .ownMove n => .owned path n (.uninit (.sizeOf ty))
  | .ownCopy n _ => .owned path n (.typed ty)
  | .uniqueCopy κ _ _ => .hasty path (.unique κ ty)
  | .sharedCopy κ _ _ => .hasty path (.shared κ ty)

/-- The width-one premise of S-deref for scalars and represented
one-cell pointers. The pointee of a pointer may have arbitrary width. -/
inductive OneCell : Ty Γ → Prop where
  | integer : OneCell .integer
  | boolean : OneCell .boolean
  | uninit : OneCell (.uninit 1)
  | owned (n : Nat) (inner : Ty Γ) : OneCell (.owned n inner)
  | box (inner : Ty Γ) : OneCell (.box inner)
  | unique (κ : LftTerm Γ) (inner : Ty Γ) : OneCell (.unique κ inner)
  | shared (κ : LftTerm Γ) (inner : Ty Γ) : OneCell (.shared κ inner)

/-- The result slot of the open load, separate from the restored place. -/
def LayoutRead.instruction (read : LayoutRead A E L ty) (path : LayoutPath Γ) :
    LayoutInstructionJudgment Γ :=
  ⟨E, L, [read.input path], .readOne path,
    [(read.output path).subst Substitution.weakenVal,
     .plain (.hasty (.root (.var .here)) (ty.subst Substitution.weakenVal))]⟩

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
