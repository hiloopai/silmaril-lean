module

public import Silmaril.Logic.Lem.Pattern.NominalNat.Defs
public import Silmaril.Logic.Lem.Pattern.Linker.Defs
public import Silmaril.Logic.Lem.Library.Strings.Pattern.Terms

/-! # Nominal naturals alongside datatype and string observations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.NominalNat
open Core Elaboration Library Datatype.Adapter

abbrev head := Scalar.head ["Num"] "natural"

/-- Change only the protected Num.natural location. -/
def table {D base : TypeModel} (T : Coverage.Table D) (e : D = Scalar.types base) :
    Coverage.Table D where
  lookup c := if c == head then none else T c
  indexed c := if c == head then none else T.indexed c
  fixed c := if h : c = head then by
      subst c; subst D
      exact fun _ _ => Bits.nat
    else T.fixed c

variable {base : TypeModel} {n : Nat}

theorem observed (T : Coverage.Table (Scalar.types base)) :
    Observed base (Coverage.observations (Strings.Patterns.table (table T rfl) rfl)) := by
  intro n δ x
  change (Coverage.observations (Strings.Patterns.table (table T rfl) rfl)).named head _ _ _ x = _
  rw [Coverage.unfolding]; rfl

variable {f : Frame} (s : Linker.ImportAt f (Scalar.model base)) (T : Coverage.Table f.types)

@[instance_reducible] def observations :=
  Coverage.observations (Strings.Patterns.table (table T s.types) s.types)

/-- Transport only the two additional operations. Other patterns do not
have to reduce the carrier equality to use the resolver. -/
def operators (r : @Resolver f.types (observations s T) _ f.runtime n) :
    letI := f.types
    letI := observations s T
    (Nat → Constant f.runtime (Scalar.natural : Ty n)) × (Nat → Shift f.runtime (Scalar.natural : Ty n)) := by
  obtain ⟨eq, i⟩ := s
  cases f; cases eq
  letI := Scalar.types base
  letI := Coverage.observations (Strings.Patterns.table (table T rfl) rfl)
  exact (constant i r.data (observed T), fun k => ⟨add i k, offset i (observed T) k⟩)

/-- Only specialize at the nominal natural type. Do not reinterpret
other numerals, offsets, integers or indexed word types. -/
def extend (r : @Resolver f.types (observations s T) _ f.runtime n) :
    @Resolver f.types (observations s T) _ f.runtime n :=
  letI := f.types
  letI := observations s T
  { r with
    constant? := fun lit a =>
      match lit with
      | .num _ k => if h : Scalar.natural = a then some (h ▸ (operators s T r).1 k) else r.constant? lit a
      | _ => r.constant? lit a
    offset? := fun k a =>
      if h : Scalar.natural = a then some (h ▸ (operators s T r).2 k) else r.offset? k a }

/-- Read the unchanged natural value at the importing frame. -/
def valueAt (δ : TyEnv n) (x : @Val n f.types δ Scalar.natural) : Nat :=
  cast (congrArg (fun D => @Val n D δ Scalar.natural) s.types) x

end Silmaril.Logic.Lem.Pattern.NominalNat
