module

public import Silmaril.Logic.Lem.Directives.Readback.Client
public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Defs
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Fractions.Thms
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # The two signed fraction representations in Num -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Readback.Fractions
open Core Library.Numbers Rational.Examples
open Standard.VerifiedTargets.Fractions (occurrence)
open scoped Shallow Core
set_option maxRecDepth 65536

def names : Names where
  term
    | .hol, "rat_cons", _ => some (Emitted.Native.Op.name false .cons)
    | .isabelle, "Fract", _ => some (Emitted.Native.Op.name true .fract)
    | _, _, _ => none
  ty
    | .hol, "int" | .isabelle, "int" => some "int"
    | .hol, "rat" | .isabelle, "rat" => some "rat"
    | _, _ => none

abbrev ins : Fin 2 → Ty 0 := fun _ => Library.Scalar.int
abbrev nativeIns : Fin 2 → Ty 0 := fun _ => Emitted.Z

def rhs (isa : Bool) : Term Emitted.Native.F Fin.elim0 (Ty.arrows nativeIns Emitted.Q) :=
  if isa then .lam (.lam (lem_app% (Emitted.Native.g .fract) [.var 1, .var 0]))
  else .lam (.lam (lem_app% (Emitted.Native.g .cons) [.var 1, .var 0]))

variable (p : Library.Numbers.Profile) (s : p.choice Rat)

abbrev isa := p.target == .isabelle

abbrev Use := {u : TermUse names (Emitted.Native.table (isa p)) (imported p s).development
  (Ty.arrows ins Emitted.Q) (rhs (isa p)) // u.ref = occurrence p s}

attribute [local irreducible] imported

def find? : Option (Use p s) :=
  (Readback.selected (imported p s).development).findSome? fun site =>
    (site.term? names _ Standard.VerifiedTargets.Emitted.Ground.symbolEq (ref p s).key
      (occurrence p s) (ref p s).found _ (rhs (isa p))).map fun h => ⟨h.val, h.property.2.2⟩

def use : Use p s := (find? p s).get (by cases p <;> lem_rfl)

attribute [local irreducible] use

def srcModel : @Model D (imported p s).development.world.frag :=
  (imported p s).development.world.runtimeAt (imported p s).development.files.extension.types_eq

theorem source_value (u : Use p s) :
    @Term.value _ D _ _ (srcModel p s) u.val.source Fin.elim0 = fraction p s := by
  let _ := D
  have h := u.val.value (srcModel p s) u.property
  exact eq_of_heq (h.trans (congr_arg_heq _ (funext fun i => i.elim0)))

def atCall (t : Rat) (n d : Int) :=
  (use p s).val.RelatedAt (srcModel p s) (Emitted.Native.model (isa p) t)
    (fun _ => Equiv.refl Int) (Equiv.refl Rat) (fun i => if i.val = 0 then n else d)

variable (q r : Int → Int) (a t : Rat)
theorem hol4_iff (n d : Int) :
    atCall (.hol q r) a t n d ↔ d ≠ 0 ∨ (n : Rat) * a = t := by
  unfold atCall TermUse.RelatedAt; rw [source_value]
  exact Standard.VerifiedTargets.Fractions.call_iff q r a t n d

theorem isabelle (n d : Int) : atCall .isabelle () t n d := by
  unfold atCall TermUse.RelatedAt; rw [source_value]
  exact Rational.Examples.isabelle_printer n d

end Silmaril.Logic.Lem.Directives.Readback.Fractions
