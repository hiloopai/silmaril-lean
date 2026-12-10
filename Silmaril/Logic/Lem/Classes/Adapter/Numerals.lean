module

public import Silmaril.Logic.Lem.Classes.Adapter.Expression
public import Silmaril.Logic.Lem.Library.Adapter.Defs

/-! # Interpreting numeric literals via the pinned library class -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Adapter
open Core
open Elaboration (World Namespace Check reject)

/-- The compiler uses the absolute library name even under local shadowing. -/
def numeralClass : Class :=
  ⟨["Num", "Numeral"], [("fromNumeral", .arr Library.Scalar.numeral (.param 0))], true⟩

abbrev conversion : numeralClass.Field := ⟨0, by decide⟩
abbrev conversionKey := methodKey numeralClass conversion

def HasNumerals (w : World) (ctx : Context) (ns : Namespace) : Prop :=
  hasMetadata numeralClass.path ns ∧
  (ctx.methods.lookup conversionKey).map Sigma.fst = some numeralClass ∧
  (w.lookup conversionKey).map Sigma.fst = some (numeralClass.signature conversion).lower

instance (w : World) (ctx : Context) (ns : Namespace) : Decidable (HasNumerals w ctx ns) := by
  unfold HasNumerals; infer_instance

variable {n d : Nat} {Γ : Ctx n d} {a : Ty n} {w : World} {base : TypeModel} {hd : w.types = Library.Scalar.types base}

/-- Select a genuine instance. An inline class cannot be left as an
abstract requirement. Only the scalar library supplies the raw payload. -/
def Converted (ctx : Context) (ns : Namespace) (lib : Library.Adapter.Imports base w hd)
    (b : Bindings Γ) (k : Nat) (out : Term w.frag Γ a) : Prop :=
  (HasNumerals w ctx ns ∧ Grouping.clear a) ∧ isParam a = false ∧
    ∃ rs, Installed w ctx.factories rs ∧ ∃ (p : Evidence w.frag ⟨numeralClass, a⟩)
      (u : Term w.frag Γ (numeralClass.dict a)), Selected rs p ∧ Builds b.env p u ∧
      out = Library.Adapter.applyNumeral lib (Dictionary.project w.data u conversion) k

def convert (ctx : Context) (ns : Namespace) (lib : Library.Adapter.Imports base w hd)
    (b : Bindings Γ) (span : Surface.Span) (fuel k : Nat) (a : Ty n) :
    Check {u : Term w.frag Γ a // Converted ctx ns lib b k u} := do
  let ⟨ha⟩ ← requireClear span (Grouping.clear a)
  if hc : HasNumerals w ctx ns then
    let some ⟨rs, hr⟩ := load w ctx.factories | reject span "invalid class instance table"
    if hp : isParam a then reject span "Num.Numeral cannot be abstracted"
    else match h : synth rs fuel b.env ⟨numeralClass, a⟩ with
    | none => reject span "missing Num.Numeral instance or exhausted search"
    | some dict =>
      let u := Library.Adapter.applyNumeral lib (Dictionary.project w.data dict conversion) k
      return ⟨u, ⟨hc, ha⟩, Bool.eq_false_iff.mpr hp, rs, hr, by
        obtain ⟨p, hp, hb⟩ := synth_sound h
        exact ⟨p, dict, hp, hb, rfl⟩⟩
  else reject span "Num.Numeral and its fromNumeral method are required"

end Silmaril.Logic.Lem.Classes.Adapter
