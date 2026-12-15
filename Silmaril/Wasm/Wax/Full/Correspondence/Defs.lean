module

public import Silmaril.Wasm.Wax.Full.Pipeline.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Module.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Convert.Defs

@[expose] public section

/-! # Correspondence at the closed, specialized WAX AST boundary

A profile supplies judgments. Their definitions must be reviewed independently
of the functions under test. In particular, `emit` specifies the translation
selected by the language's disambiguation and defaulting rules.
-/

namespace Silmaril.Wasm.Wax.Full.Correspondence

abbrev Source := Module Loc

/-- Executable graph under test. Includes target validation. Forgets layout and metadata. -/
def Projects (o : Options) (a : Source) (c : Wasm.Module) : Prop :=
  ∃ out l, Pipeline.toOutput o a = .ok out ∧ Bridge.toCoreModule out.payload = .ok (c, l)

structure Profile where
  /-- Input envelope for soundness. A positive fragment may restrict this to its members. -/
  scope : Source → Prop
  /-- Well-formedness, typing, WAX guards and representability. -/
  admitted : Source → Prop
  emit : Source → Wasm.Module → Prop
  /-- Independent equivalence, e.g. equality of binding-aware normal forms. -/
  same : Source → Source → Prop

/-- Positive coverage from a family of independent source witnesses and
their structural Core interpretations. Makes no rejection claim on sources. -/
def positive {K : Type} (has : Source → K → Prop) (core : K → Wasm.Module)
    (same : Source → Source → Prop) : Profile where
  scope a := ∃ k, has a k
  admitted a := ∃ k, has a k
  emit a c := ∃ k, has a k ∧ c = core k
  same := same

def Profile.image (p : Profile) (c : Wasm.Module) : Prop :=
  ∃ a, p.admitted a ∧ p.emit a c

/-- Compare successful translations only. Errors never form an equivalence class. -/
def Kernel (o : Options) (a b : Source) : Prop :=
  ∃ c, Projects o a c ∧ Projects o b c

structure Forward (o : Options) (p : Profile) : Prop where
  inScope : ∀ {a}, p.admitted a → p.scope a
  adequate : ∀ a, p.admitted a ↔ ∃ c, p.emit a c
  projects : ∀ {a out}, p.scope a → Pipeline.toOutput o a = .ok out →
    ∃ c l, Bridge.toCoreModule out.payload = .ok (c, l)
  sound : ∀ {a c}, p.scope a → Projects o a c → p.emit a c
  complete : ∀ {a c}, p.emit a c → Projects o a c
  valid : ∀ {a c}, p.emit a c → Wasm.Validation.ModuleValid c

/-- Stronger than preservation of a list of known sugars. Both directions matter. -/
def KernelExact (o : Options) (p : Profile) : Prop :=
  ∀ {a b}, p.admitted a → p.admitted b → (p.same a b ↔ Kernel o a b)

abbrev Decoder := Wasm.Module → Option Source

def production : Decoder := fun c => (Decompile.Convert.decompile c).toOption

/-- An exact decoder for this profile rejects everything outside its image. -/
structure Reverse (p : Profile) (read : Decoder) : Prop where
  sound : ∀ {c a}, read c = some a → p.admitted a ∧ p.emit a c
  complete : ∀ {c}, p.image c → ∃ a, read c = some a

/-- Partial normalization induced by a certified section. Never used to define admission. -/
def Normalizes (o : Options) (read : Decoder) (a b : Source) : Prop :=
  ∃ c, Projects o a c ∧ read c = some b

end Silmaril.Wasm.Wax.Full.Correspondence
