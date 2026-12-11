module

public import Silmaril.Logic.Lem.Indreln.Source.Comparison.Thms
public import Silmaril.Logic.Lem.Standard.Thms
import Silmaril.Logic.Lem.Elaboration.Shape.Thms

/-! # Checking priority at a Standard inductive declaration -/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln.Source.Comparison
open Elaboration (Scope World Publication Extension)
variable {t : Surface.Target} {w : World}

/-- The rest of the file is free to use additional policies. Only dispatch on
relation declarations must agree, with the *actual* expression checker. -/
def AgreesOnRelations {r D} (a b : Elaboration.Hooks (some r) D) : Prop :=
  ∀ w hr hd s (d : Surface.Decl) pub go ts rs bodies, d.val = .relations ts rs bodies →
    a.runInstallKeys w hr hd s d pub go = b.runInstallKeys w hr hd s d pub go

theorem AgreesOnRelations.refl {r D} (a : Elaboration.Hooks (some r) D) : AgreesOnRelations a a := by
  intros w hr hd s d pub go ts rs bodies node; rfl

theorem AgreesOnRelations.prepend {r D} (a : Elaboration.Hooks (some r) D) {b c} (h : AgreesOnRelations b c) :
    AgreesOnRelations (a.orElse b) (a.orElse c) := by
  intro w hr hd s d pub go ts rs bodies node
  rw [Elaboration.Hooks.runInstallKeys_orElse, Elaboration.Hooks.runInstallKeys_orElse,
    h w hr hd s d pub go ts rs bodies node]

def withPrior {r D} (first : Option (Elaboration.Hooks (some r) D)) (normal : Elaboration.Hooks (some r) D) :=
  match first with
  | none => normal
  | some a => a.orElse normal

section
attribute [local irreducible] Standard.Prepared.rules

/-- Standard in the linker's actual rule set. The comparison checks
that any earlier handler declines the declaration being identified. -/
structure Setup (t : Surface.Target) where
  prepared : Standard.Prepared t
  rules : Elaboration.Rules
  incl : Elaboration.Component prepared.rules rules prepared.types
  prior? : Option (Elaboration.Hooks (some rules) prepared.types)
  hooks : Elaboration.Hooks (some rules) prepared.types
  onRelations : AgreesOnRelations hooks (withPrior prior? (prepared.adapter rules incl))

end

namespace Setup

def standard (p : Standard.Prepared t) : Setup t :=
  ⟨p, p.rules, .refl _, none, p.hooks, .refl _⟩

/-- The component maps are those of `(a.combine p.adapter h).hooks`. -/
def combined (p : Standard.Prepared t) {r} (a : Elaboration.Adapter r p.types)
    (h : r.target = p.rules.target) : Setup t :=
  let i := Elaboration.Component.refl (r.union p.rules h) (D := p.types)
  ⟨p, _, (Elaboration.Component.right h).trans i, some (a _ ((Elaboration.Component.left h).trans i)),
   (a.combine p.adapter h).hooks, .refl _⟩

variable (p : Setup t)

def usingAdapter (a : Elaboration.Adapter p.prepared.rules p.prepared.types) :=
  withPrior p.prior? (a p.rules p.incl)

theorem standard_hooks (p : Standard.Prepared t) : (standard p).hooks = p.hooks := rfl

theorem combined_hooks (p : Standard.Prepared t) {r} (a : Elaboration.Adapter r p.types)
    (h : r.target = p.rules.target) :
    (combined p a h).hooks = (a.combine p.adapter h).hooks := rfl

end Setup

variable (p : Setup t)

theorem included : (Adapter.policy t).Included p.rules := by
  refine (Elaboration.Component.trans ?_ (p.prepared.sourcePart.trans p.incl)).rules
  unfold Standard.Prepared.sourceRules
  refine Elaboration.Component.trans ?_ (Elaboration.Component.right ?_) <;>
    first | apply Elaboration.Component.left | rfl

abbrev Prefix := Extension (World.start p.rules p.prepared.types) w

/-- Keep the actual recursive expression checker and all competing handlers.
Only the inductive-declaration component abstains. -/
def uncontested (ext : Prefix (w := w) p) (fuel : Nat) (s : Scope) (d : Surface.Decl)
    (pub : Publication) : Bool :=
  let hooks := p.hooks.forward ext
  let go := fun ps => Elaboration.synthGroup w (hooks.runGroup w rfl rfl) s.visible ps fuel
  let others := p.usingAdapter (p.prepared.adapterWith (fun _ _ => {}))
  (others.runInstallKeys w ext.rules_eq ext.types_eq s d pub go).isNone

variable {F : Core.Fragment} {n m} {σ : Signature n m} {B : Block F σ} {f : Core.Hom F w.frag}
  {D} (Q : Adapter.Full D) {s : Scope} {d : Surface.Decl} {pub : Publication}
  (c : Reconstructed t w s d pub f B) (plain : ¬ generates c.batch.group.members)

def Reconstructed.advance (ext : Prefix (w := w) p) : Prefix (w := c.world Q plain) p :=
  ext.comp (c.batch.withFull Q (included p) ext.rules_eq plain).extension

end Silmaril.Logic.Lem.Indreln.Source.Comparison
