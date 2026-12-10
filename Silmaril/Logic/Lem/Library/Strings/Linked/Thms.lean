module

public import Silmaril.Logic.Lem.Standard.Thms
public import Silmaril.Logic.Lem.Library.Strings.Thms

/-! # Recover String_extra's selected equations in a complete standard development -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Strings

open Core Elaboration Standard HOL4.FromLem

abbrev carriers {t} (p : Prepared t) :=
  Numbers.FixedTypes.extend (Numbers.Rational.extend p.types)

variable {t : Surface.Target} {ss : Sources} {s : Scope}
  {l : Surface.Span} {x : Surface.Name} {ty : Surface.Scheme}

private theorem prover (p : Prepared t) : t = .hol ∨ t = .isabelle := by
  have selected := p.selected
  cases h : p.backend <;> simp_all [Word.Backend.target]

theorem linkedOrd (d : Linked t ss) (key : s.key x.val = ["String_extra", "ord"])
    (job : Job.install s ⟨l, .spec x none ty⟩ (ord (carriers d.prepared)).publication ∈ d.development.files.jobs) :
    (ord (carriers d.prepared)).Realized d.development.world.frame := by
  apply (d.number job ?_).2
  rw [key]; rcases prover d.prepared with rfl | rfl <;> rfl

theorem linkedChr (d : Linked t ss) (key : s.key x.val = ["String_extra", "chr"])
    (job : Job.install s ⟨l, .spec x none ty⟩ (chr (carriers d.prepared)).publication ∈ d.development.files.jobs) :
    (chr (carriers d.prepared)).Realized d.development.world.frame := by
  apply (d.number job ?_).2
  rw [key]; rcases prover d.prepared with rfl | rfl <;> rfl

theorem linkedNat (d : Linked .hol ss) (key : s.key x.val = ["String_extra", "stringFromNat"])
    (job : Job.install s ⟨l, .spec x none ty⟩ (fromNat (carriers d.prepared)).publication ∈ d.development.files.jobs) :
    (fromNat (carriers d.prepared)).Realized d.development.world.frame :=
  (d.number job (by rw [key]; rfl)).2

theorem linkedNatural (d : Linked .hol ss) (key : s.key x.val = ["String_extra", "stringFromNatural"])
    (job : Job.install s ⟨l, .spec x none ty⟩ (fromNatural (carriers d.prepared)).publication ∈ d.development.files.jobs) :
    (fromNatural (carriers d.prepared)).Realized d.development.world.frame :=
  (d.number job (by rw [key]; rfl)).2

end Silmaril.Logic.Lem.Library.Strings
