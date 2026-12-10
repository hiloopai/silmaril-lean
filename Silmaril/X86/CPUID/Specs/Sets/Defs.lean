module

public import Silmaril.X86.CPUID.Specs.Range.Defs

/-! Sets of query observations and sets of whole CPUID implementations. -/

@[expose] public section
namespace Silmaril.X86.CPUID.Specs

abbrev QuerySpec := CPUIDQuery → Prop
abbrev ResultSpec := CPUIDQuery → CPUIDWords → Prop
abbrev BundleSpec := Oracle → Prop

def ResultSpec.implies (R S : ResultSpec) : Prop := ∀ q w, R q w → S q w

def ResultSpec.inter (R S : ResultSpec) : ResultSpec := fun q w => R q w ∧ S q w

def BundleSpec.implies (A B : BundleSpec) : Prop := ∀ c, A c → B c

def BundleSpec.inter (A B : BundleSpec) : BundleSpec := fun c => A c ∧ B c

def BundleSpec.models (B : BundleSpec) (c : CPUIDImplementation) : Prop := B c.result

/-- Projection preserves individual observations, and can lose correlations. -/
def project (B : BundleSpec) : ResultSpec := fun q w => ∃ c, B c ∧ c q = w

def lift (R : ResultSpec) : BundleSpec := fun c => ∀ q, R q (c q)

def possible (R : ResultSpec) : QuerySpec := fun q => ∃ w, R q w

def cylinder (V : QuerySpec) : ResultSpec := fun q _ => V q

/-- Ignore constraints on invisible queries. -/
def restrictVisibility (V : QuerySpec) (R : ResultSpec) : ResultSpec :=
  fun q w => V q → R q w

/-- Keep correlations among visible observations by requiring a *single*
witness agreeing with the candidate on all visible queries. -/
def BundleSpec.forget (V : QuerySpec) (B : BundleSpec) : BundleSpec :=
  fun c => ∃ d, B d ∧ ∀ q, V q → c q = d q

/-- The context fixes any enumeration, platform data or decoding choices. -/
class ProvidesSpec (α : Type) (Context : outParam Type) where
  spec : α → Context → BundleSpec

/-- More informative inputs are below less informative inputs. Their sets
of possible implementations are correspondingly smaller. -/
class MonotoneProvidesSpec (α : Type) (Context : outParam Type)
    [LE α] [ProvidesSpec α Context] : Prop where
  mono : ∀ {a b : α}, a ≤ b → ∀ ctx : Context,
    BundleSpec.implies (ProvidesSpec.spec a ctx) (ProvidesSpec.spec b ctx)

end Silmaril.X86.CPUID.Specs
