module

public import Silmaril.Logic.Lem.CrossTarget.Alternatives.Check
public import Silmaril.Logic.Lem.Standard.Thms
import Silmaril.Proofs.Logic.Lem.CrossTarget.Alternatives

/-! # The original excluded terms and the implementations installed at their specifications -/

@[expose] public section
namespace Silmaril.Logic.Lem.CrossTarget
open Elaboration
variable {ss : Sources} {t : Surface.Target}

/-- Recover the exact next declaration and its enclosing module. -/
theorem OtherBody.next {d : Standard.Linked t ss} {k l rhs} (a : OtherBody d k l rhs)
    {path node} (mem : (path, ⟨l, node⟩) ∈ declarations d.source.inputs) :
    a.site.scope.path = path ∧ a.site.scope.remaining[1]? = some ⟨l, node⟩ :=
  Proofs.next a mem

/-- Later installations preserve the rechecked term's interpretation.
This does not identify that term with the backend implementation. -/
theorem OtherBody.stable {d : Standard.Linked t ss} {k l rhs} (a : OtherBody d k l rhs) :
    ∃ e : Extension a.site.before d.development.world, ∀ δ,
      @Core.Term.value _ a.site.before.types _ _ (d.development.world.runtimeAt e.types_eq) (a.checked.term.map e.hom) δ =
      @Core.Term.value _ a.site.before.types _ _ a.site.before.runtime a.checked.term δ := by
  obtain ⟨e⟩ := (fileSpecs_mem _ a.origin).2.2
  exact ⟨e, fun δ => by simp only [Core.Term.value, Core.Term.eval_map, e.runtime_reduct]⟩

open Library.Numbers

def natPower (D : Core.TypeModel) : Op (Rational.types D) := ⟨"Num", "natPow", power .nat, Nat.pow⟩
def intPower (D : Core.TypeModel) : Op (Rational.types D) := ⟨"Num", "intPow", power Library.Scalar.int, Int.pow⟩

variable {d : Standard.Linked t ss} {l : Surface.Span} {rhs : Surface.Expr}

private theorem nat_found (ok : t = .hol ∨ t = .isabelle) :
    d.prepared.numbers.lookup ["Num", "natPow"] = some (natPower d.prepared.types) := by
  rcases ok with rfl | rfl <;> rfl

private theorem int_found (ok : t = .hol ∨ t = .isabelle) :
    d.prepared.numbers.lookup ["Num", "intPow"] = some (intPower d.prepared.types) := by
  rcases ok with rfl | rfl <;> rfl

/-- The unaliased, single-value publication made by the numerical adapter. -/
def SpecSite.primitive (a : SpecSite) (name : String) : Bool :=
  decide (a.alias? = none ∧ a.publication = { values := [name] })

/-- Independently recover the installed interpretation from the actual job. -/
theorem OtherBody.number {k} (a : OtherBody d k l rhs) {e : Op (Rational.types d.prepared.types)}
    (published : a.site.primitive e.name) (found : d.prepared.numbers.lookup k = some e) :
    e.Realized d.development.world.frame := by
  obtain ⟨aliasEq, pub⟩ := of_decide_eq_true published
  have j := (fileSpecs_mem d.development.files a.origin).1
  exact (d.number (by simpa only [SpecSite.job, aliasEq, pub, Op.publication] using j) ((congrArg _ a.owner).trans found)).2

theorem OtherBody.natPow (a : OtherBody d ["Num", "natPow"] l rhs) (ok : t = .hol ∨ t = .isabelle)
    (published : a.site.primitive "natPow") :
    (natPower d.prepared.types).Realized d.development.world.frame := a.number published (nat_found ok)

theorem OtherBody.intPow (a : OtherBody d ["Num", "intPow"] l rhs) (ok : t = .hol ∨ t = .isabelle)
    (published : a.site.primitive "intPow") :
    (intPower d.prepared.types).Realized d.development.world.frame := a.number published (int_found ok)

/-- A check of the key and publication suffices. This inspects neither
the primitive's value nor the alternative's term. -/
def OtherBody.power? {k} (a : OtherBody d k l rhs) (ok : t = .hol ∨ t = .isabelle) :
    Option (PLift ((k = ["Num", "natPow"] ∧ (natPower d.prepared.types).Realized d.development.world.frame) ∨
      (k = ["Num", "intPow"] ∧ (intPower d.prepared.types).Realized d.development.world.frame))) :=
  if h : k = ["Num", "natPow"] ∧ a.site.primitive "natPow" then
    some ⟨.inl ⟨h.1, by cases h.1; exact a.natPow ok h.2⟩⟩
  else if h : k = ["Num", "intPow"] ∧ a.site.primitive "intPow" then
    some ⟨.inr ⟨h.1, by cases h.1; exact a.intPow ok h.2⟩⟩
  else none

namespace Spine.OtherBody
export CrossTarget.OtherBody (next stable number natPow intPow power?)
end Spine.OtherBody

end Silmaril.Logic.Lem.CrossTarget
