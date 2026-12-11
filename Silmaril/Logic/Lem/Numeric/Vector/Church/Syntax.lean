module

public import Silmaril.Logic.Lem.Numeric.Vector.Church.Inline

/-! # The vector-free fragment of the emitted syntax -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Vector.Church
open Core (Fragment Ctx Term)
variable {n d : Nat} {F G : Fragment}

/-- Examine every nominal type argument. -/
def Plain : Core.Ty n → Prop
  | .param _ | .bool | .nat => True
  | .list a => Plain a
  | .arr a b | .prod a b => Plain a ∧ Plain b
  | .named c _ ts => vectorHead ≠ c ∧ bitHead ≠ c ∧ ∀ i, Plain (ts i)

/-- An arbitrary foreign operator is usable without a carrier bridge
when its actual arguments are unchanged. It may itself be a vector
element, carry numeric slots, or occur at higher order. -/
def Stable : Core.Ty n → Prop
  | .param _ | .bool | .nat => True
  | .list a => Stable a
  | .arr a b | .prod a b => Stable a ∧ Stable b
  | .named c _ ts => if vectorHead = c then ∀ i, Stable (ts i) else ∀ i, Plain (ts i)

/-- Inspect the types written in the term, including global schemes
and all their instances. Free variables use the enclosing context. -/
def SlotFree {d} {Γ : Ctx n d} {a : Core.Ty n} : Term F Γ a → Prop
  | .var _ | .bool _ => True
  | .global r => Plain r.scheme.body ∧ ∀ i, Plain (r.args i)
  | .lam (a := b) t => Plain b ∧ SlotFree t
  | .app t u => SlotFree t ∧ SlotFree u

def Inline.Clean (f : Inline F G) : Prop := ∀ {n} (r : Core.Ref F n), SlotFree (f r)

end Silmaril.Logic.Lem.Numeric.Vector.Church
