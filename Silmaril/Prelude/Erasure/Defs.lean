module

public import Init.Data.Erased

/-!
# Executable erasure

`eraseTo (E := E) a` uses an explicit target. `erase a` chooses a target from the
source alone. Import `Silmaril.Prelude.Erasure.Thms` for logical equivalences.
-/

@[expose] public section

namespace Silmaril

universe u v

/-- An opt-in assertion that values of `E` carry no runtime payload. Lean's kernel
doesn't model compiler layout. This empty marker can be constructed for any `E`,
so each instance requires a representation audit. It has no effect on compilation
and allows dummy slots in enclosing data structures.
Neither `Subsingleton E` nor an equivalence to an erased carrier justifies an instance. -/
class IsErased (E : Sort u) : Prop

instance {p : Prop} : IsErased p := ⟨⟩

/-- Core's `Erased α` stores a predicate and a proof that it names a single value.
Compiled code can use a dummy in its place even when `α` has many distinct values. -/
instance {α : Sort u} : IsErased (Erased α) := ⟨⟩

/-- An admissible erasure. Both carriers are inputs to instance search. Instance
authors supply a computable forward map and witness its two-sided inverse in `Prop`.
Use `Erasure.isErased α` to obtain the target marker without asking search to guess
the source. -/
class Erasure (α : Sort u) (E : Sort v) where
  isErased : IsErased E
  eraseTo : α → E
  inverse_exists : ∃ g : E → α, (∀ a, g (eraseTo a) = a) ∧ (∀ e, eraseTo (g e) = e)

export Erasure (eraseTo)

instance Erasure.identity {α : Sort u} [IsErased α] : Erasure α α where
  isErased := inferInstance
  eraseTo := id
  inverse_exists := ⟨id, fun _ => rfl, fun _ => rfl⟩

/-- Wrapping is admissible even when `α` is already erased. -/
instance Erasure.wrap {α : Sort u} : Erasure α (Erased α) where
  isErased := inferInstance
  eraseTo := Erased.mk
  inverse_exists := ⟨Erased.out, Erased.out_mk, Erased.mk_out⟩

/-- The preferred carrier is a projection, so an expected result type cannot
select the fallback. With the instances below, search tries identity first.
The fallback for `Type u` requires no proof that `IsErased α` is false.
Propositions use identity. For an abstract `Sort u`, wrapping can change the
universe, so only the explicit relation offers unconditional wrapping.

Search happens at elaboration. A generic definition over `α : Type u` with no
instance parameter fixes the fallback even if later specialized to an erased
type. Take `[PreferredErasure α]` to let the caller choose. -/
class PreferredErasure (α : Sort u) where
  ErasureOf : Sort u
  erasure : Erasure α ErasureOf

export PreferredErasure (ErasureOf)

-- Let instance lookup for consumers of `erase a` see the selected carrier.
attribute [reducible] PreferredErasure.ErasureOf
attribute [instance_reducible, instance] PreferredErasure.erasure

instance PreferredErasure.identity {α : Sort u} [IsErased α] : PreferredErasure α :=
  ⟨α, Erasure.identity⟩

instance (priority := low) PreferredErasure.wrap {α : Type u} : PreferredErasure α :=
  ⟨Erased α, Erasure.wrap⟩

/-- The projection retains the source so search needn't guess one from the target. -/
instance {α : Sort u} [p : PreferredErasure α] : IsErased (ErasureOf α) :=
  p.erasure.isErased

/-- Apply the map stored with the preferred carrier. -/
@[inline] def erase {α : Sort u} [p : PreferredErasure α] (a : α) : ErasureOf α :=
  p.erasure.eraseTo a

end Silmaril
