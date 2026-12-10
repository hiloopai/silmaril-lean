module

public import Silmaril.Logic.Lem.Elaboration.Shape.Result
import Silmaril.Proofs.Logic.Lem.Elaboration.Shape.Lookup

/-! # Exact lookup and shadowing of source type keys -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration
open Core (Ty Ctx)
variable {n d : Nat} {Γ : Ctx n d}

theorem Shape.recover_iff {a : Ty n} (x : TupleShape.Key a) :
    Shape.recover a = some x ↔ TupleShape.clear a := by
  by_cases h : TupleShape.clear a
  · simp [Shape.recover, h, x.eq_of_clear h]
  · simp [Shape.recover, h]

theorem Shape.Locals.push_zero (δ : Shape.Locals Γ) (a : Ty n) (x : Option (TupleShape.Key a)) :
    δ.push a x 0 = x := rfl

theorem Shape.Locals.push_succ (δ : Shape.Locals Γ) (a : Ty n) (x : Option (TupleShape.Key a)) (i : Fin d) :
    δ.push a x i.succ = δ i := rfl

theorem Shape.Binding.at?_iff (b : Shape.Binding) (s : Core.Scheme) (x : Shape.Scheme s) :
    b.at? s = some x ↔ b = ⟨s, x⟩ :=
  Shape.Proofs.at_iff b s x

/-- This equality includes the order of all type parameter indices and
the key itself. It cannot hold merely by equality after lowering. -/
theorem Namespace.schemeKey_iff (ns : Namespace) (k : Key) (s : Core.Scheme) (x : Shape.Scheme s) :
    ns.schemeKey k s = some x ↔ ns.schemeSlot k = some (some ⟨s, x⟩) :=
  Shape.Proofs.key_iff ns k s x

theorem Namespace.overlay_slot (before incoming : Namespace) (k : Key) (b : Option Shape.Binding)
    (h : incoming.symbols.schemeKeys.lookup k = some b) :
    (before.overlay incoming).schemeSlot k = some b := by
  simp [overlay, schemeSlot, List.lookup_append, h]

theorem Scope.specify_promisedKey (s : Scope) (x : String) (a : Option String) (sig : Signature)
    (t : Option Surface.Ty) (b : Option Shape.Binding) :
    (s.specify x a sig t b).promisedKey x = b :=
  Shape.Proofs.specified s x a sig t b

/-- Only the pending local promise can supply evidence at an ordinary
definition. A fresh binding masks any earlier key even in imports. -/
theorem Scope.bind_slot (s : Scope) (x : String) :
    (s.bind x).exports.schemeSlot (s.key x) = some (s.promisedKey x) ∧
    (s.bind x).visible.schemeSlot (s.key x) = some (s.promisedKey x) := by
  simp [bind, publish, Namespace.overlay, Namespace.schemeSlot, Namespace.symbols]

end Silmaril.Logic.Lem.Elaboration
