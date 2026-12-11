module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Sums.Thms
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Branches.Defs

/-! # Closed constructor equations for a specialized native Either comparator -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Sums
open Core
open scoped Core
open Comparison (comp)

variable {F : Fragment} {a b c d : Ty 0}

/-- A ground occurrence, retaining all its type arguments. -/
structure Slot (F : Fragment) (a : Ty 0) where
  ref : Ref F 0
  typed : ref.type = a

def Slot.term {n} {Γ : Ctx 0 n} (x : Slot F a) : Term F Γ a :=
  x.typed ▸ .global x.ref

def Slot.value {D : TypeModel} (x : Slot F a) (K : @Model D F) : @Val _ D Fin.elim0 a :=
  x.typed ▸ x.ref.eval K Fin.elim0

abbrev method (a b c d : Ty 0) :=
  Ty.arr (comp a b) (.arr (comp c d) (comp (sumType a c) (sumType b d)))

structure Profile (F : Fragment) (a b c d : Ty 0) where
  cmp : Slot F (method a b c d)
  left₁ : Slot F (.arr a (sumType a c))
  right₁ : Slot F (.arr c (sumType a c))
  left₂ : Slot F (.arr b (sumType b d))
  right₂ : Slot F (.arr d (sumType b d))
  lt : Slot F Comparison.ord
  gt : Slot F Comparison.ord

namespace Profile
variable (P : Profile F a b c d)

def base := [P.left₁.ref, P.right₁.ref, P.left₂.ref, P.right₂.ref, P.lt.ref, P.gt.ref]

/-- Abstract both dictionaries and both payloads, including unused arguments. -/
def branches : List (Branch F) :=
  let row := fun (x y : Ty 0) => Ty.arr (comp a b) (.arr (comp c d) (comp x y))
  [⟨row a b, .lam (.lam (.lam (.lam (lem_app% P.cmp.term
       [.var 3, .var 2, .app P.left₁.term (.var 1), .app P.left₂.term (.var 0)])))),
       .lam (.lam (.lam (.lam (lem_app% (.var 3) [.var 1, .var 0]))))⟩,
   ⟨row c d, .lam (.lam (.lam (.lam (lem_app% P.cmp.term
       [.var 3, .var 2, .app P.right₁.term (.var 1), .app P.right₂.term (.var 0)])))),
       .lam (.lam (.lam (.lam (lem_app% (.var 2) [.var 1, .var 0]))))⟩,
   ⟨row a d, .lam (.lam (.lam (.lam (lem_app% P.cmp.term
       [.var 3, .var 2, .app P.left₁.term (.var 1), .app P.right₂.term (.var 0)])))),
       .lam (.lam (.lam (.lam P.lt.term)))⟩,
   ⟨row c b, .lam (.lam (.lam (.lam (lem_app% P.cmp.term
       [.var 3, .var 2, .app P.right₁.term (.var 1), .app P.left₂.term (.var 0)])))),
       .lam (.lam (.lam (.lam P.gt.term)))⟩]

variable {w : Elaboration.World} (L : Inputs w) (K : @Model w.types F)

/-- Sources of the injections and order tokens are the published constructors. -/
structure Coordinates : Prop where
  l₁ : P.left₁.value K = fun x => packAt L a c (.inl x)
  r₁ : P.right₁.value K = fun x => packAt L a c (.inr x)
  l₂ : P.left₂.value K = fun x => packAt L b d (.inl x)
  r₂ : P.right₂.value K = fun x => packAt L b d (.inr x)
  lt : P.lt.value K = @Term.value _ w.types _ _ w.runtime (Order.tag L.order .lt) Fin.elim0
  gt : P.gt.value K = @Term.value _ w.types _ _ w.runtime (Order.tag L.order .gt) Fin.elim0

/-- Specialize the actual principal references. The second parameter of
Left and the first of Right are retained even though they carry no payload. -/
def source (z : Saved L) (a b c d : Ty 0) : Profile w.frag a b c d where
  cmp := ⟨⟨sig, z.sym, args₄ a b c d⟩, rfl⟩
  left₁ := ⟨⟨_, L.left.val, args₂ a c⟩, rfl⟩
  right₁ := ⟨⟨_, L.right.val, args₂ a c⟩, rfl⟩
  left₂ := ⟨⟨_, L.left.val, args₂ b d⟩, rfl⟩
  right₂ := ⟨⟨_, L.right.val, args₂ b d⟩, rfl⟩
  lt := ⟨⟨_, (L.order.ctor .lt).val, fun _ => .bool⟩, rfl⟩
  gt := ⟨⟨_, (L.order.ctor .gt).val, fun _ => .bool⟩, rfl⟩

end Profile
end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Sums
