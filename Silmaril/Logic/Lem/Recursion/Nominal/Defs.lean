module

public import Silmaril.Logic.Lem.Datatype.Induction.Thms
public import Silmaril.Logic.Lem.Datatype.Model.Thms

/-! # Recursive calls on members of a nominal datatype group -/

@[expose] public section

namespace Silmaril.Logic.Lem.Recursion.Nominal

open Core

variable {H : Datatype.Header} {G : Datatype.Group H} {I : TypeModel}
  (h : G.Realizes I) (ν : Datatype.Sizes H.lengths) (δ : TyEnv H.params)

/-- A value of any sort in the family at one size and type assignment. -/
abbrev Node := Σ i, Val δ (H.self ν i)

/-- Only recursive positions count. An old field can have the same
carrier as a member without providing evidence of descent. -/
def Occurs (child : Node (I := I) ν δ) : (a : Datatype.Field H) → Val δ (a.type ν) → Prop
  | .atom _, _ => False
  | .member i, x => child = ⟨i, x⟩
  | .prod a b, p => Occurs child a p.1 ∨ Occurs child b p.2
  | .list a, xs => ∃ x ∈ (show List _ from xs), Occurs child a x

/-- Inspect only the fields of the actual constructor. -/
def Child (child parent : Node (I := I) ν δ) : Prop :=
  let payload := h.out ν δ parent.1 parent.2
  ∃ j, Occurs ν δ child (G.field parent.1 payload.1 j) (payload.2 j)

theorem child_make (child : Node (I := I) ν δ) (i : H.Index) (c : G.Tag i)
    (xs : Curried.Args δ (G.args ν i c)) :
    Child h ν δ child ⟨i, h.make ν δ i c xs⟩ ↔ ∃ j, Occurs ν δ child (G.field i c j) (xs j) := by
  unfold Child
  rw [h.out_make]

/-- The selector outside its tag has no structural law. -/
theorem child_select (i : H.Index) (c : G.Tag i) (x : Val δ (H.self ν i))
    (hit : h.test ν δ i c x = true) (j : G.Slot i c) (child : Node (I := I) ν δ)
    (sub : Occurs ν δ child (G.field i c j) (h.select ν δ i c x j)) :
    Child h ν δ child ⟨i, x⟩ := by
  rw [← h.make_select ν δ i c x hit, child_make]
  exact ⟨j, sub⟩

end Silmaril.Logic.Lem.Recursion.Nominal
