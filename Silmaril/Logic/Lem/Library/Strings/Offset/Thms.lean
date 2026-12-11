module

public import Silmaril.Logic.Lem.Library.Strings.Offset.Defs
import Silmaril.Proofs.Logic.Lem.Library.Strings.Offset
import Silmaril.Proofs.Logic.Lem.Library.Strings.OffsetLink

/-! # Byte offsets and the agreement domains of the two prover printers -/

public section
namespace Silmaril.Logic.Lem.Library.Strings.Offset
open Core Recursion.Spine Lists
attribute [local irreducible] Index.project Index.origin Index.linked checked symbol

variable (isa : Bool)

/-- Both Standard links succeed after `Index.imports_ok`. The returned
world and registry are those used to read the checked string symbol. -/
theorem linked_ok : ∃ (q : Compiled (Index.arms isa))
    (ok : (Elaboration.linkAfter (Index.project isa).prepared.hooks (Index.project isa).development Index.files.val).toOption.isSome),
    let d := Index.files.resume (Index.project isa) ok
    Standard.linkAfter (Index.project isa) _ = .ok d ∧
    ∃ k : (Elaboration.linkAfter d.prepared.hooks d.development files.val).toOption.isSome,
      let e := files.resume d k
      Standard.linkAfter d _ = .ok e ∧
        e.development.world = (checked isa (Index.body isa q)).val.world ∧
        e.development.exports = (checked isa (Index.body isa q)).val.exports :=
  Proofs.linked_ok isa

/-- The string definition only specializes the imported nth at char. -/
theorem specialized (b : Index.IndexBody isa) : nth isa b = Index.nth isa b byte :=
  Proofs.specialized isa b

variable (q : Compiled (Index.arms isa))

/-- The selected failwith model returns the point of the character carrier. -/
theorem nth_eq : nth isa (Index.body isa q) = Extra.nth (0 : UInt8) :=
  Proofs.nth_eq isa q

/-- Canonical lookup and assignment equation for the two typed observation theorems. -/
theorem realized :
    (spec (Index.types isa)).Realized (checked isa (Index.body isa q)).val.world.frame :=
  Proofs.realized isa q

variable (s : List UInt8) (n : Nat)

theorem in_bounds (h : n < s.length) : nth isa (Index.body isa q) s n = s[n] := by
  rw [nth_eq]
  exact Extra.nth_eq _ _ _ h

theorem out_of_bounds (h : s.length ≤ n) : nth isa (Index.body isa q) s n = 0 := by
  rw [specialized]
  exact Index.out_of_bounds isa q byte s n h

/-- HOL4 SUB (s,n) is EL n s. Its out-of-range value depends on HD []. -/
theorem hol4_iff (hd : List UInt8 → UInt8) (cons : ∀ x xs, hd (x :: xs) = x) :
    nth isa (Index.body isa q) s n = Extra.el hd n s ↔ n < s.length ∨ hd [] = 0 := by
  rw [specialized]
  exact Index.hol4_iff isa q byte s n hd cons

/-- List.nth can leave different bytes unspecified at different residual offsets. -/
theorem isabelle_iff (g : List UInt8 → Nat → UInt8)
    (zero : ∀ x xs, g (x :: xs) 0 = x) (succ : ∀ x xs i, g (x :: xs) (i+1) = g xs i) :
    nth isa (Index.body isa q) s n = g s n ↔ n < s.length ∨ g [] (n - s.length) = 0 := by
  rw [specialized]
  exact Index.isabelle_iff isa q byte s n g zero succ

-- Last byte of the UTF-8 encoding of U+00E9. The first invalid offset
-- distinguishes the linked point from another permitted completion.
example : nth isa (Index.body isa q) [195, 169] 1 = 169 := by rw [nth_eq]; rfl

example : nth isa (Index.body isa q) [195, 169] 2 ≠ Extra.el (Extra.head 255) 2 [195, 169] := by
  rw [nth_eq]
  decide

end Silmaril.Logic.Lem.Library.Strings.Offset
