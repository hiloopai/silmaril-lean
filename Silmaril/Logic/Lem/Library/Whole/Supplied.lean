module

public import Silmaril.Logic.Lem.Library.Whole.Defs
public import Silmaril.Logic.Lem.CrossTarget.Scheduled.Supplied.Thms
public import Silmaril.Logic.Lem.Recursion.Unfold.Written.Inputs.Read

/-! # Reading original libraries at their selected policies -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Whole
open Elaboration Reconstruction.Whole
open CrossTarget.Scheduled (SpecPolicy)
open Indreln.Source.Comparison (Setup)
open Recursion.Unfold.Written (Governed)

-- Keep policy indices opaque to the dependent pattern matcher.
section
attribute [local irreducible] Standard.Prepared.rules Collections.Ordered.policy

/-- Identify the containing rules without rebuilding the source history,
changing its hooks or guessing a value for the HOL4 operation. -/
inductive Supplied : {t : Surface.Target} → Standard.Prepared t → Rules → Type 2 where
  | standard {t} (p : Standard.Prepared t) : Supplied p p.rules
  | ordered (p : Standard.Prepared .hol) (arb : Collections.Ordered.Arbitrary) :
      Supplied p (Collections.Ordered.policy p arb)
  | unfoldr {t} (p : Standard.Prepared t) : Supplied p ((Lists.Unfoldr.rules t).union p.rules (by rfl'))
  | overOrdered (p : Standard.Prepared .hol) (arb : Collections.Ordered.Arbitrary) :
      Supplied p ((Lists.Unfoldr.rules .hol).union (Collections.Ordered.policy p arb) (by rfl'))

end

namespace Supplied
variable {t : Surface.Target} {p : Standard.Prepared t} {r : Rules}

theorem allocations : Supplied p r → Supplement.PreservesAllocations p.rules r
  | .standard p => .refl p.rules
  | .ordered p arb => Supplement.ordered p arb
  | .unfoldr p => Supplement.unfoldr p.rules
  | .overOrdered p arb => (Supplement.ordered p arb).trans (Supplement.unfoldr _)

theorem specs : Supplied p r → SpecPolicy p r
  | .standard p => SpecPolicy.standard p
  | .ordered p arb => SpecPolicy.ordered p arb
  | .unfoldr p => SpecPolicy.unfoldr (SpecPolicy.standard p) rfl
  | .overOrdered p arb => SpecPolicy.unfoldr (SpecPolicy.ordered p arb) rfl

theorem governs : Supplied p r → Governed r
  | .standard p => .standard p
  | .ordered p arb => .ordered p arb
  | .unfoldr p => (Governed.standard p).unfoldr
  | .overOrdered p arb => (Governed.ordered p arb).unfoldr

attribute [local irreducible] Standard.Prepared.rules Collections.Ordered.policy

/-- Carry the actual ordered operation into a containing policy,
through Unfoldr when both supplements are present. -/
def withOrderedOver {q : Rules} : Supplied p r → Component r q p.types →
    Bundle (some q) p.types → Bundle (some q) p.types
  | .standard _ => fun _ => id
  | .unfoldr _ => fun _ => id
  | .ordered p arb => fun inc b => b.union (Collections.Installation.ordered p arb inc)
  | .overOrdered p arb => fun inc b =>
      let h := Component.right (a := Lists.Unfoldr.rules .hol) (b := Collections.Ordered.policy p arb)
        (D := p.types) (by rfl')
      b.union (Collections.Installation.ordered p arb (h.trans inc))

def withOrdered (a : Supplied p r) : Bundle (some r) p.types → Bundle (some r) p.types :=
  a.withOrderedOver (.refl r)

def extra (a : Supplied p r) : Bundle (some r) p.types :=
  a.withOrdered (Recursion.Unfold.Written.Inputs.bundle r p.types a.governs)

/-- Limit new matches to recursive groups and the fully qualified
HOL4 specification. A spelling on its own confers no authority. -/
def candidate (t : Surface.Target) (s : Scope) : Surface.DeclNode → Bool
  | .value (.recursive ..) => true
  | .spec x none _ => t == .hol && s.key x.val == Collections.Op.ordered.slot.key
  | _ => false

variable (c : Setup t) (a : Supplied c.prepared c.rules)

/-- Prefer the pinned recursion input law at a recursive group.
Retain every alternative of the original component. -/
def bundle (fuel := 256) : Bundle (some c.rules) c.prepared.types :=
  let ops := a.extra
  let targeted := { ops with
    install := fun {_ s d _} hr hd i => if candidate t s d.val then ops.install hr hd i else none }
  targeted.union (Whole.bundle c a.allocations (preservesDescription a.specs) fuel)

theorem install_iff (fuel : Nat) {w s d pub} (hr : w.rules = some c.rules) (hd : w.types = c.prepared.types)
    (i : CheckedInstallation w s d pub) :
    ((bundle c a fuel).install hr hd i).isSome ↔
      (candidate t s d.val ∧ (a.extra.install hr hd i).isSome) ∨
      ((Whole.bundle c a.allocations (preservesDescription a.specs) fuel).install hr hd i).isSome := by
  unfold bundle
  rw [Bundle.union_isSome]
  cases h : candidate t s d.val <;> simp [h]

def reader (fuel := 256) :=
  (bundle c a fuel).readerWith c.prepared c.incl fuel c.hooks

end Supplied
end Silmaril.Logic.Lem.Library.Whole
