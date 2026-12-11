module

public import Silmaril.Logic.Lem.Recursion.Clauses.Defs
public import Silmaril.Logic.Lem.Recursion.Spine.Targets
import Silmaril.Proofs.Logic.Lem.Recursion.Clauses.Group

/-! # Unique simultaneous solution and target equations -/

public section
namespace Silmaril.Logic.Lem.Recursion.Clauses
open Core
variable {F : Fragment} {n : Nat} {a b g : Ty n} {I : TypeModel} (e : Group F a b g)

theorem Group.valid_iff (N : Model (F.sum (Spine.decl (fn a b)))) :
    e.arms.Valid N ↔ ∀ δ, e.Equations (N.reduct Hom.left) δ (N _ (.inr .fresh) δ)
      (e.peer.value (N.reduct Hom.left) δ) :=
  Proofs.valid_iff e N

theorem Group.implements (q : Spine.Compiled e.arms) (D : Hom Data.fragment F) (L : Hom Lists.fragment F) :
    e.Implements D L (q.body D L) :=
  Proofs.implements e q D L

/-- The independent member is a closed definition. The target equations
for the list function substitute that definition for the peer. -/
theorem Group.targets_iff (L : Hom Lists.fragment F) (N : Model (F.sum (Spine.decl (fn a b))))
    (std : N.reduct (L.comp Hom.left) = Lists.model) :
    e.arms.Targets L N ↔ ∀ δ, e.Equations (N.reduct Hom.left) δ (N _ (.inr .fresh) δ)
      (e.peer.value (N.reduct Hom.left) δ) :=
  (e.arms.targets_iff L N std).trans (e.valid_iff N)

theorem Position.every {α} (p : Position) (flip : Bool) {P : α → Prop} {z h c : α}
    (hz : P z) (hh : P h) (hc : P c) : ∀ x ∈ p.arrange flip z h c, P x := by
  cases p <;> cases flip <;> simp [Position.arrange, hz, hh, hc]

/-- With disjoint constructor rows, scanning the literal ordering
selects precisely the applicable row, even with an interleaved peer. -/
theorem Position.scan {α β} (p : Position) (flip : Bool) (z h c : α) (test : α → Option β)
    (other : test h = none) (disjoint : test z = none ∨ test c = none) :
    (p.arrange flip z h c).findSome? test = (test z <|> test c) := by
  cases p <;> cases flip <;> rcases disjoint with hz | hc <;>
    simp [Position.arrange, List.findSome?, *] <;> split <;> simp_all

end Silmaril.Logic.Lem.Recursion.Clauses
