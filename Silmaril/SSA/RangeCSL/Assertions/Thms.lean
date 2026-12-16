module

public import Silmaril.SSA.RangeCSL.Assertions.Defs

public section

namespace Silmaril.SSA.RangeCSL

open _root_.SSA Ref SepAlg
open scoped ProdAlg

variable {V A : Type} [DecidableEq A] [Infinite A] {S : Sig}
  {I : Model A S (Heap V)} {Γ : Ctx S} (T : ThrModel I)

theorem assertion_star (P Q : Set (Heap V)) :
    assertion (Γ := Γ) T (star P Q) = (assertion T P).star (assertion T Q) :=
  Assn.ext fun _ => liftS_star P Q

theorem bytes_split (q : Share) (d n m : Nat) (v : Nat → V) :
    bytes (Γ := Γ) T q d (n+m) v = (bytes T q d n v).star (bytes T q (d+n) m v) := by
  unfold bytes
  rw [split, assertion_star]

theorem bytes_share (a b c : Share) (e : c.val = a.val + b.val) (d n : Nat) (v : Nat → V) :
    bytes (Γ := Γ) T c d n v = (bytes T a d n v).star (bytes T b d n v) := by
  unfold bytes
  rw [share_split a b c e, assertion_star]

theorem bytes_points (q : Share) (d n : Nat) (v : Nat → V) :
    assertion (Γ := Γ) T (points q d v n) = bytes T q d n v := by
  rw [points_eq]
  rfl

end Silmaril.SSA.RangeCSL
