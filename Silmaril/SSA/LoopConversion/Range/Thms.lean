module

public import Silmaril.SSA.LoopConversion.Range.Defs
public import Silmaril.SSA.LoopConversion.Flush.Thms
import Silmaril.Proofs.SSA.LoopConversion.Range

/-! The many-outcome forward rule applied to a family of heap writes. -/

public section
namespace SSA.Designated.SC.Std.PrivateStore
open _root_.SSA.Ref _root_.SSA.Std _root_.SSA.Designated.Ref
open Nom SepAlg LoopConversion
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {M : LTyR (thr A).parts [] loc}

/-- Own the cell. Even an old value containing a name may be overwritten. -/
theorem putUpTo_total (hm : HasCell M) (n : ℕ) : CValidLabT numeric (putUpTo n) M :=
  (RangeProofs.properties hm n).1

theorem putUpTo_private (n : ℕ) : Labels.Private (putUpTo (A := A) n) :=
  (RangeProofs.properties (M := holds (A := A) 0) (fun _ _ _ h => Heap.mem_dom_of_eq_some h) n).2.1

/-- The rule applies to arbitrary valid rounds, with just the order
of the rounds using the whole choice. -/
theorem putUpTo_backup (hm : HasCell M) (n : ℕ) :
    Labels.ForwardBackup (PoolOrders.SC.Std.poolEq A) M numeric (putUpTo n) :=
  (RangeProofs.properties hm n).2.2

/-- Each possible final heap differs from the input only at the indicated
cell. The returned address stays the same. -/
theorem putUpTo_exits (n : ℕ) (γ : (model A).env []) (l y : A) (w v : Heap A) (own : l ∈ w.dom) :
    (model A).Mt.Exits (Labels.base (putUpTo n) γ l) w ∅ y v ↔
      y = l ∧ ∃ i ≤ n, v = w.set l (.num i) :=
  RangeProofs.exits n γ l y w v own

/-- Positive bounds violate the one-outcome premise at every owned cell. -/
theorem putUpTo_one_iff (n : ℕ) (γ : (model A).env []) (l : A) (w : Heap A) (own : l ∈ w.dom) :
    (model A).Mt.OneOut (Labels.base (putUpTo n) γ l) w ↔ n = 0 :=
  RangeProofs.one_iff n γ l w own

end SSA.Designated.SC.Std.PrivateStore
