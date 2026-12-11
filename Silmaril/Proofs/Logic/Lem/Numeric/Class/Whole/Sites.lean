module

public import Silmaril.Logic.Lem.Numeric.Class.Instance
public import Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Sites
import Mathlib.Data.List.Nodup

public section
namespace Silmaril.Logic.Lem.Numeric.Class.Whole.Factory.Proofs
open Elaboration (bindingRhs)
open Reconstruction.Whole (operands bodies)
open Classes.Reconstruction.Declarations (Index Binding definitions)

private theorem position {ns ds es} (h : Classes.Source.MethodsIn ns ds es) {b : Binding} {i : Nat} {x e}
    (atIndex : ds[i]? = some (.plain .all b)) (rhs : bindingRhs b = some (x, e)) :
    (ds.flatMap bodies)[i]? = some b.body ∧ (x.val, e) ∈ es := by
  induction h generalizing i with
  | nil => simp at atIndex
  | cons _ bind _ ih =>
    cases i with
    | zero => cases Option.some.inj atIndex; cases Option.some.inj (bind.symm.trans rhs); exact ⟨rfl, .head _⟩
    | succ i => obtain ⟨eq, mem⟩ := ih atIndex; exact ⟨eq, .tail _ mem⟩

theorem original {s a notes d} (h : InstanceIn s notes d.val a) (i : Index d) {b : Binding} {x e}
    (atIndex : (definitions d.val)[i.val]? = some (.plain .all b)) (rhs : bindingRhs b = some (x, e))
    (j : a.cls.Index) (named : x.val = (a.cls.method j).name.val) :
    (operands d.val).get i = b.body ∧ e = a.bodies j := by
  cases d; cases h with
  | @mk _ _ _ c _ es bs _ _ _ _ _ hs nd perm get =>
    obtain ⟨eq, mem⟩ := position hs atIndex rhs
    obtain ⟨l, r, split, _⟩ := List.lookup_eq_some_iff.mp (get j)
    have other : ((c.method j).name.val, bs j) ∈ es := by rw [split]; simp
    exact ⟨Option.some.inj ((List.getElem?_eq_getElem i.isLt).symm.trans eq),
      congrArg Prod.snd (List.inj_on_of_nodup_map (perm.nodup_iff.mpr nd) mem other named)⟩

end Silmaril.Logic.Lem.Numeric.Class.Whole.Factory.Proofs
