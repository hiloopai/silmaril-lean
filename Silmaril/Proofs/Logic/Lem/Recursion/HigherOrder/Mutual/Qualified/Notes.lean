module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Source

namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Proofs
open Core Classes.Adapter
open Elaboration (World Scope)

variable {k : Nat} (key : Fin k → Elaboration.Key) (qual : Fin k → Classes.Qualified)

private theorem replay (xs : List (Fin k)) (v : Inventory) :
    ((xs.map fun i => Note.definition (key i) (qual i)).foldr (fun n info => info.add n) v).context =
      { v.context with qualified := xs.map (fun i => (key i, qual i)) ++ v.context.qualified } := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    exact congrArg (fun c : Context => { c with qualified := (key j, qual j) :: c.qualified }) ih

private theorem found (xs : List (Fin k)) (ys : List (Elaboration.Key × Classes.Qualified)) (i : Fin k)
    (h : xs.find? (fun j => key j == key i) = some i) :
    (xs.map (fun j => (key j, qual j)) ++ ys).lookup (key i) = some (qual i) := by
  induction xs with
  | nil => cases h
  | cons j xs ih =>
    by_cases e : key j = key i
    · have eq : j = i := by simpa [e] using h
      simp [eq]
    · have : (key i == key j) = false := beq_eq_false_iff_ne.mpr (Ne.symm e)
      simpa [List.lookup_cons, this] using ih (by simpa [e] using h)

public theorem exposes {s : Scope} {xs : List String} {ns : List Note}
    (spec : Fin xs.length → Classes.Qualified) (i : Fin xs.length)
    (slot : Recursion.Source.index s xs (s.key (xs.get i)) = some i)
    (hm : ((inventory ns s.visible).context.methods.lookup (s.key (xs.get i))).isNone)
    (ha : ((inventory ns s.visible).context.replacements.lookup (s.key (xs.get i))).isNone)
    (v : World) (c : v.frag.Const (spec i).lower)
    (hc : v.lookup (s.key (xs.get i)) = some ⟨_, c⟩) :
    let notes := List.ofFn fun j => Note.definition (s.key (xs.get j)) (spec j)
    Exposes v (inventory (notes ++ ns) s.visible).context (s.key (xs.get i)) ⟨_, .qualified (spec i) c⟩ := by
  let old := inventory ns s.visible
  let all := (List.finRange xs.length).map fun j => (s.key (xs.get j), spec j)
  let ctx := { old.context with qualified := all ++ old.context.qualified }
  have context : (inventory (List.ofFn (fun j => Note.definition (s.key (xs.get j)) (spec j)) ++ ns)
      s.visible).context = ctx := by
    rw [inventory, List.foldr_append, List.ofFn_eq_map]
    exact replay (fun j => s.key (xs.get j)) spec _ old
  dsimp only
  rw [context]
  refine .qualified (ctx := ctx) _ c (Option.isNone_iff_eq_none.mp hm)
    (found (fun j => s.key (xs.get j)) spec _ old.context.qualified i slot) ?_
  unfold Context.preferred
  erw [Option.isNone_iff_eq_none.mp ha]
  exact hc

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Proofs
