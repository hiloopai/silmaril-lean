module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Meaning

namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Proofs
open Core

public theorem lookup {k : Nat} {α : Type} (key : Fin k → Elaboration.Key) (a : Fin k → α)
    (xs : List (Fin k)) (i : Fin k) (h : xs.find? (fun j => key j == key i) = some i) :
    (xs.map fun j => (key j, a j)).lookup (key i) = some (a i) := by
  induction xs with
  | nil => cases h
  | cons j xs ih =>
    by_cases e : key j = key i
    · have eq : j = i := by simpa [e] using h
      simp [eq]
    · have ne := beq_eq_false_iff_ne.mpr (Ne.symm e)
      simpa [List.lookup_cons, ne] using ih (by simpa [e] using h)

public theorem notes {k : Nat} (key : Fin k → Elaboration.Key) (a : Fin k → Numeric.Class.Qualified)
    (xs : List (Fin k)) (i : Fin k) (h : xs.find? (fun j => key j == key i) = some i) (ns : List Numeric.Class.Note) :
    (Numeric.Class.signatures ((xs.map fun j => .signature (key j) (a j)) ++ ns)).lookup (key i) = some (a i) := by
  simp [Numeric.Class.signatures, List.filterMap_append, List.filterMap_map,
    List.lookup_append, lookup key a xs i h]

private theorem transport {k} {h : Header k} {w notes s} (o : Origin h w notes s)
    (V : Hom Numeric.Vector.fragment w.frag) {A B : TypeModel} (hd : A = B)
    (M : @Model A w.frag) (Y : @Model A h.fragment) :
    o.solutions V ⟨B, hd ▸ M⟩ (hd ▸ Y) ↔ o.solutions V ⟨A, M⟩ Y := by cases hd; rfl

public theorem source {k} {h : Header k} {w notes s} (o : Origin h w notes s) {T : TypeModel}
    (hd : w.types = Numeric.Vector.types T)
    (V : Hom Numeric.Vector.fragment w.frag)
    (faithful : @Model.reduct (Numeric.Vector.types T) _ _ V (w.runtimeAt hd) = Numeric.Vector.model T)
    (on : w.rules.isSome) (ys : Forest o hd) (Y : @Model w.types h.fragment) :
    (letI := Numeric.Vector.types T
     ∀ v δ, Equations o hd ys w.runtime v δ (h.tables (hd ▸ Y) v δ)) ↔ o.solutions V ⟨w.types, w.runtime⟩ Y := by
  let _ := Numeric.Vector.types T
  have eq := targets_source_iff o hd ys w.runtime (w.dataLaw on) ⟨V, faithful⟩
    (fun v i => Numeric.Source.Meaning.Varying.runtime_payloads (w := w.frame) v.val v.property (ys i).term) (hd ▸ Y)
  exact eq.symm.trans ((o.targets_iff _ _).trans (transport o V hd w.runtime Y))

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Proofs
