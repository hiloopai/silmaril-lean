module

public import Silmaril.Logic.Lem.Reconstruction.Language.Groups.Rigid.Modes

public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Groups.Relations.Rigid.Proofs
open Core Elaboration
variable {g : Store} {s : Scope} {ms : List Surface.Relation} {rs : List Surface.Rule}
  {h : Relations g s ms rs}

private theorem lookup (m : Modes h) (q : Position ms) (ps : List (Position ms))
    (hp : q ∈ ps) (hd : (ps.map Position.name).Nodup) (ns : List Numeric.Class.Note) :
    (Numeric.Class.signatures ((ps.map fun p => .signature (s.key p.name) (m.profile p)) ++ ns)).lookup
      (s.key q.name) = some (m.profile q) := by
  induction ps with
  | nil => contradiction
  | cons x ps ih =>
    have ⟨ne, rest⟩ := List.nodup_cons.mp hd
    rcases List.mem_cons.mp hp with rfl | hp
    · simp [Numeric.Class.signatures]
    · have diff : s.key q.name ≠ s.key x.name := by
        intro e
        have eq : q.name = x.name := by simpa [Scope.key] using e
        exact ne (eq ▸ List.mem_map.mpr ⟨q, hp, rfl⟩)
      simpa [Numeric.Class.signatures, List.lookup, diff, beq_eq_false_iff_ne.mpr diff] using ih hp rest

theorem mem (p : Position ms) : p ∈ positions ms :=
  List.mem_flatMap.mpr ⟨p.1, List.mem_finRange _, List.mem_map.mpr ⟨p.2, List.mem_finRange _, rfl⟩⟩

theorem seen (m : Modes h) (p : Position ms) :
    (Numeric.Class.signatures m.publish.numeric).lookup (s.key p.name) = some (m.profile p) :=
  lookup m p _ (mem p) (List.nodup_append.mp m.distinct).2.1 _

end Silmaril.Logic.Lem.Reconstruction.Language.Groups.Relations.Rigid.Proofs
