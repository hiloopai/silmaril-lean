module

public import Silmaril.Logic.Lem.Reconstruction.Language.Groups.Rigid.Checkers

public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Groups.Relations.Rigid.Proofs
open Core Elaboration
variable {g : Store} {s : Scope} {ms : List Surface.Relation} {rs : List Surface.Rule}
  {h : Relations g s ms rs}

private theorem lookup {α β} (name : α → String) (f : α → β) {q : α} {ps : List α}
    (hp : q ∈ ps) (hd : (ps.map name).Nodup) (ns : List (Key × β)) :
    ((ps.map fun p => (s.key (name p), f p)) ++ ns).lookup (s.key (name q)) = some (f q) := by
  induction ps with
  | nil => contradiction
  | cons x ps ih =>
    have ⟨ne, rest⟩ := List.nodup_cons.mp hd
    rcases List.mem_cons.mp hp with rfl | hp
    · simp
    · have diff : s.key (name q) ≠ s.key (name x) := by
        intro e
        have eq : name q = name x := by simpa [Scope.key] using e
        exact ne (eq ▸ List.mem_map.mpr ⟨q, hp, rfl⟩)
      simpa [List.lookup, diff, beq_eq_false_iff_ne.mpr diff] using ih hp rest

private theorem indexed {α} (name : α → String) (f : α → Numeric.Class.Qualified) {q : α} {ps : List α}
    (hp : q ∈ ps) (hd : (ps.map name).Nodup) (ns : List Numeric.Class.Note) :
    (Numeric.Class.signatures ((ps.map fun p => .signature (s.key (name p)) (f p)) ++ ns)).lookup
      (s.key (name q)) = some (f q) := by
  unfold Numeric.Class.signatures
  rw [List.filterMap_append, List.filterMap_map]
  change ((ps.filterMap (some ∘ fun p => (s.key (name p), f p))) ++ _).lookup _ = _
  rw [List.filterMap_eq_map]
  exact lookup name f hp hd _

theorem mem (p : Position ms) : p ∈ positions ms :=
  List.mem_flatMap.mpr ⟨p.1, List.mem_finRange _, List.mem_map.mpr ⟨p.2, List.mem_finRange _, rfl⟩⟩

theorem seen (m : Modes h) (p : Position ms) :
    (Numeric.Class.signatures m.publish.numeric).lookup (s.key p.name) = some (m.profile p) :=
  indexed _ _ (mem p) (List.nodup_append.mp m.distinct).2.1 _

private theorem named_eq {n} (path : Key) (x : String) :
    (Indreln.Source.Adapter.named path x : Ty 0).subst Fin.elim0 = (Indreln.Source.Adapter.named path x : Ty n) := by
  unfold Indreln.Source.Adapter.named Ty.subst
  congr 1; funext i; exact i.elim0

theorem ctorAt (m : Checkers h) (v : h.header.Index) (k : Fin rs.length) :
    (m.ctor k).subst Fin.elim0 = Checkers.ctorType s ms ((h.shape v m.children).ctor k) := by
  have same := eq_of_heq (Indreln.Generation.Shape.mk.inj (m.stable v)).2
  refine Eq.trans ?_ (congrArg (Checkers.ctorType s ms) (congrFun same k)).symm
  unfold Checkers.ctor Checkers.ctorType
  simp only [Ty.subst_arrows, named_eq]
  congr 1
  funext j
  exact m.fixed k j

theorem checkerSeen (m : Checkers h) (i : Fin ms.length) :
    (Numeric.Class.signatures m.publish.numeric).lookup (s.key (checkerName ms i)) = some (m.profile i) := by
  have nd := (List.nodup_append.mp (List.nodup_append.mp m.distinct).1).2.1
  rw [List.ofFn_eq_map] at nd
  exact indexed _ _ (List.mem_finRange i) nd _

theorem ctorSeen (m : Checkers h) (k : Fin rs.length) : m.publish.known (s.key (ctorName rs k)) ⟨0, m.ctor k⟩ := by
  have nd := (List.nodup_append.mp m.distinct).2.1
  rw [List.ofFn_eq_map] at nd
  exact lookup _ _ (List.mem_finRange k) nd _

end Silmaril.Logic.Lem.Reconstruction.Language.Groups.Relations.Rigid.Proofs
