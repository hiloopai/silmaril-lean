module

import Silmaril.Cerberus.Bmc.PreexecSmt.Located.Thms
import Silmaril.Cerberus.Bmc.SameLoc.Thms

namespace Silmaril.Cerberus.Bmc.PreexecSmt.Located.Tests

open Cat ConcreteRC11 Preexec PreexecCat SameLoc

-- The two-action fixture of `PreexecSmt.Tests` (a write at ID 41 and a guarded
-- read at ID 92), now with supplied evaluated spans instead of a supplied matrix.
private def p : Preexecution Bool :=
  { initialActions := []
    actions := [⟨41, .pos, fun _ => true, "write"⟩, ⟨92, .pos, id, "read"⟩]
    po := [], asw := [], addr := [], data := [], ctrl := [] }

private def event (i : Vertex p) : ConcreteRC11.Event :=
  if i.val = 0 then ⟨.ordinary 6, .store .na⟩ else ⟨.ordinary 5, .load .na⟩

private def value : BaseWitness.ValueFacts (ids p).length :=
  ⟨fun _ => false, fun _ _ => false, fun _ => true, fun _ => none, fun _ _ => true⟩

private def span (readAt : Int) (i : Vertex p) : Span :=
  if i.val = 0 then ⟨⟨100⟩, ⟨103⟩⟩ else ⟨⟨readAt⟩, ⟨readAt⟩⟩

private def choices : WitnessSmt.Choices (ids p).length :=
  ⟨fun _ => ⟨0, by decide⟩, fun i => i.val + 1⟩

-- The read address 101 lies inside the written span [100, 103]: every pair
-- is located together, so the matrix is the all-true one of `PreexecSmt.Tests`.
private def located : Metadata p := ⟨event, fun _ _ => true, value⟩

private theorem located_ok : metadata event (span 101) value = some located :=
  (metadata_eq_some_iff _ _ _ _).mpr ⟨rfl, rfl, (check_iff _ _ _).mp (by decide)⟩

example : (located.script true).Sat :=
  (script_sat_iff located_ok rfl true false).mpr ⟨choices, _, rfl, rfl, rfl⟩

example (v : Bool) (w : WitnessSmt.Choices (ids p).length) :
    checkWitness ((located.fixed v).witness w) (span 101) = true :=
  checkWitness_fixed located_ok v w

-- Outside the written span, any successful result relates neither direction,
-- so the matrix is determined by the spans rather than supplied.
example (m : Metadata p) (h : metadata event (span 200) value = some m) :
    m.sameLoc ⟨0, by decide⟩ ⟨1, by decide⟩ = false ∧ m.sameLoc ⟨1, by decide⟩ ⟨0, by decide⟩ = false := by
  obtain ⟨-, -, hl⟩ := (metadata_eq_some_iff _ _ _ m).mp h
  have h01 := (hl ⟨0, by decide⟩ ⟨1, by decide⟩).2.2.1 ⟨rfl, rfl⟩
  have h10 := (hl ⟨1, by decide⟩ ⟨0, by decide⟩).2.2.2.1 ⟨rfl, rfl⟩
  refine ⟨?_, ?_⟩
  · cases hm : m.sameLoc ⟨0, by decide⟩ ⟨1, by decide⟩
    · rfl
    · exact absurd (h01.mp hm) (by decide)
  · cases hm : m.sameLoc ⟨1, by decide⟩ ⟨0, by decide⟩
    · rfl
    · exact absurd (h10.mp hm) (by decide)

example : (metadata event (span 200) value).isSome = true := by decide

-- Two RMWs with distinct bases but overlapping spans: the read equation demands
-- `false` and the write equation `true`, so no matrix exists and the constructor fails.
private def rmw (_ : Vertex p) : ConcreteRC11.Event := ⟨.ordinary 1, .rmw .na⟩

private def overlap (i : Vertex p) : Span :=
  if i.val = 0 then ⟨⟨100⟩, ⟨103⟩⟩ else ⟨⟨101⟩, ⟨101⟩⟩

private theorem overlap_none : metadata rmw overlap value = none :=
  Option.isNone_iff_eq_none.mp (by decide)

example (loc : Cat.Matrix (ids p).length) : ¬ ∀ a b,
    Equations (rmw a).form.kind (rmw b).form.kind (overlap a) (overlap b) (loc a b) :=
  (metadata_eq_none_iff rmw overlap value).mp overlap_none loc

end Silmaril.Cerberus.Bmc.PreexecSmt.Located.Tests
