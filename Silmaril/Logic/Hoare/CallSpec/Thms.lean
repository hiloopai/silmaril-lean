module

public import Silmaril.Logic.Hoare.CallSpec.Defs
public import Silmaril.Logic.Hoare.Bundle.Thms
public import Silmaril.Semantics.CallSpec.Thms

/-! # Function contracts in the existing typed and selected Hoare logics -/

public section

namespace Silmaril.Logic.Hoare.CallSpec

open Typed Implementation Semantics.CallSpec

/-- Exact even when the result contains a hidden logical reply or an event list. -/
theorem total_iff {A B : Type*} (s : Spec A B) (f : A → B) :
    TotalCorrectness execution.logic {a | s.pre a} f s.post ↔ s.Holds f :=
  Bundle.function_total_iff f {a | s.pre a} s.post

/-- Applies to any indexed syntax with a functional interpretation. -/
theorem selected_iff {P : Program} (pick : Selection P functions) {i o}
    (c : P.Code i o) (s : Spec (pick.input i) (pick.output o)) :
    TotalCorrectness (pick.logic execution.logic) {a | s.pre a} c s.post ↔
      s.Holds (pick.code c) :=
  total_iff s (pick.code c)

theorem sentence_iff {A B : Type*} (s : Spec A B) (f : A → B) :
    (sentence s f).Valid ↔ s.Holds f :=
  total_iff s f

theorem entries_iff {K A B : Type*} (code : K → A → B) (contracts : K → Spec A B) :
    Bundle.Valid (entries code contracts) ↔ ∀ k, (contracts k).Holds (code k) :=
  ⟨fun h k => (total_iff _ _).mp (h.get k), fun h => ⟨fun k => (total_iff _ _).mpr (h k)⟩⟩

end Silmaril.Logic.Hoare.CallSpec
