module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Traces.Examples.Defs

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Traces.Stores.Proofs

open Silmaril.MLIR.MemRef (Buffer Word)
open Ordered.Examples (inputs)

variable {n : Nat} (w : Word) (i : Fin n) (s : Buffer n)

private def post (s' : Buffer n) : Config (model n) [] :=
  .answer (.inr (.nil, s')) (.rest (input 1 w i) (next n)
    (.loop (body n) (.rest (input 1 w i) (.yield .nil) .done)))

private theorem again (s' : Buffer n) :
    (machineLTS (model n) []).Tr (post w i s') (write w i s') (post w i (Fill.put w i s')) :=
  ⟨_, (first_iff_poll _ _).2 ⟨4, rfl⟩, rfl, rfl⟩

theorem repeated :
    observes (start (model n) (code n) (input 1 w i) s) (.forever (writes w i s)) := by
  let store := fun t => (Fill.put w i)^[t] s
  let seq : Nat → Config (model n) [] := fun t =>
    match t with
    | 0 => start (model n) (code n) (input 1 w i) s
    | k + 1 => post w i (store (k + 1))
  refine ⟨seq, rfl, ?_⟩
  intro t
  cases t with
  | zero => exact ⟨_, (first_iff_poll _ _).2 ⟨2, rfl⟩, rfl, rfl⟩
  | succ t =>
    change (machineLTS _ _).Tr _ _ (post w i ((Fill.put w i)^[t + 1 + 1] s))
    rw [Function.iterate_succ_apply']
    exact again w i (store (t + 1))

theorem once :
    observes (start (model n) (code n) (input 0 w i) s)
      (.after [write w i s] (.returned (.inr (.nil, Fill.put w i s)))) := by
  refine ⟨_, .stepL ⟨_, (first_iff_poll _ _).2 ⟨2, rfl⟩, rfl, rfl⟩ .refl, ?_⟩
  exact (first_iff_poll _ _).2 ⟨6, rfl⟩

theorem fault :
    observes (start (faulty n) (Fill.code n) (inputs w i) s)
      (.after (faultTrace w i s) (.returned (.inl (i, Fill.put w i s)))) := by
  refine ⟨_, .stepL ⟨_, (first_iff_poll _ _).2 ⟨2, rfl⟩, rfl, rfl⟩
    (.stepL ⟨_, (first_iff_poll _ _).2 ⟨2, rfl⟩, rfl, rfl⟩ .refl), ?_⟩
  exact (first_iff_poll _ _).2 ⟨4, rfl⟩

end Silmaril.MLIRSSA.Ordered.Loops.Traces.Stores.Proofs
