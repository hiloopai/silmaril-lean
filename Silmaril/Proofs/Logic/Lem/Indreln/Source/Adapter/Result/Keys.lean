module

public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Result.Keys.Defs
import Silmaril.Logic.Lem.TupleShape.Thms

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Adapter.Proofs
open Core Generation TupleShape
variable {n d : Nat}

private theorem push (x y : Ty n) (xs : List (Ty n)) :
    lower (checkerPayload (x :: y :: xs)) = .prod (lower x) (lower (checkerPayload (y :: xs))) := by
  cases xs <;> simp [checkerPayload, lower_tuple, nest]

private theorem bundle (ts : Ctx n d) :
    lower (checkerPayload (List.ofFn ts)) = bundleTy (fun i => lower (ts i)) := by
  induction d with
  | zero => exact (TupleShape.ordinary (clear_ordinary (a := (unitTy : Ty n)) (by rfl))).2
  | succ d ih =>
    cases d with
    | zero => simp [List.ofFn_succ, checkerPayload, bundleTy, Datatype.Payload.type]
    | succ k =>
      rw [List.ofFn_succ, List.ofFn_succ, push, ← List.ofFn_succ (f := fun i => ts i.succ), ih]
      rfl

private theorem tail (ts : Ctx n d) (w : Ty n) :
    lower (checkerPayload (List.ofFn ts ++ [w])) = withTail (lower w) (fun i => lower (ts i)) := by
  induction d with
  | zero => simp [checkerPayload, withTail]
  | succ d ih =>
    rw [List.ofFn_succ, List.cons_append]
    have ne : List.ofFn (fun i : Fin d => ts i.succ) ++ [w] ≠ [] := by simp
    obtain ⟨y, ys, eq⟩ := List.exists_cons_of_ne_nil ne
    rw [eq, push, ← eq, ih]
    rfl

private theorem arrows (ts : Ctx n d) (b : Ty n) :
    lower (Ty.arrows ts b) = Ty.arrows (fun i => lower (ts i)) (lower b) := by
  induction d with
  | zero => rfl
  | succ d ih => simpa [Ty.arrows, lower] using ih (fun i => ts i.succ)

private theorem wrap (a : Ty n) (c : Choice) :
    lower (wrapTy a c) = wrapTy (lower a) c := by
  cases c <;> rfl

theorem modeShape_lower (m : Mode d) (ts : Ctx n d) (w : Ty n) :
    lower (modeShape m ts w) = modeCarrier m (fun i => lower (ts i)) (lower w) := by
  unfold modeShape modeCarrier
  rw [arrows, wrap]
  split
  · rw [tail]; rfl
  · rw [List.append_nil, bundle]; rfl

end Silmaril.Logic.Lem.Indreln.Source.Adapter.Proofs
