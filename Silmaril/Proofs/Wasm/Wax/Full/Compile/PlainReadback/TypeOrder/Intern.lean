module

public import Silmaril.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.Tables
import Silmaril.Wasm.Wax.Full.Compile.Bridge.Instr.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder

open Silmaril.Wasm Silmaril.Wasm.Text.Core
open Silmaril.Wasm.Wax.Full.Bridge Silmaril.Wasm.Wax.Full.Resolve
open Silmaril.Wasm.Wax.Full.PlainReadback.TypeOrder

private theorem inject : Function.Injective toTargetFunc := by
  intro f g h
  have eq : entry f = entry g := by unfold entry; rw [h]
  have hf : toCoreRec (entry f) = .ok (funcRec f) := toCoreRec_eq_ok.mpr rfl
  have hg : toCoreRec (entry g) = .ok (funcRec g) := toCoreRec_eq_ok.mpr rfl
  rw [eq, hg] at hf
  simpa [funcRec] using hf.symm

private theorem find (a : List FuncType) (f : FuncType) (n : Nat) :
    ((a.map toTargetFunc).zipIdx n).find? (·.1 == toTargetFunc f) =
      if f ∈ a then some (toTargetFunc f, n + a.idxOf f) else none := by
  induction a generalizing n with
  | nil => simp
  | cons g gs ih =>
    by_cases h : g = f
    · subst g; simp
    · have ne := inject.ne h
      simp [ne, Ne.symm h, List.idxOf_cons_ne gs h, ih,
        Nat.add_assoc, Nat.add_comm 1]

private def state (a : List FuncType) : TypeUses :=
  ⟨a.length, (a.map toTargetFunc).zipIdx, (a.map toTargetFunc).toArray⟩

private theorem bind_ok {α β : Type} (x : α) (k : α → Except String β) :
    (Except.ok x >>= k) = k x := rfl

private theorem pure_ok {α : Type} (x : α) : (pure x : Except String α) = .ok x := rfl

private theorem step (a : List FuncType) (f : FuncType) :
    (internFuncType (toTargetFunc f)).run (state a) =
      .ok (a.idxOf f, state (if f ∈ a then a else a ++ [f])) := by
  simp only [internFuncType, StateT.run_bind, StateT.run_get, pure_ok, bind_ok]
  rw [show (state a).known = (a.map toTargetFunc).zipIdx from rfl, find]
  by_cases hn : f ∈ a
  · simp [hn]; rfl
  · simp [hn, state, List.zipIdx_append, StateT.run_set, pure_ok]

private theorem intern_aux (xs : List FuncType) :
    (xs.mapM (fun f => internFuncType (toTargetFunc f))).run (TypeUses.ofTypes 0 []) =
      .ok (xs.map (implicitTypes [] xs).idxOf, state (implicitTypes [] xs)) := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs f ih =>
    let a := implicitTypes [] xs
    have app : implicitTypes [] (xs ++ [f]) = if f ∈ a then a else a ++ [f] := by
      simp [a, implicitTypes, firstOccurrences, List.foldl_append]
    rw [List.mapM_append, StateT.run_bind, ih, List.map_append, app]
    simp only [List.mapM_cons, List.mapM_nil, StateT.run_bind, StateT.run_pure,
      bind_ok, step]
    change Except.ok (xs.map a.idxOf ++ [a.idxOf f], state (if f ∈ a then a else a ++ [f])) = _
    split
    · rfl
    · rename_i hn
      have keep : xs.map (a ++ [f]).idxOf = xs.map a.idxOf :=
        List.map_congr_left fun t ht => List.idxOf_append_of_mem ((members xs t).mpr ht)
      rw [keep, List.map_singleton, List.idxOf_append_of_notMem hn, List.idxOf_cons_self,
        Nat.add_zero, List.idxOf_eq_length hn]

theorem intern (xs : List FuncType) :
    let a := implicitTypes [] xs
    (xs.mapM (fun f => internFuncType (toTargetFunc f))).run (TypeUses.ofTypes 0 []) =
      .ok (xs.map a.idxOf, ⟨a.length, (a.map toTargetFunc).zipIdx, (a.map toTargetFunc).toArray⟩) :=
  intern_aux xs

end Silmaril.Proofs.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder
