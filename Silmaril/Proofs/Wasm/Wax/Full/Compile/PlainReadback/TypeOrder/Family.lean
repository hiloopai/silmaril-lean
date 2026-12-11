module

public import Silmaril.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.Tables
import Silmaril.Wasm.Wax.Full.Compile.Bridge.Module.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder

open Silmaril.Wasm Silmaril.Wasm.Text.Core
open Silmaril.Wasm.Wax.Full.Bridge Silmaril.Wasm.Wax.Full.PlainReadback
open Silmaril.Wasm.Wax.Full.PlainReadback.TypeOrder

variable {fs : List Field}

private theorem same (fs : List Field) (f : FuncType) :
    f ∈ fs.flatMap Field.uses ↔ f ∈ (functions fs).map Function.signature ++
      (functions fs).flatMap Function.uses ++ tags fs := by
  induction fs with
  | nil => simp [functions, tags]
  | cons x xs ih =>
    cases x <;> simp only [List.flatMap_cons, Field.uses, List.mem_append, List.mem_cons,
      List.not_mem_nil, ih, functions, tags, List.filterMap_cons, List.map_cons] <;> tauto

theorem tables (h : Domain fs) : Tables (textOrder fs) (binaryOrder fs) :=
  schedules (same fs) h.closed h.bound

private theorem infer_fields (fs : List Field) (a : List FuncType) :
    inferred (fs.map (Field.out a)) = textOrder fs := by
  have empty : (IdCtx.concat ((fs.map (Field.out a)).map (·.2.1))).typedefs = [] := by
    induction fs with
    | nil => rfl
    | cons f fs ih => cases f <;> exact ih
  have uses : (fs.map (Field.out a)).flatMap (·.2.2) = fs.flatMap Field.uses := by
    clear empty
    induction fs with
    | nil => rfl
    | cons f fs ih => rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, ih]; cases f <;> rfl
  rw [inferred, empty, uses, textOrder]

private theorem fields (fs : List Field) (a : List FuncType) (c : Space → Nat)
    (last : Option (Space × Nat)) :
    build (resolveAux c last ((fs.map (Field.out a)).flatMap Prod.fst)) a =
      { types := a.map funcRec, tags := (tags fs).map (slot a),
        funcs := (functions fs).map (Function.core a) } := by
  induction fs generalizing c last with
  | nil => rfl
  | cons f fs ih =>
    cases f with
    | tag n t =>
      have e := ih (fun s => if s = .tag then c s + 1 else c s) (some (.tag, c .tag))
      exact congrArg (fun m : Module => { m with tags := slot a t :: m.tags }) e
    | func n fn =>
      have e := ih (fun s => if s = .func then c s + 1 else c s) (some (.func, c .func))
      exact congrArg (fun m : Module => { m with funcs := fn.core a :: m.funcs }) e

theorem assembled (fs : List Field) :
    assemble (outputs fs) =
      { types := (textOrder fs).map funcRec, tags := (tags fs).map (slot (textOrder fs)),
        funcs := (functions fs).map (Function.core (textOrder fs)) } := by
  rw [assemble, outputs, infer_fields, resolve, fields]

private theorem types (a : List FuncType) :
    mapRes toTargetRec (a.map funcRec) = .ok (a.map entry) := by
  induction a with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.map_cons, mapRes, ih, show toTargetRec (funcRec f) = .ok (entry f) by rfl]
    rfl

private theorem index (h : Domain fs) {t : FuncType} (ht : t ∈ fs.flatMap Field.uses) :
    (move (textOrder fs) (binaryOrder fs) (slot (textOrder fs) t)).toNat =
      (binaryOrder fs).idxOf t := by
  have ha : t ∈ textOrder fs := (members _ _).mpr ht
  rw [move_slot (tables h) ha, slot_nat (reverse (tables h)) ((tables h).perm.mem_iff.mp ha)]

private theorem funcs (h : Domain fs) (xs : List Function) (hx : xs ⊆ functions fs) :
    let ρ := move (textOrder fs) (binaryOrder fs)
    toTargetFuncs ((xs.map (Function.core (textOrder fs))).map
      (fun f => ⟨ρ f.type, f.locals.map (Rename.val ρ), f.body.map (Rename.instr ρ)⟩)) =
    .ok (xs.map (fun fn => (binaryOrder fs).idxOf fn.signature),
      xs.map fun fn => ⟨fn.locals.map (fun v => toTargetVal (Rename.val ρ v)), fn.code⟩) := by
  induction xs with
  | nil => rfl
  | cons f xs ih =>
    have hf := hx (List.mem_cons_self (a := f) (l := xs))
    have hi := index h ((same fs f.signature).mpr
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hf))))
    specialize ih (fun x hx' => hx (List.mem_cons_of_mem _ hx'))
    dsimp only at ih ⊢
    simp only [List.map_cons, toTargetFuncs, ih]
    simp only [Function.core, Func.locals, Func.type, Func.body, h.bodies f hf, hi,
      List.map_map, Function.comp_def]
    rfl

theorem agreement (h : Domain fs) :
    toCoreModule (payload fs) =
      .ok (reorder (textOrder fs) (binaryOrder fs) (assemble (outputs fs)), {}) := by
  apply toCoreModule_toTargetModule
  rw [assembled]
  have ht : ((tags fs).map (slot (textOrder fs)) |>.map
        (move (textOrder fs) (binaryOrder fs))).map (·.toNat) =
        (tags fs).map (binaryOrder fs).idxOf := by
    simp only [List.map_map, Function.comp_def]
    exact List.map_congr_left fun t ht => index h ((same fs t).mpr (List.mem_append_right _ ht))
  simp only [reorder, Rename.uses, toTargetModule, types, funcs h _ (List.Subset.refl _), ht]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder
