module

public import Silmaril.SSA.MLIR.SQLite.Nominal.Locals.Defs
public import Silmaril.SSA.SQLite.CallsABI.Nominal.Views.Thms

public section
namespace Silmaril.MLIR.SQLite.Nominal.Locals.Proofs

open Silmaril.SSA.SQLite.CallsABI.Nominal (Dialect LocalTy View void_erase void_local)
open Silmaril.MLIR.Pure (Operands)

private theorem storage_void (t : LocalTy) : storage t.voidPtr = storage t := by
  cases t with
  | atom t => exact congrArg (fun u => some (width u)) (void_erase t).1
  | i1 | record _ => rfl

theorem project {Γ} {d : Dialect} {scope site} {xs : Operands Γ (slots site.decl.sig.params)}
    (ok : Fits d .typed scope site xs) :
    Fits d .voidPtr (scope.map LocalTy.voidPtr) site xs := by
  obtain ⟨wf, allowed, widths, tags⟩ := ok
  refine ⟨wf, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
    exact void_local (allowed t ht)
  · simpa only [List.map_map, Function.comp_def, storage_void] using widths
  · have cast := congrArg (List.map (Option.map LocalTy.voidPtr)) tags
    simpa only [List.map_map, List.getElem?_map, Function.comp_def, Option.map_some,
      View.ty, LocalTy.voidPtr] using cast

private theorem selected_indices (scope : Sorts) {ws}
    (xs : Operands (slots scope) ws) :
    (indices xs).map (fun i => scope[i]?) = selected scope xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [indices, List.map_cons, selected, ih]

theorem ofRequest {d : Dialect} {scope : Sorts} (wf : d.WF) (c : Request d.body scope) :
    Fits d .typed (scope.map LocalTy.atom) c.site c.operands := by
  refine ⟨wf, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
    exact decide_eq_true (c.permitted t ht)
  · simp only [slots, List.map_map, Function.comp_def, storage]
  · have tags := (selected_indices scope c.operands).trans c.checked
    have cast := congrArg (List.map (Option.map LocalTy.atom)) tags
    simpa only [List.map_map, List.getElem?_map, Function.comp_def, Option.map_some, View.ty]
      using cast

end Silmaril.MLIR.SQLite.Nominal.Locals.Proofs
