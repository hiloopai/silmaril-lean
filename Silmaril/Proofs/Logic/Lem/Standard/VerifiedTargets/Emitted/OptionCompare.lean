module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.OptionCompare.Defs

public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.OptionCompare.Proofs
open Core Datatype Library.Structural.Maybe
open Comparison (V O comp cond ord assign)
open scoped Core
variable {w : Elaboration.World} (L : Inputs w) (T : Order.Inputs w) (a b : Ty 0)

private theorem no :
    packAt L a none = L.exported.layout.make Adapter.anchor (assign w fun _ => a)
      (0 : Fin 1) (0 : Fin 2) (fun i : Fin 0 => i.elim0) :=
  L.exported.atSymbol (i := (0 : Fin 1)) (c := (0 : Fin 2)) rfl rfl L.no.property _ (fun i : Fin 0 => i.elim0)

private theorem yes (x : V w a) :
    packAt L a (some x) = L.exported.layout.make Adapter.anchor (assign w fun _ => a)
      (0 : Fin 1) (1 : Fin 2) (fun _ => x) :=
  L.exported.atSymbol (i := (0 : Fin 1)) (c := (1 : Fin 2)) rfl rfl L.yes.property (assign w fun _ => a) (fun _ => x)

private def test (k : Fin 2) (x : V w (optionType a)) :=
  L.exported.layout.test Adapter.anchor (assign w fun _ => a) (0 : Fin 1) k x
private def get (x : V w (optionType a)) :=
  L.exported.layout.select Adapter.anchor (assign w fun _ => a) (0 : Fin 1) (1 : Fin 2) x (0 : Fin 1)
private def tree (f : V w a → V w b → O w) (x : V w (optionType a)) (y : V w (optionType b)) :=
  let both := fun i j => if (if test L a i x then true else false) then
    (if test L b j y then true else false) else false
  if both 0 0 then token T .eq else if both 0 1 then token T .lt else if both 1 0 then token T .gt
  else if both 1 1 then f (get L a x) (get L b y) else token T .eq

private theorem run (ok : w.rules.isSome) (z : Saved L T) : maybeAt L T z a b = tree L T a b := by
  let _ := w.types
  change w.runtime _ z.sym (assign w (args₂ a b)) = _
  rw [z.agrees]
  simp only [body, rows, Comparison.cond, hit, project, Group.useOp, Term.value, Term.eval, Term.eval_map, w.dataLaw ok]
  funext f x y
  repeat' erw [Term.eval_map]
  erw [L.ops.agrees, w.dataLaw ok]
  rfl

theorem ground (z : Saved L T) (ok : w.rules.isSome) (f : V w a → V w b → O w)
    (x : Option (V w a)) (y : Option (V w b)) :
    maybeAt L T z a b f (packAt L a x) (packAt L b y) = compareOption (token T) f x y := by
  rw [run L T a b ok]
  cases x <;> cases y <;> simp only [tree, test, get, no, yes]
  all_goals repeat' erw [Group.Realizes.test_make]
  all_goals repeat' erw [Group.Realizes.select_make]
  all_goals rfl

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.OptionCompare.Proofs
