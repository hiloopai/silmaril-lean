module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Defs
public import Silmaril.Semantics.Brookes.Divergence.Thms

public section

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence

open Silmaril.Isotope
open Silmaril.Isotope.BrookesLetParIter
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics
open Silmaril.Semantics.Brookes
open Silmaril.Semantics.Brookes.Divergence

theorem instruction_completed (op : Instr) (a : value (instrSrc op)) :
    (instruction op a).completed = eval op a := by
  cases op with
  | identity => exact Round.completed_pure a
  | load _ | store _ | acquire _ | release _ => exact Round.completed_atomic _

theorem completed_evalIter {A B : SCType} (seed : Round Store (value A))
    (body : value A → Round Store (value (coprod B A))) :
    ((evalIter (A := A) (B := B) seed body).completed none) =
      Parallel.evalIter (A := A) (B := B) seed.completed (fun x => (body x).completed) := by
  calc
    _ = seed.completed.bind (Behavior.iterate fun x => (body x).completed) :=
      Machine.completed_iterate (A := value B) seed body
    _ = _ := by
      change _ = seed.completed.bind (Behavior.iterate fun x => (body x).completed.bind Behavior.ret)
      apply congrArg (fun f : value A → Behavior Store (value B ⊕ value A) =>
        seed.completed.bind (Behavior.iterate f))
      funext x
      exact (Behavior.bind_ret ((body x).completed)).symm

theorem completed_denote_par {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat}
    {β : BoundCtx SCType n} {a b : LetParIter.Tm ν Instr n} {A B : SCType}
    (ha : Parallel.Derivation Instr Γ β a A) (hb : Parallel.Derivation Instr Γ β b B)
    (γ : CtxDen Γ) (ρ : BoundDen β) {X Y : Type*}
    (left : Machine Store X (value A)) (right : Machine Store Y (value B)) (x : X) (y : Y)
    (hleft : left.completed x = LetParIter.denote (ε := Bool) pairing ha γ ρ)
    (hright : right.completed y = LetParIter.denote (ε := Bool) pairing hb γ ρ) :
    (left.parallel right).completed (x, y) =
      LetParIter.denote (ε := Bool) pairing (.par ha hb) γ ρ := by
  rw [Machine.completed_parallel, hleft, hright]
  exact (id_map _).symm

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence
