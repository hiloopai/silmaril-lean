module

public import Silmaril.Logic.Lem.ToHOL.Thms
public import Silmaril.Logic.Lem.Core.Library.Thms

/-! # A pair represented in reverse component order in a larger universe -/

@[expose] public section

namespace Silmaril.Logic.Lem.ToHOL.Examples.Swapped

open Core
open Institution.Metatheory.HOL (room)

local instance : TypeModel := TypeModel.unit

abbrev pairTy : Ty 0 := .prod .nat .bool
abbrev ctx : Ctx 0 2 := Ctx.push (Ctx.push Fin.elim0 .bool) .nat

def lhs : Term Data.fragment ctx .bool :=
  .app (Data.snd .nat .bool) (.app (.app (Data.pair .nat .bool) (.var 0)) (.var 1))

def rhs : Term Data.fragment ctx .bool := .var 1

abbrev l := Equation.layout lhs rhs
abbrev b := Equation.binding lhs rhs

def law := Equation.sequent lhs rhs

universe w

def swapped : HOLLight.TypeModel.{w} := ⟨fun _ _ => ⟨ULift.{w} (Bool × Nat), inferInstance⟩⟩

/-- The target provides its own projection and constructor. -/
def model : HOLLight.Model.{w} l.sig where
  toTypeModel := swapped
  constant
    | 0, _, hs, _ => (Option.some.inj hs) ▸ (fun x : ULift (Bool × Nat) => ULift.up x.down.1)
    | 1, _, hs, _ => (Option.some.inj hs) ▸
        (fun (i : ULift Nat) (v : ULift Bool) => ULift.up (v.down, i.down))
    | _k + 2, _, hs, _ => nomatch hs

def convert : AtomEquiv TypeModel.unit l Fin.elim0 model.{w} :=
  fun a ha => (List.mem_singleton.mp (show a ∈ [pairTy] from ha)).symm ▸
    (Equiv.prodComm Nat Bool).trans Equiv.ulift.symm

def representation : Representation b Data.model Fin.elim0 model.{w} :=
  Representation.ofAtoms b Data.model convert (by
    rintro ρ (_ | _ | k) r hr
    case succ.succ => nomatch hr
    all_goals cases Option.some.inj hr; exact .user (b.lookup hr) (l.valid.lookup (b.lookup hr)) rfl (by simp))

theorem projection : (room l.sign).Sat (.mk model.{w}) law :=
  representation.compiled_equation_iff.mpr fun _ => rfl

/-- A bare interpretation can make the pair and projection constants
return default points. The equation then fails at the free Boolean true. -/
def defaults : Interpretation Data.fragment :=
  ⟨TypeModel.unit, fun s _ δ => (s.body.denote δ).point⟩

def witness : Env Fin.elim0 ctx := Fin.cases (0 : Nat) (Fin.cases true (fun i => i.elim0))

theorem projection_needs_laws : ¬ b.Realizable.{w} ∅ {law} := fun all => by
  obtain ⟨N, ⟨R⟩, h⟩ := all defaults (fun _ hp => hp.elim) Fin.elim0
  have eq := R.compiled_equation_iff.mp (h _ rfl)
  exact Bool.false_ne_true (eq witness)

end Silmaril.Logic.Lem.ToHOL.Examples.Swapped
