module

import Mathlib.Logic.Equiv.Basic
import Silmaril.Semantics.ModuleTranslation.Thms
import Silmaril.SSA.LambdaRTL.Thms

namespace Silmaril.SSA.LambdaRTL.ModuleTranslationChecks

open CategoryTheory Silmaril.Semantics Silmaril.Semantics.ModuleTranslation
open Silmaril.Semantics.Operational

private def inputInterface : Interface Unit Bool Nat Nat where
  types := [("word", ())]
  state := []
  imports := [⟨"clock", false, 64, 3⟩]
  definitions := [⟨"entry", true, 64, 3⟩]

private def outputInterface (abi : Nat) : Interface Unit Bool Nat Nat where
  types := inputInterface.types
  state := []
  imports := []
  definitions := [⟨"lowered", true, abi, 2⟩]

private def Small : BodyFamily Bool := ⟨fun s => if s then Nat else Bool⟩

private def lowerBody : ∀ s, Small s → Small s
  | true => fun (n : Nat) => n + 1
  | false => not

private def lower : Small ⟶ Small := BodyFamily.graph lowerBody

private def inputEntry : inputInterface.Def := ⟨0, by decide⟩
private def clock : inputInterface.Import := ⟨0, by decide⟩
private def outputEntry (abi : Nat) : (outputInterface abi).Def := ⟨0, Nat.zero_lt_one⟩

private def input : Module inputInterface Small where
  body f := Fin.cases (motive := fun f : Fin 1 => Small (inputInterface.signature f))
    (4 : Nat) (fun i => Fin.elim0 i) f

private def output (abi : Nat) : Module (outputInterface abi) Small where
  body f := Fin.cases (motive := fun f : Fin 1 => Small ((outputInterface abi).signature f))
    (5 : Nat) (fun i => Fin.elim0 i) f

private def alignment (abi : Nat) : Alignment inputInterface (outputInterface abi) where
  rename := (Equiv.swap "entry" "lowered").toEmbedding
  definition _ := some (outputEntry abi)
  imported _ := none
  refines required provided := provided ≤ required

private def checkRow (abi : Nat) (n : inputInterface.Node) :
    Decidable ((alignment abi).CheckAt lower input (output abi) n) :=
  (alignment abi).decideCheckAt lower input (output abi) (fun r p => Nat.decLe p r)
    (fun s b c => by
      cases s
      · exact instDecidableEqBool (lowerBody false b) c
      · exact Nat.decEq (lowerBody true b) c) n

theorem lower_entry : (alignment 64).CheckAt lower input (output 64) (.inl inputEntry) :=
  @of_decide_eq_true _ (checkRow 64 (.inl inputEntry)) rfl

theorem reject_abi_mismatch : ¬ (alignment 32).CheckAt lower input (output 32) (.inl inputEntry) :=
  @of_decide_eq_true _ (instDecidableNot (dp := checkRow 32 (.inl inputEntry))) rfl

theorem reject_missing_import : ¬ (alignment 64).CheckAt lower input (output 64) (.inr clock) :=
  @of_decide_eq_true _ (instDecidableNot (dp := checkRow 64 (.inr clock))) rfl

theorem find_lowered_body : (output 64).findBody? "lowered" = some ⟨outputEntry 64, (5 : Nat)⟩ := rfl

private def callsClock : Graph.RelGraph inputInterface.Node :=
  ⟨fun a b => a = .inl inputEntry ∧ b = .inr clock⟩

theorem reject_omitted_reachable_import {reached : Set inputInterface.Node}
    (cert : (alignment 64).Checked lower input (output 64) callsClock inputEntry reached) : False :=
  reject_missing_import (cert.rows (.inr clock) (cert.reach.step_closed cert.reach.root_mem ⟨rfl, rfl⟩))

private abbrev RegionBody := LambdaRTL.Region Bool Unit Empty
private def Acyclic : BodyFamily Unit := ⟨fun _ => RegionBody⟩

private def iface : Interface Unit Unit Unit Unit where
  types := []
  state := []
  imports := []
  definitions := [⟨"copy", (), (), ()⟩]

private def copyBody : RegionBody := .let1 true (.val (.var false)) (.br () (.var true))
private def copyModule : Module iface Acyclic := ⟨fun _ => copyBody⟩
private def sameRows : Alignment iface iface where
  rename := Function.Embedding.refl _
  definition := some
  imported := some
  refines := Eq

private def agreement : Acyclic ⟶ Acyclic := fun _ =>
  {pair | pair.1 = pair.2 ∧ pair.1.NoClobber}

private def noCalls : Graph.RelGraph iface.Node := ⟨fun _ _ => False⟩
private def root : iface.Def := ⟨0, by decide⟩
private def seen : Set iface.Node := {Sum.inl root}

private theorem checked :
    sameRows.Checked agreement copyModule copyModule noCalls root seen where
  sourceWellFormed := by decide
  targetWellFormed := by decide
  types := rfl
  state := rfl
  reach := {
    root_mem := rfl
    step_closed := fun {_ _} _ edge => False.elim edge
    witnessed := fun {_} h => (show _ = Sum.inl root from h).symm ▸ Relation.ReflTransGen.refl }
  rows := by
    intro n h
    have eq : n = Sum.inl root := h
    subst n
    exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, trivial⟩

private def boolModel : LambdaRTL.Model Empty Id Bool where
  unit := false
  pair := (· && ·)
  unpair b := (b, b)
  inl := id
  inr := id
  split := Sum.inl
  app e _ := e.elim
  abort := id

private abbrev State := (Bool → Bool) × RegionBody

/-- One acyclic body evaluation is a summary returning an exit label and argument. -/
private def returning (eval : RegionBody → (Bool → Bool) → Unit × Bool) :
    HasOpSem (Module iface Acyclic) State (Unit × Bool) where
  initial prog s := s.2 = prog.body root
  semantics := .ofOpSem {
    step := fun _ _ => False
    observe := fun s o => o = .returned (eval s.2 s.1) }

private def rtl := returning (LambdaRTL.Region.evalObs boolModel)
private def ssa := returning (LambdaRTL.Region.evalSSA boolModel)

private def run :
    Execution sameRows agreement copyModule copyModule rtl ssa noCalls root where
  active _ := .inl root
  related s t := s = t ∧ s.2 = copyBody
  entry {_} initial := ⟨rfl, _, initial, rfl, initial⟩
  covers {_ _} step := False.elim step
  step {_ _ _} _ _ step := False.elim step
  observe {s _ o} _ related observed := by
    obtain ⟨rfl, hBody⟩ := related
    refine ⟨s, .refl, ?_⟩
    change o = .returned (s.2.evalObs boolModel s.1) at observed
    change o = .returned (s.2.evalSSA boolModel s.1)
    rw [hBody] at observed ⊢
    rw [LambdaRTL.Region.evalObs_eq_evalSSA boolModel (r := copyBody) trivial] at observed
    exact observed
  ub {_ _} _ _ impossible := False.elim impossible

theorem simulate_copy {o : Outcome (Unit × Bool)} :
    rtl.May copyModule o → ssa.May copyModule o := run.may checked

theorem copy_returns_true : ssa.May copyModule (.returned ((), true)) :=
  simulate_copy ⟨(fun _ => true, copyBody), rfl, _, .refl, rfl⟩

end Silmaril.SSA.LambdaRTL.ModuleTranslationChecks
