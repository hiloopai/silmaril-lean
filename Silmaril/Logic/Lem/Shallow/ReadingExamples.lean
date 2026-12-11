module

import all Silmaril.Logic.Lem.Shallow.Reading
meta import Lean.Util.CollectAxioms

/-! # From two named Lem texts to a proved claim in three target models -/

namespace Silmaril.Logic.Lem.Shallow.ReadingExamples
open Core

def files := lem_files% [
  "client.lem" => "import Choice
theorem prefer : forall p x y.
  if p x then p (Choice.pick (p x) x y) else true",
  "choice.lem" => "val pick : forall 'a. bool -> 'a -> 'a -> 'a
let pick b x y = if b then x else y"]

def linked := lem_standard% files .hol

theorem exactLink : Standard.linkSources .hol _ = .ok linked := files.standard_ok _

theorem erasure : (Reconstruction.eraseBuild linked.development).chain.sources? = some files.val.reverse :=
  (Reconstruction.sources_eraseBuild linked.development).1.trans (by lem_rfl)

def sig : Elaboration.Signature := ⟨["a"], .arr .bool (.arr (.param 0) (.arr (.param 0) (.param 0)))⟩
def imported := lem_read% linked.development ["Choice", "pick"] sig

example : imported.rhs.span.start.file = "choice.lem" := by lem_rfl
example : imported.result.tree.emit Reconstruction.Expression.noForms = imported.value.saved imported.available :=
  imported.result.emits

def pick (δ : TyEnv 1) : Bool → (δ 0).carrier → (δ 0).carrier → (δ 0).carrier := imported.value.apply δ
theorem pick_true (δ : TyEnv 1) (x y : (δ 0).carrier) : pick δ true x y = x := by lem_rfl
theorem pick_false (δ : TyEnv 1) (x y : (δ 0).carrier) : pick δ false x y = y := by lem_rfl

theorem source (δ : TyEnv 1) : imported.meaning δ = pick δ := imported.meaning_eq δ

example (δ : TyEnv 1) (x y : (δ 0).carrier) : imported.meaning δ false x y = y := by
  rw [source, pick_false]

def pickNat : Bool → Nat → Nat → Nat := lem_at% imported.value [⟨Nat, 0⟩]
example : pickNat false 3 5 = 5 := by lem_rfl

theorem prefer (δ : TyEnv 1) (p : (δ 0).carrier → Bool) (x y : (δ 0).carrier) :
    (if p x then p (pick δ (p x) x y) else true) = true := by
  cases h : p x <;> simp [pick_true, h]

def goal := lem_goal% linked.development ["Client", "prefer"]
example : goal.claim.body.locals = ["p", "x", "y"] := by lem_rfl
example : goal.claim.body.params.length = 1 := by lem_rfl
theorem proved : goal.Holds := by lem_apply_curried prefer
theorem transferred : TargetsHold linked.development := by lem_targets [proved]

-- A reader refusal leaves the link and its public value intact.
open Reconstruction.Expression.Read in
example : (ordinaryDefinition? linked.development ["Choice", "pick"] sig 0).isSome = false := by lem_rfl

open Reconstruction.Expression.Read in
example : (ordinaryDefinition? linked.development ["Choice", "pick"]
    ⟨["renamed"], sig.result⟩ 64).isSome = false := by lem_rfl

-- One proved goal cannot cover a second, false one.
def more := lem_files% ["extra.lem" => "import Choice
assert wrong : Choice.pick false true false"]
def extended := lem_resume% linked more
def wrong := lem_goal% extended.development ["Extra", "wrong"]

theorem refuted : ¬wrong.Holds := by
  intro h
  have e : curriedOrigin wrong.claim = (∀ _ : TyEnv 0, false = true) := by lem_rfl
  exact Bool.noConfusion ((wrong.curried_eq.trans e).mp h Fin.elim0)

theorem blocked : ¬TargetsHold extended.development := fun h => refuted (h.goal wrong)

-- The mixed reader also handles an original case split.
open Reconstruction.Expression.Read

def pattern := lem_files% ["flag.lem" => "val flip : bool -> bool
let flip b = match b with true -> false | false -> true end"]
def flags := lem_standard% pattern .isabelle
abbrev flipSig : Elaboration.Signature := ⟨[], .arr .bool .bool⟩
def flip := lem_import% flags ["Flag", "flip"] flipSig
theorem firstHit : Mixed.denote flip Fin.elim0 true = false := by
  exact (congrFun (Mixed.denotes flip Fin.elim0).symm true).trans (by lem_rfl)
example : (ordinaryDefinition? flags.development ["Flag", "flip"] flipSig 64).isSome = false := by lem_rfl

run_cmd do
  for n in [``exactLink, ``erasure, ``source, ``Reading.admitted, ``transferred, ``blocked, ``firstHit] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Shallow.ReadingExamples
