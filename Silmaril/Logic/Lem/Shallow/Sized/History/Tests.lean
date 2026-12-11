module

import all Silmaril.Logic.Lem.Shallow.Sized.History.Link
import Silmaril.Logic.Lem.Shallow.Sized.History.Thms
meta import Lean.Util.CollectAxioms

/-! # A checked imported definition is shadowed between two identical matrices -/

namespace Silmaril.Logic.Lem.Shallow.Sized.History.Tests
open Core
set_option maxRecDepth 16000

-- The scheduler must pull Lib before Client. Each selected family
-- remains at its original site, including the one inside Lib.
def files := lem_files% ["client.lem" => "open import Lib
lemma early : forall f v. if (f : vector bool ''n -> bool) v then true else flip (f v)
let flip b = if b then true else false
assert local_test : flip true
lemma {isabelle} late : forall f v. if (f : vector bool ''n -> bool) v then true else flip (f v)",
  "lib.lem" => "type token = | Token
let flip b = if b then false else true
module Laws = struct
lemma lib : forall f v. if (f : vector bool ''n -> bool) v then true else flip (f v)
end"]

theorem imported (n : Nat) (_ : TyEnv 0) (f : (Fin n → Bool) → Bool) (v : Fin n → Bool) :
    (if f v then true else if f v then false else true) = true := by cases f v <;> rfl

theorem yes (_ : TyEnv 0) : true = true := rfl

noncomputable section
namespace HOL
def b := lem_standard% files .hol with Standard.fullPredicates including_sizes
attribute [local irreducible] b
def lib := lem_size_goal% b ["Lib", "Laws", "lib"]
def early := lem_size_goal% b ["Client", "early"]
def localTest := lem_size_goal% b ["Client", "local_test"]
theorem order : b.files.order = files.val.reverse := by lem_rfl
theorem all : b.files.goals = [lib, early, localTest] := by lem_rfl
example : (b.lookup ["Client", "late"]).isSome = false := by lem_rfl

theorem proved : b.Targets := by
  rw [b.targets_iff, all, List.forall_mem_cons, List.forall_mem_cons, List.forall_mem_singleton]
  exact ⟨lib.viaCurried b imported (by lem_rfl), early.viaCurried b imported (by lem_rfl),
    localTest.viaCurried b yes (by lem_rfl)⟩
end HOL

namespace Isabelle
def b := lem_standard% files .isabelle with Standard.fullPredicates including_sizes
attribute [local irreducible] b
def lib := lem_size_goal% b ["Lib", "Laws", "lib"]
def early := lem_size_goal% b ["Client", "early"]
def localTest := lem_size_goal% b ["Client", "local_test"]
def late := lem_size_goal% b ["Client", "late"]
theorem all : b.files.goals = [lib, early, localTest, late] := by lem_rfl
theorem earlier : early.Targets b := (early.targets_iff b).mpr (early.viaCurried b imported (by lem_rfl))

-- A local definition of flip is the identity. At length zero the
-- constant false predicate refutes this second, well-typed claim.
theorem counterexample : ¬late.Targets b := by
  intro h
  have eq : late.curried b = (∀ (n : Nat) (_ : TyEnv 0) (f : (Fin n → Bool) → Bool) (v : Fin n → Bool),
    (if f v then true else if f v then true else false) = true) := by lem_rfl
  have no := eq.mp ((late.curried_eq b).mpr ((late.targets_iff b).mp h))
  exact Bool.noConfusion (no 0 Fin.elim0 (fun _ => false) Fin.elim0)

theorem refuted : ¬b.Targets :=
  fun h => counterexample (h late (by rw [all]; simp))
end Isabelle

def forward := lem_files% ["future.lem" =>
  "lemma p : forall f v. if (f : vector bool ''n -> bool) v then true else flip (f v)
   let flip b = if b then false else true"]
def hidden := lem_files% ["hidden.lem" => "let flip b = if b then false else true",
  "user.lem" => "lemma p : forall f v. if (f : vector bool ''n -> bool) v then true else Hidden.flip (f v)"]
def invalid := lem_files% ["bad.lem" => "let x = true lemma p : forall v. (v : vector bool ''n).[0] assert yes : x"]

theorem noForward : (link forward .hol (some Standard.fullPredicates)).toOption.isSome = false := by lem_rfl
theorem noAmbient : (link hidden .isabelle (some Standard.fullPredicates)).toOption.isSome = false := by lem_rfl
theorem bounds : (link invalid .hol).toOption.isSome = false := by lem_rfl

def restricted := lem_files% ["a.lem" => "type t [name = \"x\"] = | X"]
def other := lem_files% ["b.lem" => "open import A lemma bad : forall f v. (f : vector bool ''n -> bool) v"]
def diagnostic {ss} (p : Parsed ss) :=
  match link p .hol with
  | .ok _ => none
  | .error err => some err.message
example : diagnostic restricted = none := by lem_rfl
theorem nameCheck : diagnostic (restricted.append other) =
    some "name restrictions on size-polymorphic claims are unsupported" := by lem_rfl

end

run_cmd do
  for n in [``Route.ordinary, ``Route.fixed, ``Chain.schedule, ``Chain.placed, ``Chain.goals_eq, ``Chain.original_iff, ``Goal.models_iff,
      ``Goal.fixed_source_iff, ``nameCheck,
      ``HOL.proved, ``Isabelle.earlier, ``Isabelle.refuted, ``noForward, ``noAmbient, ``bounds] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Shallow.Sized.History.Tests
