module

import all Silmaril.Logic.Lem.Shallow.Sized.History.Link
import Silmaril.Logic.Lem.Shallow.Sized.History.Thms
meta import Lean.Util.CollectAxioms

/-! # A width-two factory and an independently quantified vector in one history -/

namespace Silmaril.Logic.Lem.Shallow.Sized.History.PolicyTests
open Core
set_option maxRecDepth 24000

def files := lem_files% ["mix.lem" =>
"class (C ''n) val run : vector bool ''n -> bool end
val f : forall ''w. C ''w => vector bool ''w -> bool
let f xs = run xs
val first : forall ''w. ''w >= 1 => vector bool ''w -> bool
let first xs = xs.[0]
instance (C 2) let run v = v.[1] end
lemma every : forall h v. if (h : vector bool ''n -> bool) v then run [|false;true|] else true
assert result : f [|false;true|]
lemma range : forall v. if first (v : vector bool ''n) then v.[0] else f [|false;true|]"]

def vectors {t} (p : Standard.Prepared t) := {Policy.vectorClasses p with ranges := true}
def standard {t} (p : Standard.Prepared t) := {Policy.lengthClasses p with ranges := true}

theorem truth (n : Nat) (_ : TyEnv 0) (h : (Fin n → Bool) → Bool) (v : Fin n → Bool) :
    (if h v then true else true) = true := by cases h v <;> rfl

theorem result (_ : TyEnv 0) : true = true := rfl

theorem first (n : Nat) (h : 1 ≤ n) (_ : TyEnv 0) (v : Fin n → Bool) :
    (if v ⟨0,h⟩ then v ⟨0,h⟩ else true) = true := by cases v ⟨0,h⟩ <;> rfl

noncomputable section
def selectTarget (isa : Bool) : Surface.Target := if isa then .isabelle else .hol
def b (isa : Bool) := (success (link files (selectTarget isa) (usingPolicy := vectors))
  (by cases isa <;> lem_rfl)).val
attribute [local irreducible] b
def q (isa : Bool) := ((b isa).lookup ["Mix", "every"]).get (by cases isa <;> lem_rfl)
def r (isa : Bool) := ((b isa).lookup ["Mix", "result"]).get (by cases isa <;> lem_rfl)
def u (isa : Bool) := ((b isa).lookup ["Mix", "range"]).get (by cases isa <;> lem_rfl)

theorem order (isa : Bool) : (b isa).files.goals = [q isa, r isa, u isa] := by cases isa <;> lem_rfl
theorem proved (isa : Bool) : (b isa).Targets := by
  rw [Linked.targets_iff, order, List.forall_mem_cons, List.forall_mem_cons, List.forall_mem_singleton]
  exact ⟨(q isa).viaCurried _ truth (by cases isa <;> lem_rfl), (r isa).viaCurried _ result (by cases isa <;> lem_rfl),
    (u isa).viaCurried _ first (by cases isa <;> lem_rfl)⟩

-- The full class supplement also checks this original input. Its
-- separate implementation involves additional carrier transports.
theorem full (isa : Bool) :
    (link files (if isa then .isabelle else .hol) (usingPolicy := standard)).toOption.isSome := by
  cases isa <;> lem_rfl

theorem noHiddenRange : (link files .hol (usingPolicy := Policy.lengthClasses)).toOption.isSome = false := by lem_rfl

def closed := lem_files% ["closed.lem" =>
"let always x = true
let copy x = x
lemma p : always (copy : vector bool ''n -> vector bool ''n)"]
def plain := lem_standard% closed .hol including_sizes using Policy.standard
def claim := lem_size_goal% plain ["Closed", "p"]
theorem always (_ : Nat) (_ : TyEnv 0) : true = true := rfl
theorem closed_true : claim.Targets plain :=
  (claim.targets_iff plain).mpr (claim.viaCurried plain always (by lem_rfl))

def freeWidth := lem_files% ["bad.lem" =>
"class (C ''n) val run : vector bool ''n -> bool end
instance (C 2) let run v = v.[1] end
lemma p : forall v. run (v : vector bool ''n)"]
def later := lem_files% ["bad.lem" =>
"class (C ''n) val run : vector bool ''n -> bool end
lemma p : forall h v. if (h : vector bool ''n -> bool) v then run [|false;true|] else true
instance (C 2) let run v = v.[1] end"]
def shadow := lem_files% ["bad.lem" =>
"val first : forall ''w. ''w >= 1 => vector bool ''w -> bool
let first xs = xs.[0]
lemma p : forall first v. if (first : vector bool ''n -> bool) v then first (v : vector bool ''n) else v.[0]"]
def executable := lem_files% ["bad.lem" =>
"assert p : forall h v. if (h : vector bool ''n -> bool) v then true else true"]
def empty := lem_files% ["bad.lem" =>
"val first : forall ''w. ''w >= 1 => vector bool ''w -> bool
let first xs = xs.[0]
val nil : forall ''w. ''w = 0 => vector bool ''w -> bool
let nil xs = true
lemma p : forall v. if first (v : vector bool ''n) then nil (v : vector bool ''n) else true"]

def diagnose {ss} (input : Parsed ss) :=
  match link input .hol (usingPolicy := vectors) with
  | .ok _ => none
  | .error e => some e.message

theorem missing : diagnose freeWidth = some "missing dictionary for a varying class index" := by lem_rfl
theorem future : (diagnose later).isSome := by lem_rfl
theorem scope : (diagnose shadow).isSome := by lem_rfl
theorem assertion : diagnose executable = some "expected a sized lemma or theorem" := by lem_rfl
theorem disjoint : diagnose empty = some "no witness for claim ranges" := by lem_rfl

end
run_cmd do
  for n in [``Numeric.Source.normalizeApplication_eq, ``Conditional.Body.admits_iff, ``Conditional.Body.factory,
      ``Conditional.Body.ground_iff, ``Goal.conditional_nonempty, ``Goal.conditional_models_iff, ``proved, ``full, ``noHiddenRange,
      ``closed_true, ``missing, ``future, ``scope, ``assertion, ``disjoint] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Shallow.Sized.History.PolicyTests
