module

import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Alignment
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Notation
meta import Lean.Util.CollectAxioms

/-! # Pointwise comparison of polymorphic source functions and open claims -/

namespace Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.AlignmentTests
open Elaboration Core CrossTarget.Compound
open scoped Shallow
set_option maxRecDepth 32768

private def batch := lem_files% ["select.lem" => "
  val keep : forall 'a. 'a -> 'a
  let {hol} keep x = x
  let {isabelle} keep y = y
  val flag : bool -> bool
  let {hol} flag b = b
  let {isabelle} flag b = if b then false else true
  lemma same : forall p x. p (keep x)
  lemma different : forall p x. flag (p x)
  let later (x : bool) = x"]

private def link (isa : Bool) :=
  batch.standard (if isa then .isabelle else .hol) (by cases isa <;> lem_rfl)

private theorem types : (link false).development.world.types = (link true).development.world.types := by lem_rfl

private def key := ["Select", "keep"]
private def sig : Elaboration.Signature := ⟨["a"], .arr (.param 0) (.param 0)⟩
private def keep (isa : Bool) :=
  (public? (link isa) key sig 12).get (by cases isa <;> lem_rfl)
private def checked := (savedPair? [] types key).get (by lem_rfl)

example : (publicPair? (link false) (link true) checked sig 12).isSome := by lem_rfl
example : (publicPair? (link false) (link true) checked ⟨[], .arr .bool .bool⟩ 12).isNone := by lem_rfl

private theorem matched : HEq (denote (keep false)) (denote (keep true)) := by
  apply (registered_iff_denote (keep false) (keep true) (by lem_rfl)).mp
  rw [show (keep false).value.key = key by lem_rfl]
  exact ⟨checked⟩

private def original (isa same : Bool) :=
  Shallow.namedObligation (link isa).development ["Select", if same then "same" else "different"]
    (by cases same <;> cases isa <;> lem_rfl)

private def tree (isa same : Bool) :=
  (goal? (link isa) (original isa same).claim 12).get (by cases same <;> cases isa <;> lem_rfl)

private def test (same : Bool) :=
  sentence? [checked.val] types (original false same).claim.sentence (original true same).claim.sentence

private theorem aligned : HEq (Goal.value (tree false true)) (Goal.value (tree true true)) :=
  ((Goal.aligned_iff _ _ types).mp ((test true).get (by lem_rfl)).down).2

example : (test false).isNone := by lem_rfl

private theorem predicate (isa : Bool) : Shallow.curriedOrigin (original isa false).claim =
    (∀ (δ : TyEnv 1) (p : (δ 0).carrier → Bool) (x : (δ 0).carrier),
      (if isa then (if p x then false else true) else p x) = true) := by cases isa <;> lem_rfl

private theorem negative (isa : Bool) : ¬ ∀ δ ρ, Goal.value (tree isa false) δ ρ = true := by
  intro h
  have origin := (Development.obligation_origin _).mp ((Goal.holds_iff _).mpr h)
  have no := (predicate isa).mp ((Shallow.curriedOrigin_eq _).mpr origin) (fun _ => ⟨Bool, false⟩) (fun _ => isa) false
  cases isa <;> cases no

private def atDefault {w : World} {D : TypeModel} (e : w.types = D) (s : Sentence w.frag) :=
  letI := D
  let δ : TyEnv s.params := fun _ => ⟨Bool, false⟩
  s.body.eval (w.runtimeAt e) δ (fun i => ((s.ctx i).denote δ).point)

private theorem defaults {l r : World} (eq : l.types = r.types) {p q} (h : Aligned eq p q) :
    atDefault (w := l) rfl p = atDefault eq.symm q := by
  cases h with | intro same => exact same _ _

attribute [local irreducible] original

private theorem different : ¬ HEq (Goal.value (tree false false)) (Goal.value (tree true false)) := by
  intro eq
  have hh := (Goal.aligned_iff _ _ types).mpr ⟨by lem_rfl, eq⟩
  have left : atDefault (w := (link false).development.world) rfl (original false false).claim.sentence = false := by lem_rfl
  have right : atDefault types.symm (original true false).claim.sentence = true := by lem_rfl
  exact Bool.false_ne_true (left.symm.trans ((defaults types hh).trans right))

run_cmd do
  for n in [``Under.agree_iff, ``Goal.aligned_iff, ``registered_iff_denote, ``registered_iff_targets,
      ``publicPair?, ``matched, ``aligned, ``negative, ``different] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.AlignmentTests
