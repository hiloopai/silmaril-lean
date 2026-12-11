module

import Silmaril.Logic.Lem.CrossTarget.Compound.Variants
import Silmaril.Logic.Lem.CrossTarget.Examples.Defs
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Lean.Util.CollectAxioms

/-! # Relational checks on parsed Lem declarations and a counterexample -/

namespace Silmaril.Logic.Lem.CrossTarget.Compound.Tests
open scoped Shallow
open Core Elaboration
set_option maxRecDepth 32768

private def assemble {ss : Sources} (f : Shallow.Parsed ss)
    (h : (Standard.linkFiles .hol f.val).toOption.isSome)
    (i : (Standard.linkFiles .isabelle f.val).toOption.isSome)
    (ok : (compare (f.standard .hol h) (f.standard .isabelle i) true).toOption.isSome) :
    {b // CrossTarget.linkSources ss true = .ok b} :=
  let b := Linked.mk _ _ (Shallow.success _ ok).val.down
  ⟨b, (linkSources_iff b).mpr ⟨f.standard_ok h, f.standard_ok i⟩⟩

namespace Dictionary

private def files := lem_files% ["test.lem" => "
class (Check 'a) val p : 'a -> bool end
val foo [`pick`] : forall 'a. Check 'a => 'a -> bool
let {hol} foo x = p x
let {isabelle} foo y = p y
val flag : bool let {hol} flag = true let {isabelle} flag = false
lemma test: (forall v. if pick v then pick v else true)
lemma every: (forall v. pick v)
lemma diff: (forall v. if flag then true else pick v)"]

private def result := assemble files (by lem_rfl) (by lem_rfl) (by lem_rfl)
private def b := result.val
private theorem types : (world b.hol).types = (world b.isa).types :=
  ((b.typesEq? result.property).get (by lem_rfl)).down
attribute [local irreducible] b
private def prim := basis b types

private def verified := (Shallow.success (checkFinal b types prim ["Test", "pick"]) (by lem_rfl)).val
private def pairs := verified.pair :: prim

private def good := (named? b types pairs ["Test", "test"]).get (by lem_rfl)
attribute [local irreducible] good
private theorem both : good.hol.Holds ↔ good.isa.Holds := good.aligned.holds_iff
example : good.hol.claim.sentence.params = 1 ∧ good.hol.claim.sentence.depth = 2 :=
  ⟨by lem_rfl, by lem_rfl⟩
example : (named? b types prim ["Test", "test"]).isNone := by lem_rfl
example : (named? b types pairs ["Test", "diff"] 2).isNone := by lem_rfl

private def yes := Shallow.namedObligation b.hol.development ["Test", "diff"] (by lem_rfl)
private def no := Shallow.namedObligation b.isa.development ["Test", "diff"] (by lem_rfl)

-- The shared inputs include the free Check dictionary. Equal inputs
-- also cover the claim below whose validity differs by selection.
private theorem common : (checkBinders b.hol.development.obligations b.isa.development.obligations).isOk := by lem_rfl
example : (checkBinders [yes.claim] [no.claim, no.claim]).isOk = false := by lem_rfl

private def closed := lem_standard% (lem_files% ["test.lem" => "lemma diff : true"]) .isabelle
example : (checkBinders [yes.claim] closed.development.obligations).isOk = false := by lem_rfl

-- On HOL4 the guard always succeeds. On Isabelle a constant-false
-- implementation of the free dictionary method falsifies the claim.
private theorem positive : yes.Holds := by intro δ ρ; lem_rfl

private def sample {w : World} (q : Sentence w.frag) : Bool :=
  letI := w.types
  let δ : TyEnv q.params := fun _ => ⟨Bool, false⟩
  q.body.eval w.runtime δ fun i => ((q.ctx i).denote δ).point

private theorem sample_false {w : World} {q : Sentence w.frag}
    (bad : sample (w := w) q = false) : ¬q.holds (Development.runtime w) :=
  fun h => Bool.false_ne_true (bad.symm.trans (h _ _))

private theorem negative : ¬no.Holds := sample_false (w := world b.isa) (q := no.claim.sentence) (by lem_rfl)

private theorem targets (V : HOL4.FromLem.Family.Supply) :
    ((Development.hol4 V).I.obj b.hol.signature).Entails ∅ (HOL4.FromLem.Family.sentence V good.hol.claim.sentence) ↔
      (Development.isabelle.I.obj b.isa.signature).Entails ∅ (ToIsabelle.translate good.isa.claim.sentence) :=
  Aligned.targets (b := b) (x := good.hol) (y := good.isa) good.aligned V

-- Take the tautology as a premise. It cannot make an arbitrary
-- method true at every value, on either selection.
private def allValues := (named? b types pairs ["Test", "every"]).get (by lem_rfl)
attribute [local irreducible] allValues

private def impliesSelf {w : World} (p : Sentence w.frag) : Prop :=
  letI := w.types
  ∀ δ ρ, let z : Bool := p.body.eval w.runtime δ ρ; (if z then z else true) = true

private theorem tautology : good.hol.Holds := by
  lem_show (impliesSelf (w := world b.hol) allValues.hol.claim.sentence)
  have h (z : Bool) : (if z then z else true) = true := by cases z <;> rfl
  let _ := (world b.hol).types
  exact fun δ ρ => h (allValues.hol.claim.sentence.body.eval (world b.hol).runtime δ ρ)

private theorem fails : ¬allValues.hol.Holds :=
  sample_false (w := world b.hol) (q := allValues.hol.claim.sentence) (by lem_rfl)

private theorem refuted (V : HOL4.FromLem.Family.Supply) :
    ¬(Development.isabelle.I.obj b.isa.signature).Entails
      (ToIsabelle.translate '' Set.range (fun _ : Unit => good.isa.claim.sentence))
      (ToIsabelle.translate allValues.isa.claim.sentence) := by
  intro h
  have hol := (Named.entails (fun _ : Unit => good) allValues V).mpr h
  have e := (Development.hol4_entails b.hol.signature _ _ V).mpr hol
  apply fails
  apply e (Development.adaptedModel b.hol.development)
  rintro _ ⟨_, rfl⟩
  exact tautology

end Dictionary

-- Unused locals and phantom type parameters are still part of the judgment.
private def unused (n : Nat) (ty : Ty n) : Sentence World.initial.frag :=
  ⟨n, 1, fun _ => ty, .bool true⟩

example : (sentence? (l := World.initial) (r := World.initial) [] rfl (unused 0 .bool) (unused 0 .nat)).isNone :=
  by decide +kernel
example : (sentence? (l := World.initial) (r := World.initial) [] rfl (unused 1 .bool) (unused 0 .bool)).isNone :=
  by decide +kernel

-- Both local replays pass, but the right declaration ignores its dictionary.
private def refused {ss m} (b : CrossTarget.Linked ss m) (types : (world b.hol).types = (world b.isa).types) :=
  let name := ["Kept", "pick"]
  (b.checkFinal name).isOk && !(checkFinal b types (basis b types) name).isOk

private def kept := assemble Examples.kept (by lem_rfl) (by lem_rfl) (by lem_rfl)
private theorem distinct :
    refused kept.val ((kept.val.typesEq? kept.property).get (by lem_rfl)).down := by lem_rfl

namespace Ordering

-- The original type and ordering_match_2 from reMs Lem 3802cb04,
-- library/basic_classes.lem (see NOTICES/Lem/LICENSE).
private def files := lem_files% ["basic_classes.lem" => "
type ordering = LT | EQ | GT
assert ordering_match_2 : (match EQ with GT -> false | _ -> true end)
assert changed : (match LT with GT -> false | _ -> true end)"]

private def result := assemble files (by lem_rfl) (by lem_rfl) (by lem_rfl)
private def b := result.val
private theorem types : (world b.hol).types = (world b.isa).types :=
  ((b.typesEq? result.property).get (by lem_rfl)).down
attribute [local irreducible] b
private def pairs := basis b types ++ variants b types
private def key := ["Basic_classes", "ordering_match_2"]
private def test := (named? b types pairs key).get (by lem_rfl)
attribute [local irreducible] test
private theorem both : test.hol.Holds ↔ test.isa.Holds := test.aligned.holds_iff

-- Equal result and constructor scheme do not identify the tags.
example : (named? b types (basis b types) key).isNone := by lem_rfl
private def other := Shallow.namedObligation b.isa.development ["Basic_classes", "changed"] (by lem_rfl)
example : (sentence? pairs types test.hol.claim.sentence other.claim.sentence).isNone := by lem_rfl

end Ordering

namespace Saved

-- The pattern tests are required even though both source bodies use
-- exactly the same literals. The target-specific definition must fail.
private def files := lem_files% ["test.lem" => "
let neg x = match x with true -> false | false -> true end
val changed : bool -> bool
let {hol} changed x = x
let {isabelle} changed x = true
assert good : neg false
assert bad : neg true"]

private def result := assemble files (by lem_rfl) (by lem_rfl) (by lem_rfl)
private def b := result.val
private theorem types : (world b.hol).types = (world b.isa).types :=
  ((b.typesEq? result.property).get (by lem_rfl)).down
attribute [local irreducible] b
private def prim := basis b types ++ [patternPair b types (.boolEq true), patternPair b types (.boolEq false)]
private def neg := (savedPair? prim types ["Test", "neg"]).get (by lem_rfl)
example : (savedPair? (basis b types) types ["Test", "neg"]).isNone := by lem_rfl
example : (savedPair? prim types ["Test", "changed"]).isNone := by lem_rfl
example : (savedPair? prim types ["Test", "missing"]).isNone := by lem_rfl

private def good := (named? b types [neg.val] ["Test", "good"]).get (by lem_rfl)
private def bad := (named? b types [neg.val] ["Test", "bad"]).get (by lem_rfl)
private theorem yes : good.hol.Holds := by intro δ ρ; lem_rfl
private theorem no : ¬bad.hol.Holds :=
  Dictionary.sample_false (w := world b.hol) (q := bad.hol.claim.sentence) (by lem_rfl)

private theorem targets (V : HOL4.FromLem.Family.Supply) :
    ((Development.hol4 V).I.obj b.hol.signature).Entails ∅ (HOL4.FromLem.Family.sentence V bad.hol.claim.sentence) ↔
      (Development.isabelle.I.obj b.isa.signature).Entails ∅ (ToIsabelle.translate bad.isa.claim.sentence) :=
  Aligned.targets (b := b) (x := bad.hol) (y := bad.isa) bad.aligned V

private theorem refuted : ¬bad.isa.Holds := fun h => no (bad.aligned.holds_iff.mpr h)

end Saved

namespace Supplier
private def equal := lem_files% [
  "base.lem" => "class (Flag 'a) val flag : 'a -> bool end",
  "left.lem" => "open import Base instance (Flag bool) let flag x = true end",
  "client.lem" => "import Left let answer = Base.flag true assert test : answer",
  "right.lem" => "open import Base instance (Flag bool) let flag x = true end"]

private def audit {t ss} (hr : Standard.Linked t ss) :=
  ((Spine.standard hr).replay ["Client", "answer"]).toOption.map fun r =>
    (r.check.isOk, (expandedReplay? r 1).isSome)

private theorem same : audit (lem_standard% equal .hol) = some (false, true) := by lem_rfl
private theorem differs : audit (lem_standard% Examples.hidden .hol) = some (false, false) := by lem_rfl
example : audit (lem_standard% equal .isabelle) = some (false, true) := by lem_rfl
example : audit (lem_standard% Examples.hidden .isabelle) = some (false, false) := by lem_rfl

end Supplier

run_elab do
  for name in [``expandedReplay?, ``expanded_denotes, ``Supplier.same, ``Supplier.differs,
      ``checkBinders, ``MatchBinders.atSource, ``commonContext_iff, ``Aligned.targetsOf, ``Aligned.entailsOf, ``Dictionary.common,
      ``ofKey?, ``checkFinal, ``term?, ``sentence?, ``named?, ``Aligned.targets,
      ``Dictionary.both, ``Dictionary.positive, ``Dictionary.negative, ``Dictionary.targets, ``distinct,
      ``Named.atSource, ``Named.entails, ``Dictionary.refuted,
      ``move_agrees, ``nominal, ``constructors, ``variants, ``Ordering.both,
      ``symbols_agree, ``savedPair?, ``patternPair, ``Saved.yes, ``Saved.no,
      ``Saved.targets, ``Saved.refuted] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.CrossTarget.Compound.Tests
