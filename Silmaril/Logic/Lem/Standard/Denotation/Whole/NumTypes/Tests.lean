module

import all Silmaril.Logic.Lem.Standard.Denotation.Whole.NumTypes.Thms
import Silmaril.Logic.Lem.Reconstruction.Whole.Supplement.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import Silmaril.Logic.Lem.Development.Targets.Equations.Instances
meta import Lean.Util.CollectAxioms

/-! # Original Num type headers and a qualified type in a later file -/

namespace Silmaril.Logic.Lem.Standard.Denotation.Whole.NumTypes.Tests
open Core Elaboration CrossTarget.Scheduled Reconstruction.Whole
open scoped Shallow
set_option maxRecDepth 60000

-- rems-project/lem 3802cb04, library/num.lem L123–217. The intervening
-- directives have separate contracts. See NOTICES/Lem/LICENSE.
private def files := lem_files% [
  "num.lem" => "type natural
type int
type integer
type int32
type int64
type rational
type real
type float64
type float32",
  "use.lem" => "import Num
val keep : Num.int32 -> Num.int32
let keep x = x"]

private def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol
private def plan (isa : Bool) :=
  (Shallow.success (Standard.prepare (target isa) files.val) (by cases isa <;> lem_rfl)).val
private def inc (isa : Bool) := Bundle.nominalComponent (plan isa) (fun _ => true)
private def hooks (isa : Bool) := (Recursion.Nominal.Mutual.Written.adapterFor (plan isa) (fun _ => true)).hooks
private def b (isa : Bool) := (files.link _ _ (hooks isa) (by cases isa <;> lem_rfl)).development

private def check (isa : Bool) :=
  (Bundle.ofInstall (reader (plan isa))).readerWith (plan isa) (inc isa) 32 (hooks isa)

private theorem covered (isa : Bool) : ((check isa).files? (b isa).files rfl rfl).isSome := by
  cases isa <;> lem_rfl

private theorem census (isa : Bool) :
    (sites (b isa).files).map (fun a => Development.installs a.install.extension) =
      [false, false, false, true, true, true, true, true, true] := by cases isa <;> lem_rfl

private theorem exports (isa : Bool) :
    (Standard.fixed.filter (·.modulePath == ["Num"])).all fun c =>
      let ns := publicNames (b isa).exports
      ns.typeAt ["Num", c.name] == some c &&
        decide (ns.typeBindingAt ["Num", c.name] = (publication c.name).typeBindings.lookup c.name) := by
  cases isa <;> lem_rfl

private theorem hasBatch (isa : Bool) : Development.installs (b isa).files.extension := by cases isa <;> lem_rfl

-- A different source path, an extra export, or an identity in
-- place of a batch must decline even when the carrier is available.
private theorem rejects (isa : Bool) :
    (sites (b isa).files).all fun a =>
      (header? a.install.extension {a.scope with path := ["Other"]} a.decl a.pub).isNone &&
      (header? a.install.extension a.scope a.decl {a.pub with values := ["extra"]}).isNone &&
      (!Development.installs a.install.extension || (header? (.id a.before) a.scope a.decl a.pub).isNone) := by
  cases isa <;> lem_rfl

attribute [local irreducible] plan b

open Development Development.Target VerifiedTargets
open Reconstruction.Expression.Read.Combined.Guarded (alignment)

section
universe u v
variable {B : Silmaril.Inst.Institution.{u, v, 0, 0, 1}} {c : Silmaril.Inst.Comorphism Core.institution B}
  (E : EquationCompiler c)
  {t r fs} (p : Prepared t) (d : DevelopmentWith r p.types fs)

private theorem justified (R : ReaderAt (alignment p NumTypes.law) (some r) p.types)
    (h : (R.files? d.files rfl rfl).isSome) (batch : installs d.files.extension) :
    Justified (alignment p NumTypes.law) NumTypes.meaning d freshReference := by
  have ready := ((R.files? d.files rfl rfl).get h).down
  intro a ha
  obtain ⟨i, ok⟩ := site_ready (b := d) ready a ha
  exact ⟨i, ok, fresh_linked d a i ok batch⟩

-- One target model solves the actual history, including the client's
-- definition, and interprets all nine types together.
private def Result : Prop :=
  let e := d.files.extension
  ∃ X : B.Mod (c.sig d.world.frag),
    let N : Interpretation d.world.frag := c.mod _ X
    E.Solves e X ∧ permitted freshReference e (Development.fixed (World.start r p.types)) (N.reduct (includeImports e)) ∧
    ∀ x T, Represents x T → Denotes N.types x

private theorem result (expands : c.ModelExpansive)
    (j : Justified (alignment p NumTypes.law) NumTypes.meaning d freshReference) : Result E p d := by
  let e := d.files.extension
  let w := World.start r p.types
  let C := Development.fixed w
  let M : (Development.Signature.mk w C).Model := ⟨runtime _, rfl, fun _ h => h.elim⟩
  have types : ∀ m ∈ C.admitted, w.types = m.types := fun _ h => congrArg Interpretation.types h.1.symm
  obtain ⟨I, ⟨ok, old, X, solves, same, _⟩, _⟩ := j.joint E expands C (fresh_bijective e C types) M
  let N : Interpretation d.world.frag := c.mod _ X
  have eq : restore e I = N := same ▸ (E.solves_iff e X).mp solves
  have earlier : N.reduct e.hom = M.val := eq ▸ old
  have retained : N.types = p.types := congrArg Interpretation.types earlier
  exact ⟨X, solves, same.symm ▸ ok, fun _ _ h => (h.denotes_iff N.types).mpr (retained.symm ▸ h.interpret p)⟩

private theorem allHeaders (isa : Bool) :
    Justified (alignment (plan isa) NumTypes.law) NumTypes.meaning (b isa) freshReference :=
  justified (plan isa) (b isa) (check isa) (covered isa) (hasBatch isa)

private theorem hol4Case : Result (hol4 HOL4.FromLem.Family.generated) (plan false) (b false) :=
  result _ _ _ (HOL4.FromLem.Family.lower_modelExpansive _) (allHeaders false)

private theorem isabelleCase : Result isabelle (plan true) (b true) :=
  result _ _ _ ToIsabelle.modelExpansive (allHeaders true)
end

private def single := lem_files% ["num.lem" => "type natural"]
private def scalar (isa : Bool) := single.standard (target isa) (by cases isa <;> lem_rfl)

-- A name in the visible scope alone does not force the operator on
-- arbitrary imports. Change just the distinguished point of natural.
private theorem counter {t reg w fs} (d : Build t reg w fs) (P : InstallPolicy)
    (plain : installs d.files.extension = false) :
    ∃ N : (Development.linked d P (Development.standard w)).Model, ¬ Denotes N.val.types "natural" := by
  let D := w.types.bind (head "natural") (fun _ _ => ⟨Nat, 1⟩)
  let M : (Development.Signature.mk w (Development.standard w)).Model :=
    ⟨generic w D, ⟨D, rfl⟩, fun _ h => h.elim⟩
  obtain ⟨N, hn⟩ := (no_install_bijective P d.files.extension _ plain).2 M
  have ty : N.val.types = D := congrArg (fun m => m.val.types) hn
  refine ⟨N, fun h => ?_⟩
  have alg := (Represents.natural.denotes_iff _).mp h
  rw [ty] at alg
  unfold D at alg
  rw [TypeModel.bind_self] at alg
  have bad := congrFun (congrFun alg Fin.elim0) Fin.elim0
  exact Nat.one_ne_zero (eq_of_heq (HOL.Pointed.mk.inj bad).2)

private abbrev start (isa : Bool) := World.start (scalar isa).prepared.rules (scalar isa).prepared.types

private theorem scalarOnly (isa : Bool) (P : InstallPolicy) :
    let d := (scalar isa).development
    ((sites d.files).map fun a => (header? a.install.extension a.scope a.decl a.pub).isSome) = [true] ∧
    (publicNames d.exports).typeAt ["Num", "natural"] = some (head "natural") ∧
    ∃ N : (Development.linked d P (Development.standard (start isa))).Model, ¬ Denotes N.val.types "natural" := by
  exact ⟨by cases isa <;> lem_rfl, by cases isa <;> lem_rfl, counter _ P (by cases isa <;> lem_rfl)⟩

run_elab do
  for name in [``reader, ``site_ready, ``fresh_types, ``fresh_admitted_types, ``Represents.interpret, ``Represents.denotes_iff,
      ``Header.typed, ``Header.installs_iff, ``Header.meaning_iff, ``Header.inputs_iff, ``Header.linked_iff, ``fresh_input, ``pinned_input,
      ``fresh_linked, ``pinned_linked, ``covered, ``census, ``exports, ``rejects, ``allHeaders, ``hol4Case, ``isabelleCase, ``scalarOnly] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.Standard.Denotation.Whole.NumTypes.Tests
