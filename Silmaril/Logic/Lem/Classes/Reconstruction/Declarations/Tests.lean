module

import Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Examples
import all Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Pinned
import Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Replay
import Silmaril.Logic.Lem.Reconstruction.Whole.Standard
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Lean.Util.CollectAxioms

/-! # Source identity, concrete selection and the declaration proof boundary -/

namespace Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Tests
open Declarations.Examples CrossTarget
open scoped Shallow
set_option maxRecDepth 16384

private def useSites := lem_files% [
  "use.lem" => "open import Base Client
    assert a : test true
    assert b : test false
    assert c : keep true
    assert d : keep false"]

private def useProject (isa : Bool) := useSites.resume (project isa) (by cases isa <;> lem_rfl)

theorem use_values (isa : Bool) :
    (useProject isa).development.claims.map Elaboration.Claim.run = [true, false, true, false] := by
  cases isa <;> lem_rfl

open Lem.Reconstruction Lem.Reconstruction.Expression.Read.Combined in
theorem client_coverage (isa : Bool) :
    let b := useProject isa
    ∃ x : Whole.BatchTree (Guarded.profile b.prepared (contract b.prepared.classes))
      b.prepared.rules.target b.source.inputs (eraseBuild b.development),
      x.Matches (Guarded.alignment b.prepared (law b.prepared.classes)) :=
  (Guarded.reader _ (installReader (useProject isa).prepared) 512).covers _ rfl rfl (by cases isa <;> lem_rfl)

-- A different class call agrees on both Boolean inputs, but does
-- not have the dictionary evidence of the issued factory.
private def changed := lem_files% ["client.lem" => "instance (E bool) let test x = keep x end"]

private def comparison (isa : Bool) : Option (Bool × Bool) := do
  let b := project isa
  let some a := (Scheduled.sites (Spine.standard b).development.files).getLast? | none
  let file ← changed.val.head?
  let alt ← file.decls.head?
  let d := { a.decl with val := alt.val }
  let info := prior b.prepared.classes a.rules a.scope
  return ((info.readInstance a.scope.visible 512 d).isOk,
    (standard? b.prepared a.rules a.types a.install.extension a.scope d a.pub).isSome)

theorem refuses (isa : Bool) : comparison isa = some (true, false) := by cases isa <;> lem_rfl

private def raw := lem_files% ["helpers.lem" => "
val idBool : bool -> bool
let inline idBool x = x
class (Test 'a)
  val pick : 'a -> bool
end
instance (Test bool)
  let pick x = idBool x
end
"]

private def expanded (isa : Bool) :=
  let b := raw.standard (target isa) (by cases isa <;> lem_rfl)
  (Scheduled.sites (Spine.standard b).development.files).getLast?.map fun a =>
    match scheduled? b a with
    | some (.inr g) => (g.language matches .expanded ..)
    | _ => false

theorem read_expansion (isa : Bool) : expanded isa = some true := by cases isa <;> lem_rfl

-- Check the shared installation callback at every selected source cut,
-- including the imports, and recover the corresponding source equations.
open Lem.Reconstruction.Whole (Bundle)

private def Checked {t r ss} (p : Standard.Prepared t) (inc : Elaboration.Component p.rules r p.types)
    (hooks : Elaboration.Hooks (some r) p.types) (b : Elaboration.SourceDevelopmentWith r p.types ss) : Prop :=
  let d := Spine.ofCombined p inc hooks b
  ∀ a ∈ declarations b,
    ((Bundle.classesWith p inc 512 hooks).install (a.rules (d := d)) (a.types (d := d)) a.install).isSome ∧
    ∃ g, scheduledWith? p inc b a (hooks := hooks) = some g ∧
      g.Agrees ((Development.runtime b.development.world).reduct a.suffix.hom)

private theorem checked {t r ss} (p : Standard.Prepared t) (inc : Elaboration.Component p.rules r p.types)
    (hooks : Elaboration.Hooks (some r) p.types) (b : Elaboration.SourceDevelopmentWith r p.types ss)
    (ok : (observedWith p inc hooks b).all Option.isSome) : Checked p inc hooks b := fun a ha =>
  let g := evidenceAt p inc hooks b ok a ha
  have got : scheduledWith? p inc b a (hooks := hooks) = some g := (Option.some_get _).symm
  ⟨(congrArg Option.isSome (ite_eq_left (List.mem_filter.mp ha).2)).trans
      (Option.isSome_map.trans (congrArg Option.isSome got)), g, got,
    by rw [Development.runtime_reduct]; exact g.designated⟩

open Recursion.Nominal in
theorem binary_methods (isa : Bool) :
    let p := Binary.Classes2.prepared isa
    Checked p (Binary.Classes2.std isa) (Binary.adapter p).hooks (Binary.Classes2.source isa) :=
  checked _ _ _ _ (by rw [Pinned.classes2]; rfl)

theorem target_methods (isa : Bool) :
    let b := Adapter.TargetValues.project isa
    Checked b.prepared (.refl _) b.prepared.hooks b.source :=
  checked _ _ _ _ (by change (observed _).all _ = true; rw [Pinned.classes3]; cases isa <;> rfl)

run_elab do
  for name in [``installReader, ``covered_iff, ``matched_iff, ``Method.lowers, ``Method.agrees, ``Inactive.denotes, ``Factory.written_once,
      ``Factory.active_once, ``Factory.equation, ``Evidence.designated, ``Evidence.unique, ``bijective,
      ``Evidence.equations, ``interprets, ``source_equations, ``scheduled, ``linked, ``covers, ``permutation,
      ``Replay.imports_eq, ``Replay.convert_eq, ``Replay.numerals_eq, ``Replay.adapter_eq, ``Replay.read,
      ``Pinned.classes2, ``Pinned.classes3, ``evidenceAt, ``binary_methods, ``target_methods,
      ``Pinned.selected, ``client_coverage, ``read_expansion, ``use_values, ``refuses] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} uses unexpected axiom {ax}"

end Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Tests
