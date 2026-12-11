module

import Silmaril.Logic.Lem.Directives.Family.Whole.Thms
import all Silmaril.Logic.Lem.Directives.Family.Tests
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # A complete two-file link and a well-typed but impossible coverage promise -/

namespace Silmaril.Logic.Lem.Directives.Family.WholeTests
open Core Tests Development.Target
open scoped Shallow
set_option maxRecDepth 65536

private def flags : AtSite .hol a := installation (by lem_rfl) (by lem_rfl) (by lem_rfl)

private theorem flagLaw : law .hol flags := @model

private theorem allSites : CrossTarget.Scheduled.sites b.files = [a] := by lem_rfl

private theorem ready : ∀ s ∈ CrossTarget.Scheduled.sites b.files,
    (s.decl.val matches .directive (.patternMatch ..)) → ∃ i : AtSite .hol s, law .hol i := by
  simp only [allSites, List.forall_mem_singleton]
  exact fun _ => ⟨flags, flagLaw⟩

private theorem complete : Reconstruction.Whole.ChainReady (alignment .hol) (Reconstruction.eraseBuild b).chain :=
  (ready_iff b rfl).mpr ready

open Reconstruction.Whole (BatchTree GoalTree)

private theorem tree : ∃ x : BatchTree (profile .hol) .hol files.val (Reconstruction.eraseBuild b),
    x.Matches (alignment .hol) :=
  (Reconstruction.Whole.build_ready_iff b).mp complete

-- The sole syntactic goal in a whole matching tree is the selected claim.
-- Interpret its conditionals independently in the preceding standard model.
private theorem goal (x : BatchTree (profile .hol) .hol files.val (Reconstruction.eraseBuild b))
    (h : x.Matches (alignment .hol)) :
    ∀ g ∈ Reconstruction.Whole.goals b x h,
      g.Holds (Development.runtime g.claim.origin) (fun _ => Reconstruction.Expression.noForms) := by
  intro g hg
  have found : g.claim ∈ (Reconstruction.Whole.goals b x h).map GoalTree.claim := List.mem_map.mpr ⟨g, hg, rfl⟩
  erw [Reconstruction.Whole.goals_eq b x h, original.1, List.mem_singleton] at found
  have active : g.claim.origin.rules.isSome := by
    rw [← g.claim.extension.rules_eq, b.files.extension.rules_eq]
    rfl
  have ok : g.Realized (Development.runtime g.claim.origin) (fun _ => Reconstruction.Expression.noForms) :=
    ⟨g.claim.origin.dataLaw active, g.claim.origin.listsLaw active, by intro _ _ _ _ op; cases op⟩
  apply (g.origin_iff _ _ ok).mp
  rw [found]
  intro δ ρ
  lem_rfl

private theorem noFresh (P : Development.InstallPolicy) (C : Development.Contract a.before.frag) :
    Function.Bijective (Development.inclusion P a.install.extension C).reduct :=
  bijective flags P C

open Silmaril.Inst (Comorphism)
universe U V
variable {B : Silmaril.Inst.Institution.{U, V, 0, 0, 1}} {c : Comorphism Core.institution B}

private theorem singleTarget (E : EquationCompiler c) (cover : c.ModelExpansive) :
    ∃ X : B.Mod (c.sig b.world.frag), E.Solves b.files.extension X ∧
      c.mod b.world.frag X = Development.runtime b.world ∧
      (certificate flags).Obligations a.through.hom E X ∧
      ∀ row ∈ goals c b, (B.I.obj _).Sat X row.2 := by
  obtain ⟨X, hs, hi, _⟩ := (batch_iff E b rfl cover).mp tree
  obtain ⟨x, h⟩ := tree
  exact ⟨X, hs, (E.runtime_iff b X).mpr ⟨hs, hi⟩, (law_iff E b X hs hi flags).mp flagLaw,
    (goals_iff E b rfl x h X hs hi).mpr (goal x h)⟩

-- Keep every checked ordinary definition but change the imported conditional.
namespace Changed
open Standard.VerifiedTargets
local instance : TypeModel := .unit

private def data : Core.Model Data.fragment
  | _, .cond, _ => fun _ x _ => x
  | s, op, δ => Data.model s op δ

private def start := Elaboration.World.start (rules .hol) .unit
private def initial : Interpretation start.frag :=
  ⟨.unit, (data.sum Lists.model).sum ((rules .hol).basis .unit).implementation⟩
private def inputs : Interpretation (Imports b.files.extension) :=
  (show start.frag = Imports b.files.extension by lem_rfl) ▸ initial
private def alternate := restore b.files.extension inputs
private def before := alternate.reduct a.through.hom

local instance : TypeModel := a.before.types
private def tbl : @Model a.before.types a.before.frag :=
  (show before.types = a.before.types by lem_rfl) ▸ before.terms
private theorem atSite : before = ⟨a.before.types, tbl⟩ := by lem_rfl

private theorem same : q.make τ tbl Fin.elim0 = q.make τ M Fin.elim0 := by
  funext p
  rw [one τ Fin.elim0 p]
  lem_rfl

private theorem different : (q.elim τ has .bool).value tbl Fin.elim0 = ignoresDefault := by
  lem_rfl

private theorem invalid : ¬ (certificate flags).Uniform before := by
  intro h
  rw [atSite] at h
  have ok := ((h τ Fin.elim0 .bool).2 cp has).2
  change (L τ).OnMiss Fin.elim0 (q.make τ tbl Fin.elim0)
    ((q.elim τ has .bool).value tbl Fin.elim0) at ok
  rw [same, different] at ok
  exact default_independent.2 ok

private theorem hits {n} (σ : Fin q.params.length → Ty n) (δ : TyEnv n) (r : Ty n) :
    (L σ).OnConstructors δ (q.make σ tbl δ) ((q.elim σ has r).value tbl δ) := by
  intro p bs alt
  rw [one σ δ p]
  lem_rfl

private theorem obstruction (E : EquationCompiler c) (cover : c.ModelExpansive) :
    ∃ X : B.Mod (c.sig b.world.frag), E.Solves b.files.extension X ∧
      (∀ {n} (σ : Fin q.params.length → Ty n) r row, row ∈ q.hits σ has a.through.hom r E.emit →
        (B.I.obj _).Sat X row.2) ∧ ¬ (certificate flags).Obligations a.through.hom E X := by
  obtain ⟨X, eq⟩ := cover _ alternate
  change c.mod _ X = alternate at eq
  have adm := (restore_free b.files.extension inputs).1
  change alternate ∈ _ at adm
  rw [← eq] at adm
  refine ⟨X, ((E.admitted_iff _ _ _ X).mp adm).1, ?_, ?_⟩
  · intro n σ r
    apply (q.hits_iff σ has a.through.hom r E X).mpr
    rw [eq, ← before, atSite]
    exact fun δ => hits σ δ r
  rw [Checked.obligations_iff, eq]
  exact invalid

end Changed

namespace Bad

private def src := lem_files% ["bad.lem" => "let active = true
declare pattern_match exhaustive bool = [active]"]

private def build := (lem_link% src with (rules .hol) TypeModel.unit (adapter .hol .unit).hooks).development
private def site := (CrossTarget.Scheduled.sites build.files)[0]'(by decide +kernel)
private def promise : AtSite .hol site := installation (by lem_rfl) (by lem_rfl) (by lem_rfl)

private def family := certificate promise
private def subst : Fin family.params.length → Ty 0 := fun _ => .bool
private abbrev l := family.atTypes subst

private theorem cannotCover (A : Interpretation site.before.frag) : ¬ family.Uniform A := by
  intro h
  let _ := A.types
  have surj := (h subst Fin.elim0 .bool).1.2 (by lem_rfl)
  let b : Bool ≃ Val Fin.elim0 l.carrier := Equiv.cast (by lem_rfl)
  obtain ⟨x, hx⟩ := surj (b false)
  obtain ⟨y, hy⟩ := surj (b true)
  have singleton (u v : l.Payload (D := A.types) Fin.elim0) : u = v := by
    obtain ⟨i, us⟩ := u
    obtain ⟨j, vs⟩ := v
    have len : family.paths.length = 1 := by lem_rfl
    have same : j = i := by apply Fin.ext; omega
    cases same
    let first : Fin family.paths.length := ⟨0, by omega⟩
    have ix : i = first := by apply Fin.ext; omega
    have zero : l.count i = 0 := by rw [ix]; lem_rfl
    exact congrArg (fun ts => (⟨i, ts⟩ : l.Payload (D := A.types) Fin.elim0))
      (funext fun j => (j.cast zero).elim0)
  rw [singleton x y] at hx
  exact Bool.false_ne_true (b.injective (hx.symm.trans hy))

private theorem impossible (E : EquationCompiler c) (X : B.Mod (c.sig build.world.frag)) :
    ¬ ∃ i : AtSite .hol site, (certificate i).Obligations site.through.hom E X := by
  rintro ⟨i, h⟩
  exact cannotCover _ (((certificate i).obligations_iff site.through.hom E X).mp h)

private theorem noTree :
    ¬ ∃ x : BatchTree (profile .hol) .hol src.val (Reconstruction.eraseBuild build),
      x.Matches (alignment .hol) := by
  intro h
  obtain ⟨X, _, _, all⟩ := (batch_iff hol build rfl Lem.ToHOL.lower_modelExpansive).mp h
  exact impossible hol X (all site (List.getElem_mem _) (by lem_rfl))

end Bad
end Silmaril.Logic.Lem.Directives.Family.WholeTests
