module

public import Silmaril.Logic.Lem.Indreln.Source.Mapped.Whole.Defs

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Mapped.Coverage.Proofs
open Core
open Elaboration (Frame World Scope Extension Publication)
open Reconstruction

variable {w v : World} {s : Scope} {ts : Surface.Targets} {rs : List Surface.Relation}
  {cs : List Surface.Rule} {p : Publication} {t : Surface.Target} {level : String → Nat}
  {span : Surface.Span} {r : Elaboration.Rules}

open Source.Coverage (ClauseTrees locate)

private theorem transported {a b : Frame} (eq : a = b) (xs : ClauseTrees a s.visible cs)
    (j : Source.Coverage.Slot cs) :
    let ys : ClauseTrees b s.visible cs := eq ▸ xs
    (ys j).1 = (xs j).1 ∧ HEq (ys j).2 (xs j).2 := by
  cases eq
  exact ⟨rfl, HEq.rfl⟩

theorem tree_at {f : Extension w v} {d : Surface.Decl} (u : Site t level f s ts rs cs p)
    (src : d.val = .relations ts rs cs) (i : Fin (Whole.operands d.val).length) :
    let x := u.installation src
    let col := u.group.clauseTrees (locate src i)
    x.plan i = .single col.1 ∧ HEq (x.trees i ()) col.2 := by
  obtain ⟨ctx, tr⟩ := transported u.same.symm u.group.clauseTrees (locate src i)
  exact ⟨congrArg Whole.Family.single ctx, (u.trees.operand src i ()).trans tr⟩

theorem member_slot {f : Extension w v} {d : Surface.Decl} (u : Site t level f s ts rs cs p)
    (src : d.val = .relations ts rs cs) (j : Fin rs.length) :
    ∃ i k, locate src i = ⟨k, none⟩ ∧ (u.group.clauses k).head.rel = j := by
  obtain ⟨_, mem, head⟩ := List.mem_map.mp (u.group.wf.2.2.2 j)
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp mem
  obtain ⟨i, pos⟩ := (Source.Coverage.locate_bijective src).2 ⟨k, none⟩
  exact ⟨i, k, pos, head⟩

private def primitives (a : Frame) : Prop :=
  letI := a.types
  a.runtime.reduct a.data = Data.model ∧ a.runtime.reduct a.lists = Lists.model

theorem laws {f : Extension w v} (u : Site t level f s ts rs cs p) :
    Laws (c := u.group.ctx) (runtimeMeaning u.group.ctx) := by
  have on : w.rules.isSome := by
    have := u.active
    cases hr : w.rules <;> simp_all
  have earlier : primitives w.frame := ⟨w.dataLaw on, w.listsLaw on⟩
  have here : primitives u.world.frame := u.same ▸ earlier
  let _ := u.world.types
  exact ⟨here.1, here.2, Reconstruction.Expression.Installed.realizes _ _⟩

private theorem runtime {x y : Frame} (h : x = y) :
    @Model.reduct x.types _ _ (Source.Coverage.transport h)
      (y.runtimeAt (congrArg Frame.types h.symm)) = x.runtime := by cases h; rfl

theorem batch {f : Extension w v} (u : Site t level f s ts rs cs p) :
    letI := u.world.types
    (v.runtimeAt u.types).reduct u.embed = u.world.runtime.sum (u.group.model u.full u.codecs) := by
  let _ := u.world.types
  have prev := f.runtimeAt_reduct (congrArg Frame.types u.same)
  have old := (congrArg (Model.reduct (Source.Coverage.transport u.same.symm)) prev).trans (runtime u.same.symm)
  have new := u.represents.choose_spec.choose_spec.1
  funext ty c
  cases c with
  | inl x => exact congrFun (congrFun old ty) x
  | inr x => exact congrFun (congrFun new ty) (.inr x)

theorem reduct {f : Extension w v} (u : Site t level f s ts rs cs p) {z : World} (later : Extension v z) :
    letI := u.world.types
    (z.runtimeAt (later.types_eq.trans u.types)).reduct (u.embed.comp later.hom) =
      u.world.runtime.sum (u.group.model u.full u.codecs) :=
  (congrArg (@Model.reduct u.world.types _ _ u.embed)
    (later.runtimeAt_reduct u.types)).trans (batch u)

theorem accepts_iff {f : Extension w v} (u : Site t level f s ts rs cs p) {z : World}
    (later : Extension v z) (x : Fact u.world.types u.group.sig Fin.elim0) :
    u.accepts later x = true ↔ Semantics.SOS.Derives (u.group.ground (runtimeMeaning u.group.ctx)) x := by
  let _ := u.world.types
  unfold Site.accepts
  rw [reduct u later]
  change Binders.applyPred _ (u.group.predicates u.full _ (.rel x.1) Fin.elim0) _ = true ↔ _
  rw [u.group.predicates_eq]
  change x.2 ∈ relations (characteristic u.group.denotes) x.1 ↔ _
  rw [relations_characteristic]
  exact (u.group.derives_iff (laws u) x.1 x.2).symm

theorem immediate (g : Scoped w s rs cs) (h : Meaning g.ctx) (X : Fact w.types g.sig Fin.elim0 → Bool)
    (x : Fact w.types g.sig Fin.elim0) :
    letI := w.types
    Silmaril.Semantics.SOS.immediate (g.ground h) (fun y => X y = true) x ↔
      ∃ k ρ, ((g.clauses k).body.tree g.lib).denote w.runtime Fin.elim0 (interpret (c := g.ctx) h X) ρ = true ∧
        (g.clauses k).conclusion.fact w.runtime Fin.elim0 h ρ = x := by
  let _ := w.types
  constructor
  · rintro ⟨q, ⟨k, ρ, ok, calls, head⟩, hx, all⟩
    exact ⟨k, ρ, (Body.tree_iff ..).mpr ⟨ok, calls.symm ▸ all⟩, head.trans hx⟩
  · rintro ⟨k, ρ, hp, head⟩
    obtain ⟨ok, all⟩ := (Body.tree_iff ..).mp hp
    exact ⟨⟨_, x⟩, ⟨k, ρ, ok, rfl, head⟩, rfl, all⟩

theorem aligned_iff {d : Surface.Decl} (f : Extension w v)
    (active : w.rules.map Elaboration.Rules.target = some t) :
    (∃ x : Whole.Installation (contract t level) f s d p, law t level x) ↔
      (policy t level).declaration w.frame s d p v.frame := by
  constructor
  · rintro ⟨_, ts, rs, cs, src, u, _⟩
    exact ⟨ts, rs, cs, u.world, u.group, u.full, u.codecs, src, u.selected, u.same,
      u.published, u.advertised, u.ordered, u.represents⟩
  · intro h
    obtain ⟨ts, rs, cs, prev, g, Q, C, src, sel, same, pub, ad, ord, rep⟩ := h
    let u : Site t level f s ts rs cs p := ⟨active, sel, pub, prev, same, g, ad, ord, Q, C, rep⟩
    exact ⟨u.installation src, ts, rs, cs, src, u, rfl⟩

theorem site (f : Extension w v) (active : w.rules.map Elaboration.Rules.target = some t)
    (h : (policy t level).declaration w.frame s ⟨span, .relations ts rs cs⟩ p v.frame) :
    Nonempty (Site t level f s ts rs cs p) := by
  obtain ⟨_, _, _, _, src, u, _⟩ := (aligned_iff f active).mpr h
  cases src
  exact ⟨u⟩

private theorem cases_of_authorized (own : Adapter.OwnsRelations r) (f : Extension w v)
    (hr : w.rules = some ((policy r.target level).union r rfl))
    (h : Authorized w v s ⟨span, .relations ts rs cs⟩ p) :
    Nonempty (Site r.target level f s ts rs cs p) ∨
      Adapter.Justified r.target w.frame s ⟨span, .relations ts rs cs⟩ p v.frame := by
  obtain ⟨a, ha, justified⟩ := h
  cases Option.some.inj (hr.symm.trans ha)
  rcases justified with ((ok | base) | ⟨args, nope | base, _⟩)
  · exact .inl (site f (by rw [hr]; rfl) ok)
  · exact .inr (own _ _ _ _ _ _ _ _ (.inl base))
  · exact nope.elim
  · exact .inr (own _ _ _ _ _ _ _ _ (.inr ⟨args, base⟩))

theorem nested (own : Adapter.OwnsRelations r) (hit : hasNested rs cs)
    (f : Extension w v) (hr : w.rules = some ((policy r.target level).union r rfl))
    (h : Authorized w v s ⟨span, .relations ts rs cs⟩ p) :
    Nonempty (Site r.target level f s ts rs cs p) := by
  exact (cases_of_authorized own f hr h).resolve_right fun base =>
    no_direct hit (Adapter.realized_of_justified base (.id v))

theorem ready (own : Adapter.OwnsRelations r) (f : Extension w v)
    (hr : w.rules = some ((policy r.target level).union r rfl))
    (h : Authorized w v s ⟨span, .relations ts rs cs⟩ p) :
    ∃ x : Whole.Installation (Whole.Contract.union (contract r.target level) Source.Coverage.contract)
      f s ⟨span, .relations ts rs cs⟩ p, Whole.Contract.Law.union (law r.target level) Source.Coverage.law x := by
  rcases cases_of_authorized own f hr h with ⟨⟨u⟩⟩ | base
  · let a := u.installation (d := ⟨span, .relations ts rs cs⟩) rfl
    exact ⟨a.left, a.left_matches ⟨ts, rs, cs, rfl, u, rfl⟩⟩
  · obtain ⟨b, hb⟩ := (Source.Coverage.aligned_iff f hr).mpr base
    exact ⟨b.right, b.right_matches hb⟩

theorem nested_matches (hit : hasNested rs cs) (on : w.rules = some r)
    {f : Extension w v} (x : Whole.Installation (Whole.Contract.union (contract t level) Source.Coverage.contract)
      f s ⟨span, .relations ts rs cs⟩ p) :
    Whole.Contract.Law.union (law t level) Source.Coverage.law x ↔
      ∃ u : Site t level f s ts rs cs p, (u.installation rfl).left = x := by
  constructor
  · rintro (⟨a, eq, _, _, _, src, u, ha⟩ | ⟨b, _, hb⟩)
    · cases src
      exact ⟨u, ha ▸ eq⟩
    · have direct := (Source.Coverage.aligned_iff f on).mp ⟨b, hb⟩
      exact (no_direct hit (Adapter.realized_of_justified direct (.id v))).elim
  · rintro ⟨u, rfl⟩
    exact .inl ⟨_, rfl, ts, rs, cs, rfl, u, rfl⟩

theorem source_nested (own : Adapter.OwnsRelations r) {D inputs path}
    (b : Elaboration.DevelopmentWith ((policy r.target level).union r rfl) D inputs)
    (src : Elaboration.InSources inputs path (.relations ts rs cs))
    (on : Elaboration.selected r.target ts) (hit : hasNested rs cs) :
    ∃ (s : Scope) (l : Surface.Span) (p : Publication) (w : World)
      (j : Elaboration.CheckedInstallation w s ⟨l, .relations ts rs cs⟩ p)
      (u : Site r.target level j.extension s ts rs cs p),
      s.path = path ∧ Elaboration.Job.install s ⟨l, .relations ts rs cs⟩ p ∈ b.files.jobs ∧
        Nonempty (Extension j.world b.world) ∧ Represents u.group u.full u.codecs b.world.frame := by
  obtain ⟨s, l, p, path, _, mem⟩ := b.adaptedJob src on rfl
  obtain ⟨w, j, tail, _⟩ := b.installed mem
  have hr := j.extension.rules_eq.symm.trans (tail.rules_eq.symm.trans b.files.extension.rules_eq)
  obtain ⟨u⟩ := nested own hit j.extension hr j.justified
  exact ⟨s, l, p, w, j, u, path, mem, ⟨tail⟩, u.represents.after tail⟩

theorem operands {file : Surface.File} (a : Chain.Run file) :
    Reconstruction.Whole.operands a.declaration.val = a.groups.flatMap (fun d => Reconstruction.Whole.operands d.val) := by
  change (a.groups.flatMap Chain.rules).flatMap (fun r => r.premise :: r.args) = _
  rw [List.flatMap_assoc]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro d mem
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp mem
  have h := a.active i
  unfold Chain.available at h
  split at h
  · rename_i rs cs hd
    simp only [Chain.rules, hd, Reconstruction.Whole.operands]
  · exact h.elim

end Silmaril.Logic.Lem.Indreln.Source.Mapped.Coverage.Proofs
