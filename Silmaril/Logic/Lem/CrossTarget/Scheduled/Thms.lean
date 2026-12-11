module

public import Silmaril.Logic.Lem.CrossTarget.Scheduled.Check
public import Silmaril.Logic.Lem.CrossTarget.Scheduled.Shadow
public import Silmaril.Logic.Lem.CrossTarget.Replay.Thms
import Silmaril.Proofs.Logic.Lem.CrossTarget.Scheduled.Body
import Silmaril.Proofs.Logic.Lem.CrossTarget.Scheduled.View
import Silmaril.Proofs.Logic.Lem.CrossTarget.Scheduled.Shadow

/-! # Survival of installed definitions and conformance at two instance tables -/

public section
namespace Silmaril.Logic.Lem.CrossTarget.Scheduled
open Core Elaboration

variable {t : Surface.Target} {ss : Sources} {d : Spine t ss} {k : Key} {a : Origin d k}

/-- Every scheduled site is an actual installation job, including metadata-only declarations. -/
theorem Site.job_mem {t reg w fs out v} {sitesOf : Files t reg w fs out v} {a : Site v}
    (h : a ∈ sites sitesOf) : a.job ∈ sitesOf.jobs := Proofs.file_job _ h

theorem Origin.job (a : Origin d k) : a.site.job ∈ d.jobs :=
  Site.job_mem a.scheduled

theorem Origin.active (a : Origin d k) :
    InSources d.source.inputs a.site.scope.path a.site.decl.val ∧ Elaboration.active t a.site.decl.val := by
  obtain ⟨src, on, _⟩ := d.development.install_origin a.job
  rw [d.target_eq] at on
  exact ⟨src, on⟩

/-- Includes installations by non-class components. The frames can
use the final runtime restricted back to the original symbols. -/
theorem Site.policy (a : Site d.world) :
    d.policy.declaration a.through.reductFrame a.scope a.decl a.pub a.suffix.reductFrame ∨
    ∃ cs, d.policy.declarationStep a.before.frame a.scope a.decl a.pub a.suffix.reductFrame cs ∧
      ∀ c ∈ cs, c.Lowered (w := a.before) := Proofs.policy a

theorem Origin.fresh (a : Origin d k) : a.site.before.lookup k = none :=
  Proofs.fresh a

theorem Origin.lookup (a : Origin d k) : d.world.lookup k = some ⟨a.q.lower, a.final⟩ :=
  a.site.suffix.lookup a.found

theorem Origin.value (a : Origin d k) :
    d.world.runtimeAt a.site.suffix.types_eq _ a.final = a.site.after.runtime _ a.symbol :=
  congrFun (congrFun a.site.suffix.runtime_reduct _) a.symbol

theorem Origin.group (a : Origin d k) :
    d.world.inferred.lookup k = a.site.after.inferred.lookup k ∧
    d.finalInventory.context.inferred.lookup k = a.site.post.context.inferred.lookup k :=
  ⟨a.site.suffix.inferred_lookup a.found, a.grouped⟩

/-- The entire inventory except the ordered factories is unchanged. -/
theorem Site.latest_eq (a : Site d.world) :
    a.latest = {a.prior with context.factories := d.finalInventory.context.factories} :=
  Proofs.latest a

theorem Site.preceding (a : Site d.world) {c} (h : a.before.lookup k = some c) :
    a.updated.lookup k = some (c.map a.through.hom) := by
  change names a.through _ k = _
  rw [names, h]

theorem Site.hidden (a : Site d.world) (h : a.before.lookup k = none) (fresh : k ∉ a.addedKeys) :
    a.updated.lookup k = none := by
  change names a.through _ k = _
  simp only [names, h, ite_eq_right fresh]; rfl

theorem Site.installed (a : Site d.world) {rs} (h : Classes.Adapter.Installed a.updated a.latest.context.factories rs) :
    Classes.Adapter.Installed d.world d.finalInventory.context.factories rs := by
  rw [a.latest_eq] at h
  exact Proofs.installed a h

theorem Stored.map {w v : World} {s} {b : Body w.frag s} (h : Stored w k b) (e : Extension w v) :
    Stored v k (b.map e.hom) := Proofs.stored_map e h

/-- Original syntax, including global arguments and local dictionary
indices, survives even if the definition gets a preferred inline. -/
theorem Original.survives (o : Original a) : Stored d.world k o.transported :=
  Proofs.stored o

theorem Original.value (o : Original a) :
    letI := a.site.before.types
    d.world.runtimeAt a.site.through.types_eq _ a.final = o.body.term.value a.site.before.runtime :=
  Proofs.value o

/-- Successful original links satisfy separation. No stage of such
a link can introduce a callable symbol at a protected type-only key. -/
theorem origin_unavailable {sig} (checked : d.development.separated)
    (recorded : (k, sig) ∈ d.development.exports.unavailable) : origin? d k = none := by
  cases origin? d k with
  | none => rfl
  | some x => cases (d.development.noImplementation checked recorded x.site.suffix).1.symm.trans x.found

theorem Reading.installed {w : World} {x : Input a} {hr hd fuel} (r : Reading x w hr hd fuel) :
    ∃ rs, Classes.Adapter.Installed w (x.context w hr).factories rs := by
  cases r with | mk _ _ cert => cases cert with
    | direct h _ => obtain ⟨B, _, _, _, table, _⟩ := h; exact ⟨B.instances, table⟩
    | mixed _ table _ _ => exact table

/-- Two ordinary installations with matching ordered profiles can use
the existing common factory table for each shared dictionary goal. -/
theorem Original.aligned {t' : Surface.Target} {e : Spine t' ss} {b : Origin e k}
    (o : Original a) (p : Original b) (same : a.site.prior.context.factories = b.site.prior.context.factories) :
    Nonempty (Factories.Table a.site.before b.site.before a.site.prior.context.factories) := by
  obtain ⟨_, hl⟩ := o.body.installed
  obtain ⟨_, hr⟩ := p.body.installed
  exact Factories.aligned hl (same.symm ▸ hr)

theorem Original.finalInstalled (o : Original a) (r : o.Updated) :
    ∃ rs, Classes.Adapter.Installed d.world d.finalInventory.context.factories rs := by
  obtain ⟨_, h⟩ := r.installed
  exact ⟨_, a.site.installed h⟩

theorem Reading.meaning {w : World} {x : Input a} {hr hd fuel} (r : Reading x w hr hd fuel) :
    letI := w.types
    x.Meaning w hr r.mixed (r.term.value w.runtime) := Proofs.meaning r

/-- All type assignments and all local dictionaries, with the ordered
instances available when this definition was installed. -/
theorem Original.denotes (o : Original a) :
    o.source.Meaning a.site.before a.site.rules o.body.mixed (d.world.runtimeAt a.site.through.types_eq _ a.final) :=
  o.value.symm ▸ o.body.meaning

/-- Recover the existing mixed declaration semantics without assuming
that the class policy governs every value declaration. -/
theorem Original.realizes (o : Original a) (m : o.body.mixed = true) :
    Classes.Adapter.Realizes a.site.before a.site.scope a.site.decl a.site.prior
      d.world a.site.through.types_eq a.site.pub (.definition k a.q) :=
  Proofs.mixed o m

/-- Separate check of the same source in the same namespace with the
final factory list. Agreement is within this selection. -/
theorem Original.confirmed (o : Original a) (r : o.Updated) {passes keep} (h : (o.compare? r passes keep).isSome) :
    o.source.Meaning a.site.updated a.site.rules r.mixed (d.world.runtimeAt a.site.through.types_eq _ a.final) :=
  Proofs.confirmed o r h

section
open Classes
variable {F : Fragment} {n : Nat} {g : Classes.Goal n} {rs : List (Classes.Entry F)} {p : Evidence F g}

/-- Exact criterion at every node. No coherence or termination assumption. -/
theorem selected_iff (old : Selected rs p) (newer : List (Classes.Entry F)) :
    Selected (newer ++ rs) p ↔ ¬ Shadowed (newer ++ rs) p :=
  Proofs.selected old newer

theorem resolve_iff {G : Fragment} (f : Hom F G) (old : Selected rs p) (newer : List (Classes.Entry G)) {depth}
    (decided : Classes.resolve (newer ++ rs.map (Classes.Entry.map f)) depth g ≠ .exhausted) :
    Classes.resolve (newer ++ rs.map (Classes.Entry.map f)) depth g = .found (p.map f) ↔
      ¬ Shadowed (newer ++ rs.map (Classes.Entry.map f)) (p.map f) :=
  (Classes.resolve_iff decided).trans (selected_iff (old.map f) newer)

/-- Apply the criterion to the two actual loads on opposite sides of
a scheduled job, including any unimported later suppliers. -/
theorem Site.resolve_iff (a : Site d.world) {xs ys} {tree : Evidence a.before.frag g} {depth}
    (before : Classes.Adapter.Installed a.before a.prior.context.factories xs)
    (after : Classes.Adapter.Installed d.world d.finalInventory.context.factories ys)
    (old : Selected xs tree) (decided : Classes.resolve ys depth g ≠ .exhausted) :
    Classes.resolve ys depth g = .found (tree.map a.through.hom) ↔ ¬ Shadowed ys (tree.map a.through.hom) := by
  obtain ⟨zs, rfl⟩ := Proofs.factories a before after
  exact Scheduled.resolve_iff a.through.hom old zs decided

/-- Prepending cannot destroy derivability. When resolution finishes,
dictionary construction can still fail exactly at an unsupplied leaf. -/
theorem Site.rebuild (a : Site d.world) {xs ys} {tree : Evidence a.before.frag g} {depth}
    (before : Classes.Adapter.Installed a.before a.prior.context.factories xs)
    (after : Classes.Adapter.Installed d.world d.finalInventory.context.factories ys)
    (old : Selected xs tree) (decided : Classes.resolve ys depth g ≠ .exhausted) :
    ∃ q, Classes.resolve ys depth g = .found q ∧
      ∀ {m} {Γ : Ctx n m} (env : Classes.Given d.world.frag Γ),
        (Classes.synth ys depth env g).isSome ↔ ∀ i ∈ q.requirements, (env i).isSome := by
  obtain ⟨zs, rfl⟩ := Proofs.factories a before after
  exact Proofs.rebuild (old.map a.through.hom) zs decided

/-- With two selected trees even a search depth is unnecessary. -/
theorem Site.shadowed_iff (s : Site d.world) {xs ys} {g : Classes.Goal n}
    (before : Classes.Adapter.Installed s.before s.prior.context.factories xs)
    (after : Classes.Adapter.Installed d.world d.finalInventory.context.factories ys)
    {p : Evidence s.before.frag g} {q : Evidence d.world.frag g}
    (old : Selected xs p) (fresh : Selected ys q) :
    Shadowed ys (p.map s.through.hom) ↔ p.map s.through.hom ≠ q := by
  obtain ⟨zs, rfl⟩ := Proofs.factories s before after
  have h := selected_iff (old.map s.through.hom) zs
  exact ⟨fun bad eq => h.mp (eq.symm ▸ fresh) bad,
    fun ne => Classical.byContradiction fun safe => ne ((h.mpr safe).unique fresh)⟩

variable {m : Nat} {Γ : Ctx n m} {τ : Ty n}

/-- Only specialized uses in this term can invalidate retention. -/
theorem retains_iff (prior newer : List (Classes.Entry F)) (u : Term (Classes.source F) Γ τ) :
    Classes.Retains prior (newer ++ prior) u ↔ ¬ ShadowedUse prior (newer ++ prior) u :=
  Proofs.retains_iff prior newer u

theorem Site.retains_iff (s : Site d.world) {xs ys}
    (before : Classes.Adapter.Installed s.before s.prior.context.factories xs)
    (after : Classes.Adapter.Installed d.world d.finalInventory.context.factories ys)
    (u : Term (Classes.source d.world.frag) Γ τ) :
    Classes.Retains (xs.map (Classes.Entry.map s.through.hom)) ys u ↔
      ¬ ShadowedUse (xs.map (Classes.Entry.map s.through.hom)) ys u := by
  obtain ⟨zs, rfl⟩ := Proofs.factories s before after
  exact Scheduled.retains_iff _ zs u

/-- Reinterpret the original *typed* class body. When no specialized
use is shadowed, the final table gives exactly the installed value,
without a second resolution of source names or a search budget. -/
theorem Original.typedDenotes (o : Original a) (direct : o.body.mixed = false) {ys}
    (final : Classes.Adapter.Installed d.world d.finalInventory.context.factories ys) :
    letI := a.site.before.types
    let f := a.site.through.hom
    let N := d.world.runtimeAt a.site.through.types_eq
    ∃ (B : Backend a.site.before.frag) (u : Classes.Body (Classes.source a.site.before.frag) a.q.plain),
      Classes.Adapter.Installed a.site.before a.site.prior.context.factories B.instances ∧
      Classes.Adapter.Admitted a.site.before a.site.prior.context a.site.scope.visible o.source.rhs o.source.spec B a.q u ∧
      ∀ (δ : TyEnv a.q.plain.arity) (ds : Env δ (a.q.domains Ty.param)),
        let v := Curried.uncurry δ (a.q.domains Ty.param) a.q.plain.body (N _ a.final δ) ds
        Denotes a.site.before.runtime B.instances δ (a.q.arguments ds) u (fun i => i.elim0) v ∧
        (¬ ShadowedUse (B.instances.map (Classes.Entry.map f)) ys (u.map (Symbol.map f)) →
          ∀ x, Denotes N ys δ (a.q.arguments ds) (u.map (Symbol.map f)) (fun i => i.elim0) x ↔ x = v) :=
  Proofs.typedDenotes o direct final

/-- Apply the same criterion to the indexed search before restoring
ordinary Core factory arguments. This retains written tuple arity. -/
theorem grouped {extra ns ks shape} {e : Evidence (Grouping.origins F) ⟨g.cls, shape⟩}
    (a : Grouping.Table extra ns) (b : Grouping.Table rs ks)
    (old : Selected ks e) (restore : Grouping.Restores e p) (safe : ¬ Shadowed (ns ++ ks) e) :
    Grouping.Choice (extra ++ rs) shape p :=
  ⟨_, Proofs.append a b, e, (selected_iff old ns).mpr safe, restore⟩
end

end Silmaril.Logic.Lem.CrossTarget.Scheduled
