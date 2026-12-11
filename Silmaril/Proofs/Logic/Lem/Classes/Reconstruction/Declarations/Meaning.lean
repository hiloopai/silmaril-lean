module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Meaning

public section
namespace Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Proofs
open Core Indreln.Binders
open Elaboration (World Namespace Extension Component Rules Scope Publication Key)
open Development (InstallPolicy follow)

variable {w v : World} {ctx : Adapter.Context} {ns : Namespace} {d : Surface.Decl}
    {a : Source.ParsedInstance} {i : Index d} {m : Written d a i}
    {L : Language w} {xs : Adapter.Fields w (retained ctx a)}

theorem slot_none (x : Field L ctx ns d a xs i) : x.slot = none ↔ Omitted ctx a x.written.field := by
  obtain ⟨_, u | u⟩ := x
  · exact iff_of_false (fun h => by cases h) (fun h => h u.slot (congrArg Prod.fst u.same))
  · exact iff_of_true rfl u.omitted

theorem inactive (x : Inactive w ctx ns m) {T : TypeModel} (M : @Model T w.frag)
    (hd : M.reduct w.data = Data.model) (extra : Model Adapter.privateNames)
    (δ : TyEnv a.profile.spec.plain.arity) (ds : Env δ (a.profile.spec.domains Ty.param)) :
    ∃! z, Denotes (M.sum extra) (x.backend.instances.map (Entry.map Hom.left)) δ
      (a.profile.spec.arguments ds) x.term (fun j => j.elim0) z := by
  obtain ⟨u, _, ht⟩ := x.inserted
  have law : (M.sum extra).reduct (x.backend.map Hom.left).data = Data.model := by
    change M.reduct x.backend.data = Data.model
    rw [x.ops, hd]
  let ρ : Env δ a.profile.spec.ctx := extend (fun j => j.elim0) ds
  have hu := (ht.eval_iff law ρ _).mpr rfl
  have eq : (outer Fin.elim0 (a.profile.spec.domains Ty.param)).pull ρ = (fun j => j.elim0) :=
    funext fun j => j.elim0
  rw [eq] at hu
  exact ⟨_, hu, fun _ hv => hv.unique hu⟩

variable {t : Surface.Target} {D : TypeModel} {r : Rules} {inc : Component (Adapter.rules t) r D}
    {on : w.rules = some r} {f : Extension w v} {s : Scope} {p : Publication}

theorem slot (g : Factory inc on f s d p) (j : g.profile.cls.Field) :
    ∃! i, ∃ x : Active g.language (prior inc on s).context s.visible (g.rows i).written g.fields,
      (g.rows i).status = .inl x ∧ x.slot = j := by
  obtain ⟨i, hi⟩ := g.complete.2.2.1 j
  refine ⟨i, ?_, ?_⟩
  · cases e : (g.rows i).status with
    | inr u => simp [Field.slot, e] at hi
    | inl u => exact ⟨u, e, by simpa [Field.slot, e] using hi⟩
  · rintro k ⟨u, hu, eu⟩
    have hk : (g.rows k).slot = some j := by simp only [Field.slot, hu, eu]
    exact g.complete.2.2.2 k i (by rw [hk]; exact Option.some_ne_none _) (hk.trans hi.symm)

theorem pure (g : Evidence inc on f s d p) : Development.installs f = false := by
  cases g with
  | inl c => exact c.pure
  | inr b =>
    have pureStep {k : Key} {q : Scheme} {u : Body w.frag q}
        (h : Added w k q u f) : Development.installs f = false := by cases h; rfl
    exact pureStep b.added

variable (P : InstallPolicy) (C : Development.Contract w.frag)
    {N : Interpretation v.frag}

theorem equation {k : Key} {q : Scheme} {u : Body w.frag q} (h : Added w k q u f)
    (ok : N ∈ (follow P f C).admitted) :
    letI := N.types
    ∃ c : v.frag.Const q, v.lookup k = some ⟨q, c⟩ ∧ N.terms q c = u.value (N.terms.reduct f.hom) := by
  cases h with
  | mk _ x =>
    obtain ⟨found, eq⟩ := Development.after_definition P C u (.note (w.extend k q u) x) ⟨N, ok⟩
    exact ⟨_, found, eq⟩

theorem equations (g : Evidence inc on f s d p) (ok : N ∈ (follow P f C).admitted) : g.Equations N := by
  cases g with
  | inr x => exact equation P C x.added ok
  | inl a =>
    intro j
    obtain ⟨fresh, sym, found, saved⟩ := a.projections j
    exact ⟨sym, found, Standard.Denotation.stored P f C fresh found saved ok⟩

theorem factory (g : Factory inc on f s d p) (ok : N ∈ (follow P f C).admitted)
    (basis : g.language.Basis s.visible (N.reduct f.hom)) (model : Builtins w (N.reduct f.hom)) : g.Agrees N := by
  let _ := N.types
  obtain ⟨c, hc, eq⟩ := equation P C g.added ok
  refine ⟨basis, c, hc, fun i x _ δ ds => ?_⟩
  let M := N.terms.reduct f.hom
  erw [eq, packed, Term.value, eval_abstractArgs, Dictionary.get_pack M δ _ w.data model.1]
  exact congrFun (x.method.agrees (N.reduct f.hom) basis model δ) _

theorem registration (g : Registration inc on f s d p) (ok : N ∈ (follow P f C).admitted)
    (model : Standard.Denotation.HasData v N) : g.Agrees N := by
  let _ := N.types
  intro j
  obtain ⟨sym, found, eq⟩ := equations P C (.inl g) ok j
  refine ⟨sym, found, fun δ ds => ?_⟩
  erw [eq]
  exact Class.selector_eval _ j v.data N.terms model δ ds

theorem agrees (g : Evidence inc on f s d p) (ok : N ∈ (follow P f C).admitted)
    (basis : g.language.Basis s.visible (N.reduct f.hom)) (model : Builtins w (N.reduct f.hom)) : g.Agrees N := by
  cases g with
  | inr x => exact factory P C x ok basis model
  | inl x =>
    apply registration P C x ok
    let _ := N.types
    have hd : N.terms.reduct (w.data.comp f.hom) = Data.model := model.1
    rw [← Development.inclusion_hom P f C, (Development.inclusion P f C).data] at hd
    exact hd

theorem unique (g : Evidence inc on f s d p)
    (M : (Development.Signature.mk w C).Model) (basis : g.language.Basis s.visible M.val)
    (ops : Builtins w M.val) :
    ∃! N : (Development.Signature.mk v (follow P f C)).Model,
      N.val.reduct f.hom = M.val ∧ g.Agrees N.val := by
  let j := Development.inclusion P f C
  have bj := Development.no_install_bijective P f C (pure g)
  have e (x : (Development.Signature.mk v (follow P f C)).Model) :
      (j.reduct x).val = x.val.reduct f.hom := by
    exact congrArg (x.val.reduct ·) (Development.inclusion_hom P f C)
  obtain ⟨N, hN⟩ := bj.2 M
  have eq : N.val.reduct f.hom = M.val := (e N).symm.trans (congrArg Subtype.val hN)
  refine ⟨N, ⟨eq, agrees P C g N.property (eq ▸ basis) (eq ▸ ops)⟩, ?_⟩
  exact fun x hx => bj.1 (Subtype.ext ((e x).trans (hx.1.trans (eq.symm.trans (e N).symm))))

theorem designated (g : Evidence inc on f s d p) : g.Agrees (Development.runtime v) := by
  have hw : w.rules.isSome := by rw [on]; rfl
  have h : Development.runtime w ∈ (Development.fixed w).admitted := by
    rw [Development.fixed, Development.no_laws]; exact Set.mem_singleton _
  apply agrees Development.pinned (Development.fixed w) g ((Development.runtime_admitted f _).mpr h)
  · rw [Development.runtime_reduct]; exact g.language.runtime
  · rw [Development.runtime_reduct]; exact ⟨w.dataLaw hw, w.listsLaw hw⟩

theorem scheduled {ss} (b : CrossTarget.Spine t ss) (a : CrossTarget.Scheduled.Site b.world)
    (job : a ∈ CrossTarget.Scheduled.sites b.development.files)
    (g : Evidence b.classes a.rules a.install.extension a.scope a.decl a.pub)
    (P : InstallPolicy) (C : Development.Contract (World.start b.policy b.types).frag)
    (M : (Development.linked b.development P C).Model)
    (basis : g.language.Basis a.scope.visible (M.val.reduct a.through.hom))
    (ops : Builtins a.before (M.val.reduct a.through.hom)) :
    g.Agrees (M.val.reduct a.suffix.hom) := by
  obtain ⟨pre, h⟩ := Standard.Denotation.site_cut b.development job
  have hm : M.val ∈ (follow P b.development.files.extension C).admitted := M.property
  rw [h.contract] at hm
  let input := follow P pre C
  let after := follow P a.install.extension input
  have ok : M.val.reduct a.suffix.hom ∈ after.admitted := by
    rw [← Development.inclusion_hom P a.suffix after]
    exact ((Development.inclusion P a.suffix after).reduct ⟨M.val, hm⟩).property
  exact agrees P input g ok basis ops

end Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Proofs
