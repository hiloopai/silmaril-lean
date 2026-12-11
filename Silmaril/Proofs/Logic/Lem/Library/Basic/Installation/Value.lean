module

public import Silmaril.Logic.Lem.Library.Basic.Installation.Defs
public import Silmaril.Logic.Lem.Development.Targets.Equations.Thms

namespace Silmaril.Logic.Lem.Library.Basic.Installation.Proofs
open Core Elaboration Development Standard.Denotation CrossTarget.Scheduled

variable {w v : World} {f : Extension w v} {s : Scope} {d : Surface.Decl} {p : Publication}
  (a : Binding f s d p)

public theorem pairRule {t} (x : Reconstruction.Whole.Installation (Pair.contract t) f s d p)
    (h : Pair.law t x) : (rules t).declaration w.frame s d p v.frame := by
  obtain ⟨on, ⟨u⟩, fresh⟩ := x.authorized
  simp only [World.vacant, Bool.and_eq_true, Option.isNone_iff_eq_none] at fresh
  have effect : Unavailable.Effect t s d.val (pairSite u.sig) := by
    rw [u.written, pairSite, ← u.spelled]; exact .spec u.typed
  cases h
  exact ⟨on, u.published.symm ▸ .unavailable u.spec ⟨effect, u.scheme, fresh.1⟩⟩

private theorem eval (N : Interpretation w.frag) (data : HasData w N) (δ : TyEnv 1) (x y : (δ 0).carrier) :
    @Term.value _ N.types _ _ N.terms (structural a.lib a.full) δ x y = a.probe N δ x y := by
  have h := a.data
  let _ := N.types
  have cond := congrFun (congrFun data _) Data.Sym.cond
  let q := letI := w.types; a.full.hom
  let m := letI := w.types; a.lib.data.hom
  change N.terms _ (q _ .all) (fun _ => (Sugar.setTy (.param 0)).denote δ)
    (fun (k : (δ 0).carrier → Bool) => N.terms _ (m _ .cond) (fun _ => Ty.bool.denote δ) (k x) (k y) true) = _
  change m = w.data at h
  change N.terms _ (w.data _ .cond) = Data.model _ .cond at cond
  rw [h, cond]; rfl

public theorem reference (δ : TyEnv 1) (x y : (δ 0).carrier) :
    a.probe (runtime w) δ x y = true ↔ x = y := by
  let _ := w.types
  have data : HasData w (runtime w) := show w.runtime.reduct w.data = Data.model from a.data ▸ a.lib.data.agrees
  rw [← eval a _ data]
  exact structural_law a.lib a.full δ x y

public theorem full (N : Interpretation w.frag)
    (h : (N.reduct a.quantifier).terms = @Indreln.Compile.quantifierModel N.types) : a.agrees N := by
  intro δ x y
  let _ := w.types
  have old := congrFun (congrFun a.full.agrees _) Indreln.Compile.Quantifier.all
  have cur := congrFun (congrFun h _) Indreln.Compile.Quantifier.all
  have eq : N.terms _ (a.quantifier _ .all) = w.runtime _ (a.quantifier _ .all) := cur.trans old.symm
  unfold Binding.probe
  rw [eq]; rfl

private theorem issued {u z : World} {e : Extension u z} {pre : Extension u w} (post : Extension v z)
    {k sc} {b : Body w.frag sc} (step : Numbers.Installation.Defines k b f)
    (cut : Cut e pre (f.comp post)) (P : InstallPolicy) (C : Contract u.frag)
    {N : Interpretation z.frag} (h : N ∈ (follow P e C).admitted) :
    letI := N.types
    ∃ c, z.lookup k = some ⟨sc, c⟩ ∧ N.terms _ c = b.value (N.reduct (f.comp post).hom).terms := by
  cases step
  exact ⟨post.hom _ (.inr .fresh), post.lookup (ite_eq_left rfl), cut.defined P C h⟩

private theorem atCut {u z : World} {e : Extension u z} {pre : Extension u w} (post : Extension v z)
    (cut : Cut e pre (f.comp post)) (P : InstallPolicy) (C : Contract u.frag)
    {N : Interpretation z.frag} (h : N ∈ (follow P e C).admitted) (data : HasData z N) :
    Correct z N ↔ a.agrees (N.reduct (f.comp post).hom) := by
  obtain ⟨c, found, value⟩ := issued post a.defines cut P C h
  let M := N.reduct (f.comp post).hom
  have probe (δ : TyEnv 1) (x y : (δ 0).carrier) : N.terms _ c δ x y = a.probe M δ x y := by
    rw [value]; exact eval a M ((data_iff _ _).mpr data) δ x y
  constructor
  · rintro ⟨b, hit, ok⟩ δ x y
    cases eq_of_heq (Sigma.mk.inj (Option.some.inj (hit.symm.trans found))).2
    exact (probe δ x y).symm.trans (Bool.eq_iff_iff.mpr ((ok δ x y).trans (reference a δ x y).symm))
  · intro agree
    refine ⟨c, found, fun δ x y => ?_⟩
    exact (Bool.eq_iff_iff.mp ((probe δ x y).trans (agree δ x y))).trans (reference a δ x y)

open Standard.VerifiedTargets in
public theorem valid (P : InstallPolicy) : Whole.Meaning.Valid meaning P :=
  fun _ I _ data a =>
    atCut a (.id _) (pre := .id _) ⟨rfl, fun _ _ => rfl⟩ _ _ (restore_free _ I).1 data

variable {t : Surface.Target} {reg : Registry} {fs : List Surface.File}
  (b : Build t reg w fs) {z : Site b.world} (mem : z ∈ sites b.files)
  (g : Binding z.install.extension z.scope z.decl z.pub)

include mem in
public theorem recorded (x : Reconstruction.Whole.Installation (Pair.contract t)
    z.install.extension z.scope z.decl z.pub) :
    ∃ sig, sig.scheme = Op.pairBy.scheme ∧ (Op.pairBy.key, sig) ∈ b.exports.unavailable := by
  obtain ⟨a⟩ := x.authorized.2.1
  obtain ⟨_, _, _, _, _, _, issued⟩ := b.unavailableSpec (Site.job_mem mem)
    (x := Op.pairBy.name) (ascii := none) (sig := a.sig) (congrArg Publication.unavailable a.published)
  exact ⟨a.sig, a.scheme, by simpa [Scope.key, Op.key, a.owner] using issued⟩

include mem in
public theorem linked (P : InstallPolicy) (C : Contract w.frag) {N : Interpretation b.world.frag}
    (h : N ∈ (follow P b.files.extension C).admitted) (data : HasData b.world N) :
    Correct b.world N ↔ g.agrees (N.reduct z.through.hom) := by
  obtain ⟨_, cut⟩ := site_cut b mem
  exact atCut g _ cut P C h data

universe u v
open Development.Target Standard.VerifiedTargets in
include mem in
public theorem target {B : Silmaril.Inst.Institution.{u, v, 0, 0, 1}}
    {k : Silmaril.Inst.Comorphism Core.institution B} (E : EquationCompiler k)
    (X : B.Mod (k.sig b.world.frag)) (eqs : E.Solves b.files.extension X)
    (data : HasData b.world (k.mod _ X)) :
    Correct b.world (k.mod _ X) ↔ g.agrees ((k.mod _ X).reduct z.through.hom) := by
  let ext := b.files.extension
  have h := (restore_free ext ((k.mod _ X).reduct (includeImports ext))).1
  rw [(E.solves_iff ext X).mp eqs] at h
  exact linked b mem g _ _ h data

include mem g in
public theorem designated : Op.structural.Realized b.world.frame := by
  have data : HasData b.world (runtime b.world) := by
    apply (data_iff z.through _).mp
    rw [runtime_reduct]
    let _ := z.before.types
    exact show z.before.runtime.reduct z.before.data = Data.model from g.data ▸ g.lib.data.agrees
  apply (linked b mem g pinned (fixed _) ((runtime_admitted _ _).mpr ⟨rfl, fun _ h => h.elim⟩) data).mpr
  rw [runtime_reduct]
  exact fun _ _ _ => rfl

end Silmaril.Logic.Lem.Library.Basic.Installation.Proofs
