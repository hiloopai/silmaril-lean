module

public import Silmaril.Logic.Lem.Library.Numbers.Installation.Defs
public import Silmaril.Logic.Lem.Standard.Denotation.Thms
public import Silmaril.Logic.Lem.Development.Targets.Equations.Thms

namespace Silmaril.Logic.Lem.Library.Numbers.Installation.Proofs
open Core Elaboration Development CrossTarget.Scheduled Standard.Denotation

variable {D : TypeModel} {w v : World} {C : Catalogue D}
  {f : Extension w v} {s : Scope} {d : Surface.Decl} {p : Publication}

public theorem saved (a : Binding C f s d p) :
    w.lookup a.op.key = none ∧
    Stored v a.op.key (s := a.op.scheme) ((a.op.body a.member).map (a.imports.hom.comp f.hom)) ∧
    a.op.Realized v.frame := by
  obtain ⟨e, mem, _, _, _, i, defn⟩ := a
  cases defn with
  | add fresh =>
    refine ⟨fresh, ?_, e.realize i mem⟩
    change Stored (w.extend e.key e.scheme ((e.body mem).map i.hom)) e.key (s := e.scheme) ((e.body mem).map (i.hom.comp Hom.left))
    rw [Term.map_comp i.hom Hom.left]
    exact World.saves w e.key e.scheme ((e.body mem).map i.hom)

private theorem value {T : TypeModel} (M : @Model T C.fragment) (e : Op D) (mem : e ∈ C.operations) :
    letI := T
    (e.body mem).value M = M e.scheme (.op e mem) := by
  let _ := T
  funext δ
  exact eq_of_heq ((Ref.mk (F := C.fragment) e.scheme (.op e mem) Ty.param).eval_term e.ty.subst_id M δ _)

public theorem agrees (a : Binding C f s d p) (P : InstallPolicy) (R : Contract w.frag)
    {N : Interpretation v.frag} (h : N ∈ (follow P f R).admitted) : a.Agrees N := by
  let _ := N.types
  obtain ⟨old, syntaxEq, _, c, found, _⟩ := saved a
  refine ⟨c, found, ?_⟩
  exact (template P f R old found _ _ syntaxEq h _ rfl).trans (value _ a.op a.member)

public theorem linked {t reg fs} (b : Build t reg w fs) {z : Site b.world}
    (occurs : z ∈ sites b.files) (a : Binding C z.install.extension z.scope z.decl z.pub)
    (P : InstallPolicy) (R : Contract w.frag) {N : Interpretation b.world.frag}
    (h : N ∈ (follow P b.files.extension R).admitted) :
    ∃ c, b.world.lookup a.op.key = some ⟨a.op.scheme, c⟩ ∧
      N.terms _ c = (N.reduct z.through.hom).terms _ a.slot := by
  obtain ⟨pre, cut⟩ := site_cut b occurs
  let A := follow P z.install.extension (follow P pre R)
  rw [cut.contract] at h
  have reduced : N.reduct z.suffix.hom ∈ A.admitted := by
    rw [← inclusion_hom P z.suffix A]
    exact ((inclusion P z.suffix A).reduct ⟨N, h⟩).property
  obtain ⟨c, hit, eq⟩ := agrees a P (follow P pre R) reduced
  exact ⟨z.suffix.hom _ c, z.suffix.lookup hit, eq⟩

public theorem every {xs : List (Site v)} (all : Complete C xs) (e : Op D) (m : e ∈ C.operations) :
    ∃ z ∈ xs, ∃ a : Binding C z.install.extension z.scope z.decl z.pub, a.op = e := by
  have hit := all.census.mem_iff.mpr (List.mem_map_of_mem (f := Op.key) m)
  obtain ⟨z, occurs, selected⟩ := List.mem_filterMap.mp hit
  obtain ⟨a⟩ := all.checks z occurs (by rw [selected]; rfl)
  have inj := (List.nodup_map_iff_inj_on (all.distinct.of_map Op.key)).mp all.distinct
  exact ⟨z, occurs, a, inj _ a.member _ m (Option.some.inj (a.selected.symm.trans selected))⟩

universe u v

open Development.Target in
public theorem target_iff {t reg fs} (b : Build t reg w fs) {z : Site b.world} {B : Silmaril.Inst.Institution.{u, v, 0, 0, 1}}
    {g : Silmaril.Inst.Comorphism Core.institution B} (E : EquationCompiler g)
    (occurs : z ∈ sites b.files) (a : Binding C z.install.extension z.scope z.decl z.pub)
    (X : B.Mod (g.sig b.world.frag)) (eqs : E.Solves b.files.extension X) :
    let N : Interpretation b.world.frag := g.mod _ X
    (∃ c, b.world.lookup a.op.key = some ⟨a.op.scheme, c⟩ ∧ HEq (N.terms _ c) a.op.run) ↔
      HEq ((N.reduct z.through.hom).terms _ a.slot) a.op.run := by
  let e := b.files.extension
  let N : Interpretation b.world.frag := g.mod _ X
  have h := (Standard.VerifiedTargets.restore_free e
    (N.reduct (Standard.VerifiedTargets.includeImports e))).1
  rw [(E.solves_iff e X).mp eqs] at h
  obtain ⟨c, hit, value⟩ := linked b occurs a _ _ h
  refine ⟨?_, fun law => ⟨c, hit, (heq_of_eq value).trans law⟩⟩
  rintro ⟨k, key, law⟩
  cases eq_of_heq (Sigma.mk.inj (Option.some.inj (key.symm.trans hit))).2
  exact (heq_of_eq value.symm).trans law

end Silmaril.Logic.Lem.Library.Numbers.Installation.Proofs
