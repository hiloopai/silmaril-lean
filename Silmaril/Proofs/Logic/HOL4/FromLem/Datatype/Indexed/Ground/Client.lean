module

public import Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Client.Defs

public section
namespace Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Client.Proofs

open Lem Lem.Standard.VerifiedTargets

variable {O : TypeOps} {B : Library O} {S : Signature O} {F : Core.Fragment}
  {ss : Elaboration.Sources} {d : Lem.Standard.Linked .hol ss}
  {L : Link B F S} {f : Core.Hom F d.development.world.frag}
  {K : KernelModel O} (std : @FromLem.Standard O d.development.world.types B K.families)

open Emitted (Closed groundValue groundValue_eq_iff named_global_iff)

include std in
private theorem closed_value {a} (x : Closed F a) (uses : ∀ r ∈ Lem.ToHOL.refs x, Required d L f K r) :
    letI := d.development.world.types
    HEq ((closed L x).closed (K.restrict S)) (x.value (d.development.world.runtime.reduct f) Fin.elim0) := by
  let _ := d.development.world.types
  let N := K.restrict S
  have h := ((closed L x).closed_subst_ground N Fin.elim0).symm.trans
    (eval_uses (N := N) (M := d.development.world.runtime.reduct f) std Fin.elim0 x
      ((Mapping.onUses_iff _ _).mpr uses) _ (fun i => i.elim0) _ (fun i => i.elim0))
  rw [show params N.families (Fin.elim0 : Fin 0 → _) = Fin.elim0 from funext fun i => i.elim0] at h
  exact h

variable {r : Core.Ref F 0} {ps : List (Probe r)}
include std in
private theorem probe_iff (p : Probe r) (uses : ∀ z ∈ p.uses, Required d L f K z) :
    letI := d.development.world.types
    let M := d.development.world.runtime.reduct f
    (kernelRoom O).Sat (.mk K) (p.branch.hol4 L.globals).lower ↔
      p.test.value M Fin.elim0 (groundValue (N := K.restrict S) std (L.globals [] r)) = p.expected.value M Fin.elim0 := by
  let _ := d.development.world.types
  let N := K.restrict S
  obtain ⟨hl, hr⟩ := List.forall_mem_append.mp uses
  have right := closed_value std p.expected hr
  have arg : HEq ((L.globals [] r).closed N) (groundValue (N := N) std (L.globals [] r)) :=
    (cast_heq _ _).symm
  have left := HOLLight.TypeSubstitution.heq_apply (type_eq_of_heq arg) (type_eq_of_heq right)
    (closed_value std p.test hl) arg
  rw [sat_lower]
  exact (Term.denote_eq_iff _ _ _ _).trans
    ⟨fun e => eq_of_heq (left.symm.trans ((heq_of_eq e).trans right)),
     fun e => eq_of_heq (left.trans ((heq_of_eq e).trans right.symm))⟩

include std in
theorem probes_iff (ok : letI := d.development.world.types; Probe.Determines (d.development.world.runtime.reduct f) ps)
    (uses : ∀ z ∈ ps.flatMap Probe.uses, Required d L f K z) :
    (∀ p ∈ ps, (kernelRoom O).Sat (.mk K) (p.branch.hol4 L.globals).lower) ↔ Required d L f K r := by
  let _ := d.development.world.types
  let N := K.restrict S
  let M := d.development.world.runtime.reduct f
  have eq := (groundValue_eq_iff (N := N) std (L.globals [] r) (r.eval M Fin.elim0)).trans
    (named_global_iff L M N std r)
  have loc (p) (hp : p ∈ ps) := probe_iff std p (fun z hz => uses z (List.mem_flatMap.mpr ⟨p, hp, hz⟩))
  refine ⟨fun h => eq.mp (ok.separates _ _ fun p hp => ((loc p hp).mp (h p hp)).trans (ok.solves p hp).symm),
    fun h p hp => (loc p hp).mpr ?_⟩
  rw [eq.mpr h]; exact ok.solves p hp

include std in
theorem lookup_iff {a : Core.Ty 0} {c : d.development.world.frag.Const ⟨0, a⟩} {r : Core.Ref F 0}
    {k : Elaboration.Key} (name : d.development.world.lookup k = some ⟨r.scheme, f _ r.sym⟩)
    (saved : d.development.world.lookup k = some ⟨_, c⟩) :
    HEq ((L.globals [] r).closed (K.restrict S)) (d.development.world.runtime _ c Fin.elim0) ↔ Required d L f K r := by
  let _ := d.development.world.types
  have h := named_global_iff L (d.development.world.runtime.reduct f) (K.restrict S) std r
  suffices same : HEq (r.eval (d.development.world.runtime.reduct f) Fin.elim0)
      (d.development.world.runtime _ c Fin.elim0) from
    ⟨fun x => h.mp (x.trans same.symm), fun x => (h.mpr x).trans same⟩
  obtain ⟨s, b, t⟩ := r
  obtain ⟨rfl, e⟩ := Sigma.mk.inj (Option.some.inj (name.symm.trans saved))
  cases eq_of_heq e
  have ht : (fun i => (t i).denote Fin.elim0) = Fin.elim0 := funext fun i => i.elim0
  exact (cast_heq _ _).trans (by rw [ht]; rfl)

include std in
theorem row_iff (u : Row d L f) (uses : ∀ r ∈ Lem.ToHOL.refs u.rhs, Required d L f K r) :
    (kernelRoom O).Sat (.mk K) u.equation.lower ↔ Required d L f K u.ref := by
  let w := d.development.world
  let _ := w.types
  let M := w.runtime.reduct f
  let N := K.restrict S
  have h := closed_value std u.rhs uses
  have checked := ((matches? w (u.ref.map f) u.key (u.rhs.map f)).get u.checked).down
  have rhs := h.trans (heq_of_eq ((Core.Term.eval_map f w.runtime Fin.elim0 u.rhs _).symm.trans checked))
  rw [sat_lower]
  exact (Term.denote_eq_iff _ _ _ _).trans ((Iff.intro (fun e => (heq_of_eq e).trans rhs)
    (fun e => eq_of_heq (e.trans rhs.symm))).trans (Emitted.named_global_iff L M N std u.ref))

include std in
theorem eval_map {m} {Γ : Core.Ctx 0 m} {a : Core.Ty 0} (x : Core.Term F Γ a)
    (ok : ∀ r ∈ Lem.ToHOL.refs x, Required d L f K r) {Δ} (v : Slots B Γ Δ)
    (ρ : @Core.Env _ _ d.development.world.types Fin.elim0 Γ)
    (η : Env K.families (Δ.map (Fam.subst Fin.elim0)))
    (vars : ∀ i, HEq ((Term.var ((v i).subst Fin.elim0)).denote (K.restrict S) η) (ρ i)) :
    HEq (((translate L x v).subst Fin.elim0).denote (K.restrict S) η)
      (Lem.Datatype.Indexed.Ground.Client.run d.development.world.runtime (x.map f) ρ) := by
  let _ := d.development.world.types
  let M := d.development.world.runtime.reduct f
  let N := K.restrict S
  have h := eval_uses (L := L) (M := M) (N := N) std Fin.elim0 x ((Mapping.onUses_iff _ _).mpr ok) v
  rw [show params N.families (Fin.elim0 : Fin 0 → _) = Fin.elim0 from funext fun i => i.elim0] at h
  exact (h ρ η vars).trans (heq_of_eq (Core.Term.eval_map f _ _ x ρ).symm)

include std in
theorem compare_iff {m} {Γ : Core.Ctx 0 m} {a : Core.Ty 0} (x y : Core.Term F Γ a)
    (ok : ∀ r ∈ Lem.ToHOL.refs x ++ Lem.ToHOL.refs y, Required d L f K r) :
    letI := d.development.world.types
    (kernelRoom O).Sat (.mk K) (comparison L x y).lower ↔
      ∀ ρ, (x.map f).eval d.development.world.runtime Fin.elim0 ρ =
        (y.map f).eval d.development.world.runtime Fin.elim0 ρ := by
  let _ := d.development.world.types
  let N := K.restrict S
  have he : params K.families (Fin.elim0 : Fin 0 → _) = Fin.elim0 := funext fun i => i.elim0
  have val := value_ty std (Fin.elim0 : Fin 0 → _)
  rw [he] at val
  rw [sat_lower]
  apply closeGround_iff (N := N) Fin.elim0 val Γ
  intro Δ v ρ η vars
  obtain ⟨left, right⟩ := List.forall_mem_append.mp ok
  have hx := eval_map std x left v ρ η vars
  have hy := eval_map std y right v ρ η vars
  exact (Term.denote_eq_iff _ _ _ _).trans
    ⟨fun e => eq_of_heq (hx.symm.trans ((heq_of_eq e).trans hy)),
     fun e => eq_of_heq (hx.trans ((heq_of_eq e).trans hy.symm))⟩

theorem consistent (sep : B.Separated) (inj : Function.Injective L.name) :
    ∃ K : KernelModel O, @FromLem.Standard O d.development.world.types B K.families ∧
      (∀ r, Required d L f K r) ∧ ∀ u : Row d L f, (kernelRoom O).Sat (.mk K) u.equation.lower := by
  let _ := d.development.world.types
  obtain ⟨_, st⟩ := realize_types sep d.development.world.types
  obtain ⟨N, rfl, agree⟩ := realize st inj (d.development.world.runtime.reduct f)
  have all : ∀ r, Required d L f N.toKernel r := by
    intro r; unfold Required; rw [Model.restrict_toKernel]; exact agree _ _ _
  exact ⟨N.toKernel, st, all, fun u => (row_iff st u (fun r _ => all r)).mpr (all u.ref)⟩

/-- Restriction of one sorted model is independent of which signature
witnesses the declaration. A ground name has only one substitution. -/
theorem agrees_iff {T : Signature O} {p : Mapping.Plan} {rs : List (Core.Ref F 0)}
    (tab : List.Forall₂ (Binds d L f T) rs p.val) :
    let w := d.development.world
    letI := w.types
    Agrees (Mapping.link p w B T) (w.runtime.reduct (Mapping.forget p w B T)) (K.restrict T) ↔
      ∀ r ∈ rs, Required d L f K r := by
  intro w
  let _ := w.types
  have both {xs ys} (h : List.Forall₂ (Binds d L f T) xs ys) :
      (∀ r ∈ xs, ∃ u ∈ ys, Binds d L f T r u) ∧ (∀ u ∈ ys, ∃ r ∈ xs, Binds d L f T r u) := by
    induction h with
    | nil => simp
    | cons h _ ih =>
      simp only [List.forall_mem_cons]
      exact ⟨⟨⟨_, .head _, h⟩, fun r hr => let ⟨u, hu, e⟩ := ih.1 r hr; ⟨u, .tail _ hu, e⟩⟩,
        ⟨⟨_, .head _, h⟩, fun u hu => let ⟨r, hr, e⟩ := ih.2 u hu; ⟨r, .tail _ hr, e⟩⟩⟩
  constructor
  · intro all r hr
    obtain ⟨⟨key, name, kind⟩, hm, _, rfl, src, tgt⟩ := (both tab).1 r hr
    exact all _ ⟨_, _, hm, src, _, tgt⟩ _
  · rintro ok s ⟨c, ⟨key, name, kind⟩, hm, src, cov, tgt⟩ σ
    obtain ⟨r, hr, hz, rfl, src', _⟩ := (both tab).2 _ hm
    have e := Option.some.inj (src.symm.trans src')
    obtain ⟨rfl, hc⟩ := Sigma.mk.inj e
    cases eq_of_heq hc
    have hσ : σ = fun i => (ty B (r.args i)).subst Fin.elim0 := funext fun i => (Fin.cast hz i).elim0
    subst σ
    exact ok r hr

end Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Client.Proofs
