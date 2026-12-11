module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Branches.HOL4

/-! # Denotations of named constants and equations -/

public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
open Core HOL4.FromLem

variable {F : Fragment} {D : TypeModel}
  {O : HOL4.TypeOps} {B : HOL4.FromLem.Library O} {S : HOL4.Signature O}

variable {I : ImportsTable F} {r : Ref F 0}

section

variable (g : Globals B F S 0) (N : HOL4.Model S) (std : @HOL4.FromLem.Standard _ D B N.families)

private theorem constant {a : HOL4.Ty O 0} (x : HOL4.Instance O 0) (h : x.visible S)
    (e : x.type = a) (Δ : List (HOL4.Ty O 0)) (η : HOL4.Env N.families (Δ.map (HOL4.Fam.subst Fin.elim0))) :
    ((e ▸ HOL4.Term.const (Γ := Δ) x h).subst Fin.elim0).denote N η =
      ((e ▸ HOL4.Term.const (Γ := []) x h).subst Fin.elim0).closed N := by
  have aux {a} (x : HOL4.Instance O 0) (h : x.visible S) (e : x.type = a) :
      (e ▸ HOL4.Term.const (Γ := Δ.map (HOL4.Fam.subst Fin.elim0)) x h).denote N η =
      (e ▸ HOL4.Term.const (Γ := []) x h).closed N := by cases e; rfl
  cases e; exact aux (x.subst Fin.elim0) h (x.subst_type _)

theorem Proofs.stable (x : I.Declared B S r) (use : ∀ Δ, g Δ r = x.term Δ) (Δ η) :
    Instances.hol4 g N std Δ η r = Instances.closedHOL4 g N std r := by
  unfold Instances.closedHOL4 Instances.hol4
  rw [use, use]; exact congrArg (cast _) (constant N x.const x.visible x.result Δ η)

variable (K : HOL4.KernelModel O) (h : @HOL4.FromLem.Standard _ D B K.families)
  (M : @Model D F)

include h in
private theorem denote {a} (v : Closed F a)
    (agree : ∀ r ∈ Lem.ToHOL.refs v, Globals.AgreesAt g M (K.restrict S) Fin.elim0 r) :
    HEq ((translateWith (Δ := []) g v (fun i => i.elim0)).closed (K.restrict S)) (v.value M Fin.elim0) := by
  let t := translateWith (Δ := []) g v (fun i => i.elim0)
  have same := (t.closed_subst_ground (K.restrict S) Fin.elim0).symm.trans
    (eval_with h Fin.elim0 v ((Mapping.onUses_iff _ _).mpr agree) _ (fun i => i.elim0) _ (fun i => i.elim0))
  rw [show params (K.restrict S).families (Fin.elim0 : Fin 0 → _) = Fin.elim0 from funext fun i => i.elim0] at same
  exact same

include h in
theorem Proofs.hol4_iff (b : Branch F)
    (ok : ∀ r ∈ b.refs, Globals.AgreesAt g M (K.restrict S) Fin.elim0 r) :
    (HOL4.kernelRoom O).Sat (.mk K) (b.hol4 g).lower ↔ b.Holds M := by
  have l := denote g K h M b.left (fun _ hr => ok _ (List.mem_append_left _ hr))
  have r := denote g K h M b.right (fun _ hr => ok _ (List.mem_append_right _ hr))
  exact (HOL4.sat_lower K _).trans ((HOL4.Term.denote_eq_iff _ _ _ _).trans
    ⟨fun eq => eq_of_heq (l.symm.trans ((heq_of_eq eq).trans r)),
     fun eq => eq_of_heq (l.trans ((heq_of_eq eq).trans r.symm))⟩)

namespace Ground
variable {α : Type} {A : α → Ty 0} (g : Globals B (fragment A) S 0)

theorem Proofs.link_named [DecidableEq α] (I : ImportsTable (fragment A)) (prim : List α)
    (args : Ref (fragment A) 0 → (s : HOL4.Scheme O) → Fin s.params → HOL4.Ty O 0)
    (ok : I.instances.all (fun r => prim.contains (op r.sym) || (I.declared? B S r (args r)).isSome)) :
    Named (link g I prim args) I (prim.map (ref A)) := by
  intro r hr hn
  have hp : op r.sym ∉ prim := fun h => hn (List.mem_map.mpr ⟨_, h, ref_op r⟩)
  have found := List.all_eq_true.mp ok r hr
  simp only [Bool.or_eq_true, List.contains_iff_mem, hp, false_or, Option.isSome_iff_exists] at found
  obtain ⟨x, hx⟩ := found
  exact ⟨x, fun Δ => by simp only [link, ite_eq_right hp, hx]⟩

theorem Proofs.agrees_named {I : ImportsTable (fragment A)} {primitive}
    (names : Named g I primitive) (M : @Model D (fragment A))
    (known : ∀ r ∈ primitive, Globals.AgreesAt g M (K.restrict S) Fin.elim0 r) :
    ∀ r ∈ I.instances, Globals.AgreesAt g (fromHOL4 K h g) (K.restrict S) Fin.elim0 r := by
  intro r hr
  apply (Instances.hol4_iff g _ h _ _).mp
  intro Δ η
  rw [Instances.agrees, fromHOL4, eval_ofRead]
  by_cases p : r ∈ primitive
  · have same := (Instances.hol4_iff g _ h M _).mpr (known r p)
    exact (same _ _).trans (same _ _).symm
  · obtain ⟨x, hx⟩ := names r hr p
    exact Emitted.Proofs.stable g _ h x hx Δ η

include h in
theorem Proofs.hol4_equations_iff {primitive base bs I} (T : @Model D (fragment A))
    (init : ∀ r ∈ base, Globals.AgreesAt g T (K.restrict S) Fin.elim0 r)
    (builtin : primitive ⊆ base) (names : Named g I primitive)
    (spec : Branch.Specifies I T base bs) :
    (∀ b ∈ bs, (HOL4.kernelRoom O).Sat (.mk K) (b.hol4 g).lower) ↔
      ∀ r ∈ I.instances, Globals.AgreesAt g T (K.restrict S) Fin.elim0 r := by
  constructor
  · intro equations
    let M := fromHOL4 K h g
    have ready := Ground.Proofs.agrees_named K h g names T (fun r hr => init r (builtin hr))
    have baseOk (r) (hr : r ∈ base) : AgreesAt M T r := by
      unfold AgreesAt M Ground.fromHOL4
      rw [Ground.eval_ofRead]
      exact (Instances.hol4_iff g _ h _ r).mpr (init r hr) _ _
    have laws (b) (hb : b ∈ bs) := (Emitted.Proofs.hol4_iff g K h M b
      (fun x hx => ready x (spec.covered (List.mem_flatMap.mpr ⟨b, hb, hx⟩)))).mp (equations b hb)
    have ok := (spec.iff M).mp ⟨baseOk, laws⟩
    intro r hr
    exact (Instances.hol4_iff g _ h _ r).mp (fun Δ η =>
      ((Instances.hol4_iff g _ h M r).mpr (ready r hr) Δ η).trans (ok r hr))
  · intro ok b hb
    exact (Emitted.Proofs.hol4_iff g K h T b (fun r hr => ok r (spec.covered (List.mem_flatMap.mpr ⟨b, hb, hr⟩)))).mpr
      (((spec.iff T).mpr (fun _ _ => rfl)).2 b hb)

end Ground
end

variable {F : Fragment} {D : TypeModel} {O : HOL4.TypeOps} {B : HOL4.FromLem.Library O}
  {S : HOL4.Signature O} (I : ImportsTable F) (M : @Model D F)
  {H : HOL4.Families O} (h : @HOL4.FromLem.Standard _ D B H)

private theorem carrier (a : Ty 0) (h : @HOL4.FromLem.Standard _ D B H) :
    HOL4.Value H (ty B a) = @Val _ D Fin.elim0 a := by
  have t := value_ty h Fin.elim0 a
  rwa [HOL4.Fam.subst_ground, show params H Fin.elim0 = Fin.elim0 from funext fun i => i.elim0] at t

variable (U : Set (Ref F 0))

private noncomputable def assign (x : HOL4.Instance O 0) : HOL4.Value H x.type := by
  classical
  exact if p : ∃ r ∈ U, I.name r = [x.key.thy, x.key.name] ∧ x.type = ty B r.type then
    cast ((congrArg (HOL4.Value H) p.choose_spec.2.2).trans (carrier _ h)).symm (p.choose.eval M Fin.elim0)
  else @HOL.defaultValue _ H.toHOL x.type.lower

private noncomputable def model : HOL4.Model S :=
  ⟨H, fun q s _ σ => assign I M h U ⟨q, s,σ⟩⟩

private theorem assigned (inj : Set.InjOn (fun r => (I.name r, ty B r.type)) U)
    {r} (hr : r ∈ U) (x : I.Declared B S r) :
    HEq (assign I M h U x.const) (r.eval M Fin.elim0) := by
  classical
  have p : ∃ r ∈ U, I.name r = [x.const.key.thy, x.const.key.name] ∧ x.const.type = ty B r.type :=
    ⟨r, hr, x.name, x.result⟩
  rw [assign, dite_eq_left p]
  have eq := inj p.choose_spec.1 hr (Prod.ext (p.choose_spec.2.1.trans x.name.symm)
    (p.choose_spec.2.2.symm.trans x.result))
  exact (cast_heq _ _).trans (congr_arg_heq (fun y => y.eval M Fin.elim0) eq)

private theorem value (inj : Set.InjOn (fun r => (I.name r, ty B r.type)) U)
    {r} (hr : r ∈ U) (x : I.Declared B S r) (g : Globals B F S 0) (use : ∀ Δ, g Δ r = x.term Δ) :
    Globals.AgreesAt g M (model I M h U) Fin.elim0 r := by
  let N : HOL4.Model S := model I M h U
  apply (Instances.hol4_iff g N h M r).mp
  intro Δ η
  rw [Instances.agrees, Emitted.Proofs.stable g N h x use]
  have lift {a} (e : x.const.type = a) :
      HEq ((e ▸ HOL4.Term.const (Γ := []) x.const x.visible).closed N) (assign I M h U x.const) := by
    cases e; exact HEq.rfl
  have top := (g [] r).closed_subst_ground N Fin.elim0
  have same : HEq ((g [] r).closed N) (assign I M h U x.const) := by rw [use]; exact lift x.result
  exact eq_of_heq ((cast_heq _ _).trans (top.trans (same.trans (assigned I M h U inj hr x))))

namespace Ground
variable {α : Type} {A : α → Ty 0} {I : ImportsTable (fragment A)}
  (M : @Model D (fragment A)) (g : Globals B (fragment A) S 0) {prim}

/-- Unique qualified instances admit a joint interpretation. This
constructs a model of these equations, without imposing equations
at any other instance of a polymorphic scheme. -/
theorem Proofs.realize (sep : B.Separated) (names : Named g I prim)
    (inj : Set.InjOn (fun r => (I.name r, ty B r.type)) {r | r ∈ I.instances ∧ r ∉ prim})
    (known : ∀ N : HOL4.Model S, @HOL4.FromLem.Standard _ D B N.families →
      ∀ r ∈ prim, Globals.AgreesAt g M N Fin.elim0 r) :
    ∃ K : HOL4.KernelModel O, @HOL4.FromLem.Standard _ D B K.families ∧
      ∀ r ∈ I.instances, Globals.AgreesAt g M (K.restrict S) Fin.elim0 r := by
  obtain ⟨H, std⟩ := realize_types sep D
  let U := {r | r ∈ I.instances ∧ r ∉ prim}
  let N : HOL4.Model S := model I M std U
  refine ⟨N.toKernel, std, ?_⟩
  rw [HOL4.Model.restrict_toKernel]
  intro r hr
  by_cases z : r ∈ prim
  · exact known N std r z
  · obtain ⟨x, hx⟩ := names r hr z
    exact value I M std U inj ⟨hr, z⟩ x g hx

end Ground
section

variable {O : HOL4.TypeOps} (B : HOL4.FromLem.Library O) (S : HOL4.Signature O)
  {D : TypeModel}

namespace Ground
variable {α : Type} {A : α → Ty 0} (I : ImportsTable (fragment A))
  {primitive : List α}

theorem Proofs.injective [DecidableEq α] (ok : (externalNames I primitive).Nodup) :
    Set.InjOn (fun r => (I.name r, ty B r.type)) {r | r ∈ I.instances ∧ r ∉ primitive.map (ref A)} := by
  have incl (r) (hr : r ∈ I.instances ∧ r ∉ primitive.map (ref A)) :
      r ∈ I.instances.filter fun s => !(primitive.contains (op s.sym)) := by
    rw [List.mem_filter, Bool.not_eq_true', Bool.eq_false_iff]
    exact ⟨hr.1, fun p => hr.2 (List.mem_map.mpr ⟨_, List.contains_iff_mem.mp p, ref_op r⟩)⟩
  exact fun x hx y hy eq => List.inj_on_of_nodup_map ok (incl x hx) (incl y hy) (congrArg Prod.fst eq)

variable {S B} (g : Globals B (fragment A) S 0) (K : HOL4.KernelModel O)
  (h : @HOL4.FromLem.Standard _ D B K.families) (M : @Model D (fragment A))

theorem Proofs.initial {prim cs} (names : Named g I prim)
    (inTable : cs ⊆ I.instances)
    (known : ∀ r ∈ prim, Globals.AgreesAt g M (K.restrict S) Fin.elim0 r)
    (ct : ∀ r ∈ cs, (Instances.closedHOL4 g (K.restrict S) h).agrees M r) :
    ∀ r ∈ prim ++ cs, Globals.AgreesAt g M (K.restrict S) Fin.elim0 r := by
  rw [List.forall_mem_append]
  refine ⟨known, fun r hr => ?_⟩
  by_cases p : r ∈ prim
  · exact known _ p
  · obtain ⟨x, use⟩ := names r (inTable hr) p
    exact (Instances.hol4_iff g _ h M r).mp (fun Δ η => (Emitted.Proofs.stable g _ h x use Δ η).trans (ct r hr))

end Ground
end

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
