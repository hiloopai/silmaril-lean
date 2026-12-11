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

namespace HOL4Batch
section
variable {ι : Type} {D₀ : ι → TypeModel} {B₀ : ι → HOL4.FromLem.Library O} {S₀ : ι → HOL4.Signature O}
  (hs : ∀ i, @HOL4.FromLem.Standard O (D₀ i) (B₀ i) H)
  (b : ∀ i, HOL4Batch (D₀ i) (B₀ i) (S₀ i))

private abbrev Use := Σ i, (b i).external
private def lookup (u : Use b) := (b u.1).key u.2.val

private noncomputable def assign (x : HOL4.Instance O 0) : HOL4.Value H x.type := by
  classical
  exact if p : ∃ u, lookup b u = ([x.key.thy, x.key.name], x.type) then
    cast ((carrier _ (hs p.choose.1)).symm.trans (congrArg (HOL4.Value H) (congrArg Prod.snd p.choose_spec)))
      (@Ref.eval _ (D₀ p.choose.1) _ (b p.choose.1).model Fin.elim0 p.choose.2.val)
  else @HOL.defaultValue _ H.toHOL x.type.lower

private noncomputable def interpretation : HOL4.Model S :=
  ⟨H, fun q s _ σ => assign hs b ⟨q, s, σ⟩⟩

variable (ok : ∀ i j, (b i).Compatible (b j)) (i : ι)

include ok in
private theorem assigned {r} (hr : r ∈ (b i).external) (x : (b i).imports.Declared (B₀ i) (S₀ i) r) :
    HEq (assign hs b x.const) (@Ref.eval _ (D₀ i) _ (b i).model Fin.elim0 r) := by
  classical
  have e : (b i).key r = ([x.const.key.thy, x.const.key.name], x.const.type) :=
    Prod.ext x.name x.result.symm
  have p : ∃ u, lookup b u = ([x.const.key.thy, x.const.key.name], x.const.type) := ⟨⟨i, r, hr⟩, e⟩
  rw [assign, dite_eq_left p]
  exact (cast_heq _ _).trans (ok _ _ _ p.choose.2.property r hr (p.choose_spec.trans e.symm))

include ok in
private theorem value {r} (hr : r ∈ (b i).external) :
    Globals.AgreesAt (b i).globals (b i).model (interpretation (S := S₀ i) hs b) Fin.elim0 r := by
  let N := interpretation (S := S₀ i) hs b
  let g := (b i).globals
  obtain ⟨x, use⟩ := (b i).named r hr.1 hr.2
  apply (Instances.hol4_iff g N (hs i) _ r).mp
  intro Δ η
  rw [Instances.agrees, Emitted.Proofs.stable g N (hs i) x use]
  have lift {a} (e : x.const.type = a) :
      HEq ((e ▸ HOL4.Term.const (Γ := []) x.const x.visible).closed N) (assign hs b x.const) := by
    cases e; exact HEq.rfl
  have top := (g [] r).closed_subst_ground N Fin.elim0
  have same : HEq ((g [] r).closed N) (assign hs b x.const) := by
    change HEq (((b i).globals [] r).closed N) _; rw [use]; exact lift x.result
  exact eq_of_heq ((cast_heq _ _).trans (top.trans (same.trans (assigned hs b ok i hr x))))

include ok hs in
theorem Proofs.realizeAt (inc : ∀ i, S₀ i ≤ S) :
    ∃ K : HOL4.KernelModel O, K.families = H ∧ ∀ i, (b i).Aligned K := by
  let N := interpretation (S := S) hs b
  refine ⟨N.toKernel, rfl, ?_⟩
  intro j r hr
  change Globals.AgreesAt _ _ ((N.toKernel.restrict S).reduct (inc j)) _ _
  rw [HOL4.Model.restrict_toKernel]
  by_cases z : r ∈ (b j).primitives
  · exact (b j).builtin _ (hs j) r z
  · exact value hs b ok j ⟨hr, z⟩

end

private theorem const_value (a : HOL4Batch D B S) {K : HOL4.KernelModel O}
    (h : @HOL4.FromLem.Standard _ D B K.families) (ok : a.Aligned K)
    {r} (hr : r ∈ a.external) (x : a.imports.Declared B S r)
    (use : ∀ Δ, a.globals Δ r = x.term Δ) :
    HEq (r.eval a.model Fin.elim0) ((HOL4.Term.const (Γ := []) x.const x.visible).closed (K.restrict S)) := by
  have v : Instances.closedHOL4 a.globals (K.restrict S) h r = r.eval a.model Fin.elim0 :=
    (Instances.hol4_iff _ _ h _ r).mpr (ok r hr.1) _ _
  have lift {t} (e : x.const.type = t) :
      HEq ((e ▸ HOL4.Term.const (Γ := []) x.const x.visible).closed (K.restrict S))
        ((HOL4.Term.const (Γ := []) x.const x.visible).closed (K.restrict S)) := by cases e; rfl
  rw [← v]; unfold Instances.closedHOL4 Instances.hol4; rw [use]
  exact (cast_heq _ _).trans (((x.term []).closed_subst_ground _ _).trans (lift x.result))

theorem Proofs.compatible {D' : TypeModel} {B' : HOL4.FromLem.Library O} {S' T : HOL4.Signature O}
    {a : HOL4Batch D B S} {c : HOL4Batch D' B' S'} {K : HOL4.KernelModel O}
    (f : S ≤ T) (g : S' ≤ T) (h : @HOL4.FromLem.Standard _ D B K.families)
    (h' : @HOL4.FromLem.Standard _ D' B' K.families) (ha : a.Aligned K) (hc : c.Aligned K) :
    a.Compatible c := by
  intro r hr t ht e
  obtain ⟨x, hx⟩ := a.named r hr.1 hr.2
  obtain ⟨y, hy⟩ := c.named t ht.1 ht.2
  have names := x.name.symm.trans ((congrArg Prod.fst e).trans y.name)
  have same : x.const.key = y.const.key := by
    have aux (p q : HOL4.QName) (eq : [p.thy,p.name] = [q.thy,q.name]) : p = q := by
      cases p; cases q; simpa using eq
    exact aux _ _ names
  have eq := HOL4.Instance.eq_of_key_type (f _ _ x.visible) (g _ _ y.visible) same
    (x.result.trans ((congrArg Prod.snd e).trans y.result.symm))
  have val (m n : HOL4.Instance O 0) (hm : m.visible S) (hn : n.visible S') (mn : m = n) :
      HEq ((HOL4.Term.const (Γ := []) m hm).closed (K.restrict S))
        ((HOL4.Term.const (Γ := []) n hn).closed (K.restrict S')) := by cases mn; rfl
  exact (const_value _ h ha hr x hx).trans ((val _ _ _ _ eq).trans (const_value _ h' hc ht y hy).symm)

end HOL4Batch
section

variable {O : HOL4.TypeOps} (B : HOL4.FromLem.Library O) (S : HOL4.Signature O)
  {D : TypeModel}

namespace Ground
variable {α : Type} {A : α → Ty 0} (I : ImportsTable (fragment A))
  {primitive : List α}

theorem Proofs.external_mem [DecidableEq α] (r) (hr : r ∈ I.instances ∧ r ∉ primitive.map (ref A)) :
    r ∈ I.instances.filter fun s => !(primitive.contains (op s.sym)) := by
  rw [List.mem_filter, Bool.not_eq_true', Bool.eq_false_iff]
  exact ⟨hr.1, fun p => hr.2 (List.mem_map.mpr ⟨_, List.contains_iff_mem.mp p, ref_op r⟩)⟩

theorem Proofs.injective [DecidableEq α] (ok : (externalNames I primitive).Nodup) :
    Set.InjOn (fun r => (I.name r, ty B r.type)) {r | r ∈ I.instances ∧ r ∉ primitive.map (ref A)} := by
  exact fun x hx y hy eq => List.inj_on_of_nodup_map ok (Proofs.external_mem I x hx) (Proofs.external_mem I y hy) (congrArg Prod.fst eq)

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
