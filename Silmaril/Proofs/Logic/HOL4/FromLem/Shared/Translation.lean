module

public import Silmaril.Logic.HOL4.FromLem.Shared.Ports

public section
namespace Silmaril.Logic.HOL4.FromLem.Shared.Proofs
open Lem
open Lem.ToHOL.Shared (Row collect)

variable {O : TypeOps} {B : Library O} {S : Signature O}
variable {t reg w fs} {b : Elaboration.Build t reg w fs} (L : Scope b B S)
  (M : Core.Interpretation b.world.frag) (N : Model S)
variable {n d : Nat} {Γ : Core.Ctx n d} {a : Core.Ty n} (σ : Fin n → Ty O 0)

section
variable {Δ : List (Ty O n)}

private theorem occurrences_cast {X Y : Ty O n} (e : X = Y) (x : Term S Δ X) :
    occurrences (e ▸ x) = occurrences x := by cases e; rfl

private theorem port {s} (p : Port B S s) (τ : Fin s.arity → Ty O n) :
    occurrences (p.term (Δ := Δ) τ) = [⟨p.key, p.form.scheme, τ⟩] := by
  obtain ⟨q, z, h⟩ := p
  cases z <;> rfl

theorem emit_occurrences (x : Core.Term b.world.frag Γ a) (h : OnUses (covered b) x) (v : Slots B Γ Δ) :
    occurrences (emit L x h v) = (ToHOL.refs x).pmap (resolved L) ((Mapping.onUses_iff _ _).mp h) := by
  induction x generalizing Δ with
  | var | bool => rfl
  | global r =>
    let p := L ⟨declaration r, h⟩
    let τ := fun j => ty B (r.args j)
    exact (occurrences_cast (ty_subst B r.scheme.body r.args).symm (p.term (Δ := Δ) τ)).trans (port p τ)
  | lam x ih => exact ih h _
  | app f x ih jh =>
    change occurrences (emit L f h.1 v) ++ occurrences (emit L x h.2 v) = _
    simp only [ToHOL.refs, List.pmap_append, ih, jh]

private theorem close (body : ∀ Δ, Slots B Γ Δ → Term S Δ .bool) (xs : List (Instance O n))
    (h : ∀ Δ v, occurrences (body Δ v) = xs) : occurrences (quantify Γ body) = xs := by
  induction d with
  | zero => exact h _ _
  | succ _ ih =>
    unfold quantify; apply ih; intro Δ v
    simp only [Term.all, occurrences, List.append_nil, h]

theorem template_occurrences (x : ToHOL.Shared.Row b.world.frag n) (h : ∀ r ∈ x.refs, covered b r) :
    occurrences (template L x h) = x.refs.pmap (resolved L) h := by
  cases x <;> unfold template <;> apply close <;> intro Δ v
  · simp only [occurrences, emit_occurrences, ToHOL.Shared.Row.refs, List.pmap_append]
  · exact emit_occurrences _ _ _ _

theorem occurrences_subst {A m} (x : Term S Δ A) (σ : Fin n → Ty O m) :
    occurrences (x.subst σ) = (occurrences x).map (Instance.subst σ) := by
  induction x with
  | var | bool => rfl
  | const c h => exact occurrences_cast (c.subst_type σ) (.const (c.subst σ) h)
  | app _ _ ih jh | eq _ _ ih jh => exact (congrArg₂ (· ++ ·) ih jh).trans List.map_append.symm
  | lam _ _ ih | choice _ ih => exact ih

end

theorem axioms (p : Sentence S) :
    p ∈ (presentation L).axioms ↔ ∃ x ∈ (compile L).equations, ∃ σ, x.2.2.subst σ = p := by
  constructor
  · rintro ⟨i, hi, σ, rfl⟩
    obtain ⟨⟨k, e⟩, he, eq⟩ := List.mem_map.mp hi
    change e = i.val at eq
    subst e
    exact ⟨(k, schema L i), List.mem_map.mpr ⟨⟨(k, i.val), he⟩, List.mem_attach _ _, rfl⟩, σ, rfl⟩
  · rintro ⟨_, hx, σ, eq⟩
    obtain ⟨⟨⟨k, e⟩, he⟩, _, rfl⟩ := List.mem_map.mp hx
    have law : e ∈ (collect b).equations.map Prod.snd := List.mem_map_of_mem he
    exact ⟨⟨e, List.mem_append_left _ law⟩, law, σ, eq⟩

theorem goals : (compile L).goals =
    b.obligations.attach.map (fun q => (q.val.job, schema L (ToHOL.Shared.goalSite b q))) := by
  apply List.ext_getElem
  · simp [compile, collect, Development.Target.Compilation.compile]
  · intro i h k
    simp only [compile, List.getElem_map, List.getElem_attach]
    simp only [collect, Development.Target.Compilation.compile, List.getElem_map]
    rfl

theorem leaf (r : Core.Ref (visible b) n) {Δ : List (Ty O n)}
    (η : Env N.families (Δ.map (Fam.subst σ))) :
    HEq (((globals L Δ r).subst σ).denote N η)
      ((L ⟨⟨r.scheme, r.sym.val⟩, r.sym.property⟩).read N (fun i => (ty B (r.args i)).subst σ)) := by
  have drop {A A' : Ty O n} (e : A = A') (x : Term S Δ A) :
      HEq (((e ▸ x).subst σ).denote N η) ((x.subst σ).denote N η) := by cases e; rfl
  exact (drop (ty_subst B _ _).symm _).trans (Port.read_subst _ N σ η _)

variable (std : @Standard _ M.types B N.families)
include std

private theorem agrees (r : Core.Ref (visible b) n)
    (h : Hit L M N σ (r.map (forget b))) :
    Globals.AgreesAt (globals L) (M.reduct (forget b)).terms N σ r := by
  let _ := M.types
  intro Δ η
  apply (leaf L N σ r η).trans
  obtain ⟨_, ok⟩ := h
  apply ok.trans
  have e : params N.families (fun i => (ty B (r.args i)).subst σ) =
      fun i => (r.args i).denote (params N.families σ) := funext fun i => pointed_ty std σ _
  change HEq (M.terms _ r.sym.val (params N.families (fun i => (ty B (r.args i)).subst σ))) _
  rw [e]
  exact (cast_heq _ _).symm

private theorem uses (x : Core.Term b.world.frag Γ a) (h : OnUses (covered b) x)
    (ok : OnUses (Hit L M N σ) x) :
    OnUses (Globals.AgreesAt (globals L) (M.reduct (forget b)).terms N σ) (restrict x h) := by
  induction x with
  | var | bool => trivial
  | global r => exact agrees L M N σ std ⟨_, ⟨r.sym, h⟩, r.args⟩ ok
  | app f x ih jh => exact ⟨ih h.1 ok.1, jh h.2 ok.2⟩
  | lam f ih => exact ih h ok

theorem eval {Δ : List (Ty O n)} (x : Core.Term b.world.frag Γ a) (h : OnUses (covered b) x)
    (ok : OnUses (Hit L M N σ) x) (v : Slots B Γ Δ)
    (ρ : @Core.Env _ _ M.types (params N.families σ) Γ)
    (η : Env N.families (Δ.map (Fam.subst σ)))
    (vars : ∀ i, HEq ((Term.var ((v i).subst σ)).denote N η) (ρ i)) :
    letI := M.types; HEq (((emit L x h v).subst σ).denote N η) (x.eval M.terms _ ρ) := by
  let _ := M.types
  apply (eval_with std σ (restrict x h) (uses L M N σ std x h ok) v ρ η vars).trans
  exact heq_of_eq ((Core.Term.eval_map (forget b) M.terms _ _ ρ).symm.trans
    (congrArg (fun u => u.eval M.terms _ ρ) (forget_restrict x h)))

theorem template_iff (x : Row b.world.frag n) (h : ∀ r ∈ x.refs, covered b r)
    (ok : ∀ r ∈ x.refs, Hit L M N σ r) :
    ((template L x h).subst σ).closed N = true ↔ x.At M (params N.families σ) := by
  let _ := M.types
  cases x with
  | goal p =>
    erw [template, quantify_subst]
    refine closeGround_iff σ (value_ty std σ) _ _ _ ?_
    intro Δ v ρ η vars
    exact iff_of_eq (congrArg (· = true)
      (eq_of_heq (eval L M N σ std p _ ((Mapping.onUses_iff _ _).mpr ok) v ρ η vars)))
  | equation x y =>
    erw [template, quantify_subst]
    refine closeGround_iff σ (value_ty std σ) _ _ _ ?_
    intro Δ v ρ η vars
    simp only [Term.subst, Term.denote_eq_iff]
    have hx := eval L M N σ std x ((Mapping.onUses_iff _ _).mpr fun r hr => h r (List.mem_append_left _ hr))
      ((Mapping.onUses_iff _ _).mpr fun r hr => ok r (List.mem_append_left _ hr)) v ρ η vars
    have hy := eval L M N σ std y ((Mapping.onUses_iff _ _).mpr fun r hr => h r (List.mem_append_right _ hr))
      ((Mapping.onUses_iff _ _).mpr fun r hr => ok r (List.mem_append_right _ hr)) v ρ η vars
    exact ⟨fun e => eq_of_heq (hx.symm.trans ((heq_of_eq e).trans hy)),
      fun e => eq_of_heq (hx.trans ((heq_of_eq e).trans hy.symm))⟩

end Silmaril.Logic.HOL4.FromLem.Shared.Proofs
