module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Defs

public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Proofs

open Core HOL4.FromLem

variable {O : HOL4.TypeOps} {B : HOL4.FromLem.Library O} {S : HOL4.Signature O} {F : Fragment}
  {T : TypeModel}

private theorem transport (N : HOL4.Model S) {a b : HOL4.Ty O 0} (t : HOL4.Term S [] a) (h : a = b) :
    HEq ((h ▸ t).closed N) (t.closed N) := by cases h; rfl

/-- Convert the two ground carrier transports before comparing the named leaf. -/
theorem global_iff (L : Link B F S) (M : Model F) (N : HOL4.Model S) (std : HOL4.FromLem.Standard B N.families)
    (r : Ref F 0) :
    HEq ((L.globals [] r).closed N) (r.eval M Fin.elim0) ↔ AgreesAt L M N Fin.elim0 r := by
  let τ := fun i => (ty B (r.args i)).subst (Fin.elim0 : Fin 0 → HOL4.Ty O 0)
  have env : params N.families τ = fun i => (r.args i).denote Fin.elim0 := by
    funext i
    have e := pointed_ty std Fin.elim0 (r.args i)
    rw [show params N.families (Fin.elim0 : Fin 0 → _) = Fin.elim0 from funext fun j => j.elim0] at e
    exact e
  have src := r.eval_term rfl M Fin.elim0 (Γ := Fin.elim0) (fun i => i.elim0)
  have dst := transport N (.const (reference L r) (L.declared _ _)) (reference_type L r)
  change _ ↔ HEq (N.value _ _ (L.declared _ r.sym) τ) (M _ r.sym (params N.families τ))
  rw [env, show τ = fun i => ty B (r.args i) from funext fun i => HOL4.Fam.subst_ground _ _]
  exact ⟨fun h => dst.symm.trans (h.trans src), fun h => dst.trans (h.trans src.symm)⟩

open HOL4.FromLem.Basic.Lowering (Required)

variable {p : Mapping.Plan} {reg w fs} {b : Elaboration.Build .hol reg w fs}
  {retain : Selection} {xs : Fields} {expand : Bool}
  {rs : List (Ref (Basic.Lowering.fragment p b.world B S) 0)} {N : HOL4.Model S}

theorem mixed_local_iff (std : @HOL4.FromLem.Standard O b.world.types B N.families)
    {k sig} {v : Shallow.Value b k sig} {job} {args : Fin sig.arity → Ty 0}
    (u : Mapping.Visible p b.world B S sig) (key : u.route.source = v.key)
    (rhs : Checked (.specialize v job args) retain (mixedTable rs) (Basic.Lowering.forget p b.world B S)
      (["hol", "def", u.route.target.thy, u.route.target.name] ++ xs) expand)
    (h : letI := b.world.types
      HEq ((Basic.Lowering.closed rhs.mixed).closed N) ((Ref.mk sig v.symbol args).eval b.world.runtime Fin.elim0)) :
    (rhs.mixedEquation u).closed N = true ↔ Required N Fin.elim0 ⟨sig, .named u, args⟩ := by
  let _ := b.world.types
  have sym := eq_of_heq (Sigma.mk.inj (Option.some.inj (u.resolved.symm.trans (key ▸ v.found)))).2
  rw [← sym] at h
  exact (HOL4.Term.denote_eq_iff _ _ _ _).trans ((Iff.intro (fun e => (heq_of_eq e).trans h)
    (fun e => eq_of_heq (e.trans h.symm))).trans (Proofs.global_iff (Mapping.link p b.world B S)
      (b.world.runtime.reduct (Mapping.forget p b.world B S)) N std ⟨sig, u, args⟩))

-- Restore the canonical product constructor without changing the
-- interpretation of any routed symbol. A valid plan excludes comma.
private noncomputable def withPair (N : HOL4.Model S) (std : @HOL4.FromLem.Standard _ T B N.families) :
    HOL4.Model S := by
  classical
  exact ⟨N.families, fun q s h =>
    if k : q = (Basic.Product.comma (O := O)).key ∧ s = Basic.Product.mkScheme B then
      k.2.symm ▸ (Basic.Product.model std).value (Basic.Product.comma (O := O)).key (Basic.Product.mkScheme B) rfl
    else N.value q s h⟩

theorem mixed_model (p : Mapping.Plan) (v : Elaboration.World)
    (sep : B.Separated) (data : v.rules.isSome) (eq : Lem.Library.Basic.Op.structural.Realized v.frame) :
    ∃ N : HOL4.Model S, @HOL4.FromLem.Standard _ v.types B N.families ∧
      ∀ {n} (σ : Fin n → HOL4.Ty O 0) (r : Ref (Basic.Lowering.fragment p v B S) n),
        Basic.Lowering.Required N σ r := by
  let _ := v.types
  obtain ⟨_, std⟩ := realize_types sep v.types
  obtain ⟨N, rfl, h⟩ := realize std (Mapping.link_injective p v B S) (v.runtime.reduct (Mapping.forget p v B S))
  refine ⟨withPair N std, std, ?_⟩
  rintro n σ ⟨s, c, args⟩
  cases c with
  | equality => exact eq
  | named r =>
    have ok := (p.property.2.2 r.route r.listed).2
    have ne : r.route.target ≠ (Basic.Product.comma (O := O)).key := by
      intro same
      rw [same, show Mapping.allowed (Basic.Product.comma (O := O)).key = false by rfl] at ok
      cases ok
    have g := h s r (fun i => (ty B (args i)).subst σ)
    simpa only [Basic.Lowering.Required, AgreesAt, Mapping.link, withPair, ne, false_and, ↓reduceDIte] using g
  | pair decl =>
    refine ⟨v.dataLaw data, fun x y => ?_⟩
    simp only [withPair, and_self, ↓reduceDIte]
    exact Basic.Product.model_coordinates std _ _ x y

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Proofs
