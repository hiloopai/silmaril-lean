module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.History
public import Silmaril.Logic.HOL4.FromLem.Mapping.Thms

/-! # Resolved HOL4 constants for the retained instances of a linked term -/

public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets

open Core Development
open Elaboration (World Extension)
open HOL4.FromLem

variable {O : HOL4.TypeOps} {S : HOL4.Signature O} {B : HOL4.FromLem.Library O}
  {T : TypeModel} {n d : Nat} {Γ : Ctx n d} {a : Ty n}

/-- Independent evaluation of a native operation turns a deep equation
at the composed substitution into exactly one `AgreesAt` check. -/
theorem hol4_slot_iff {F : Fragment} (L : Link B F S) (M : Model F) (N : HOL4.Model S)
    (σ : Fin n → HOL4.Ty O 0) (r : Ref F n) :
    let c := (reference L r).subst σ
    ∀ native : HOL4.Term S [] c.type,
      HEq (native.closed N) (M _ r.sym (params N.families c.args)) →
      (((HOL4.Term.const c (L.declared _ _)).eq native).closed N = true ↔ AgreesAt L M N σ r) := by
  intro c native op
  exact (HOL4.Term.denote_eq_iff _ _ _ _).trans
    ⟨fun eq => (heq_of_eq eq).trans op, fun ok => eq_of_heq (ok.trans op.symm)⟩

variable {u v : World} (e : Extension u v) (retain : Selection)
  {P : InstallPolicy} {C : Contract u.frag} {M : Model v.frag}
  (adm : Interpretation.mk T M ∈ (follow P e C).admitted)
  {plan : Mapping.Plan} {N : HOL4.Model S} (std : HOL4.FromLem.Standard B N.families)
  (σ : Fin n → HOL4.Ty O 0)

include adm std in
theorem hol4_value (t : Term v.frag Fin.elim0 a)
    (x : Mapping.Annotated plan B S (unfoldTerm e retain t)) (ok : Mapping.Compatible M N σ x) :
    HEq (((HOL4.FromLem.closed (Mapping.link plan v B S) x.val).subst σ).closed N)
      (t.value M (params N.families σ)) :=
  (Mapping.value M N σ x std ok).trans (heq_of_eq (unfold_eval e adm retain t _ _))

include adm std in
theorem hol4_iff (p : Term v.frag Γ .bool)
    (x : Mapping.Annotated plan B S (unfoldTerm e retain p)) (ok : Mapping.Compatible M N σ x) :
    (HOL4.room S).Sat (.mk N) (HOL4.FromLem.assertion (Mapping.link plan v B S) x.val.close σ) ↔
      ∀ xs, p.eval M (params N.families σ) xs = true :=
  (Mapping.sat M N σ x std ok).trans
    (forall_congr' fun xs => iff_of_eq (congrArg (· = true) (unfold_eval e adm retain p _ xs)))

include adm std in
/-- All presented closed equations, at every visible ground instance.
The two annotations must be compatible with the same model and plan. -/
theorem hol4_law (x y : Term v.frag Fin.elim0 a) (law : Lem.ToHOL.equation x y ∈ (follow P e C).laws)
    (s : Mapping.Annotated plan B S (unfoldTerm e retain x))
    (t : Mapping.Annotated plan B S (unfoldTerm e retain y))
    (hs : Mapping.Compatible M N σ s) (ht : Mapping.Compatible M N σ t) :
    let L := Mapping.link plan v B S
    (((HOL4.FromLem.closed L s.val).subst σ).eq ((HOL4.FromLem.closed L t.val).subst σ)).closed N = true :=
  (HOL4.Term.denote_eq_iff _ _ _ _).mpr (eq_of_heq ((hol4_value e retain adm std σ x s hs).trans
    ((heq_of_eq ((Lem.ToHOL.equation_holds_iff _ _ _).mp (adm.2 _ law) _ _)).trans
      (hol4_value e retain adm std σ y t ht).symm)))

/-- One model for *all* the visible symbols and all their instances.
Extra theory axioms on these symbols may restrict this expansion. -/
theorem hol4_expansion (M : @Model T v.frag) (sep : B.Separated)
    (A : Parameters B n) (δ : TyEnv n) :
    ∃ N : HOL4.Model S, @HOL4.FromLem.Standard _ T B N.families ∧ params N.families A.args = δ ∧
      Agrees (Mapping.link plan v B S) (M.reduct (Mapping.forget plan v B S)) N := by
  obtain ⟨_, std⟩ := realize_types sep T
  obtain ⟨_, hs, eq⟩ := A.assign std δ
  obtain ⟨N, rfl, ok⟩ := realize hs (Mapping.link_injective plan v B S) (M.reduct (Mapping.forget plan v B S))
  exact ⟨N, hs, eq, ok⟩

/-- Consequence over the admitted source models is exact on these
represented observations. Fresh parameter names let the reverse
direction range over all pointed type assignments. -/
theorem hol4_observations (ps : Set (Core.Sentence v.frag)) (p : Term v.frag Γ .bool)
    (x : Mapping.Annotated plan B S (unfoldTerm e retain p)) (sep : B.Separated) (args : Parameters B n) :
    (Development.plain.room ⟨v, follow P e C⟩).Entails ps p.close ↔
      ∀ A ∈ (follow P e C).admitted, (∀ q ∈ ps, q.holds A) → ∀ N : HOL4.Model S,
        @HOL4.FromLem.Standard _ A.types B N.families → Mapping.Compatible A.terms N args.args x →
        (HOL4.room S).Sat (.mk N) (HOL4.FromLem.assertion (Mapping.link plan v B S) x.val.close args.args) :=
  ⟨fun h A a hp N hs ok => (hol4_iff e retain a hs _ p x ok).mpr (h ⟨A, a⟩ hp _), fun h A hp δ => by
    obtain ⟨N, hs, rfl, ok⟩ := hol4_expansion (plan := plan) (S := S) A.val.terms sep args δ
    exact (hol4_iff e retain A.property hs _ p x (ok.uses _ _)).mp (h _ A.property hp N hs (ok.uses _ _))⟩

/-- Borrow a result using additional HOL4 facts only if they can all
hold together on each required assignment of each source premise model. -/
theorem hol4_borrow (ps : Set (Core.Sentence v.frag)) (p : Term v.frag Γ .bool)
    (x : Mapping.Annotated plan B S (unfoldTerm e retain p)) (E : Set (HOL4.Sentence S))
    (cover : ∀ A ∈ (follow P e C).admitted, (∀ q ∈ ps, q.holds A) → ∀ δ : TyEnv n,
      ∃ N : HOL4.Model S, @HOL4.FromLem.Standard _ A.types B N.families ∧ params N.families σ = δ ∧
        Mapping.Compatible A.terms N σ x ∧ ∀ h ∈ E, h.closed N = true)
    (proof : (HOL4.room S).Entails E (HOL4.FromLem.assertion (Mapping.link plan v B S) x.val.close σ)) :
    (Development.plain.room ⟨v, follow P e C⟩).Entails ps p.close := by
  intro A hp δ
  obtain ⟨N, hN, rfl, ok, facts⟩ := cover A.val A.property hp δ
  exact (hol4_iff e retain A.property hN σ p x ok).mp (proof (.mk N) facts)

end Silmaril.Logic.Lem.Standard.VerifiedTargets
