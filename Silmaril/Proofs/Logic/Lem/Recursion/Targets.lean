module

public import Silmaril.Logic.Lem.Recursion.Targets.Defs

public section

namespace Silmaril.Logic.Lem.Recursion.Proofs

open Core

variable {n k d : Nat} {F : Fragment} {S : Signature n k}
  (i : Fin k) (c : Clause F S (S.dom i) (S.cod i))

section Isabelle

variable {I : TypeModel} {g : Group F S} {M : Model (F.sum S.fragment)}
    (hs : ∀ e ∈ g.isabelleEquations, e.holds (ToIsabelle.expand ⟨I, M.sum builtinModel⟩))

include hs

theorem valid_of_isabelle : g.Valid M := by
  apply (g.valid_iff M).mpr
  intro δ
  funext ⟨j, x⟩
  let fr := (g.rules j).select δ x
  have hc := (g.rules j).select_mem δ x
  let l := fr.toClause.fits_lhs j
  let r := fr.toClause.fits_rhs j
  have h := hs _ ⟨j, fr.toClause, hc, rfl⟩ δ
  have e := (l.valid_equation_iff (ToIsabelle.decodeTable (ToIsabelle.encodeTable (M.sum builtinModel)))
    δ r).mp h fr.env
  rw [ToIsabelle.decodeTable_encodeTable] at e
  rw [← (g.rules j).pattern_select δ x]
  exact (g.core_equation_iff M δ j _ hc fr.env).mp e

theorem isabelle_reflect (E : Set (Sentence (target F S))) (p : Sentence (target F S))
    (h : (ToIsabelle.plain.room _).Entails (g.isabelleEquations ∪ ToIsabelle.translate '' E)
      (ToIsabelle.translate p))
    (premises : ∀ q ∈ E, q.holds ⟨I, M.sum builtinModel⟩) : p.holds ⟨I, M.sum builtinModel⟩ := by
  let N := ToIsabelle.expand ⟨I, M.sum builtinModel⟩
  rw [← ToIsabelle.restrict_expand ⟨I, M.sum builtinModel⟩] at premises ⊢
  apply (ToIsabelle.satisfaction N p).mp
  apply h
  rintro _ (he | ⟨q, hq, rfl⟩)
  · exact hs _ he
  · exact (ToIsabelle.satisfaction N q).mpr (premises q hq)

end Isabelle

open HOL4.FromLem

variable {I : Core.TypeModel} {O : HOL4.TypeOps} {H : HOL4.Signature O} {B : Library O}
  {L : Link B (target F S) H} {N : HOL4.Model H}

private theorem quantify_true (σ : Fin n → HOL4.Ty O 0) (Γ : Ctx n d)
    (t : ∀ Δ, Slots B Γ Δ → HOL4.Term H Δ .bool)
    (h : ∀ Δ v η, ((t Δ v).subst σ).denote N η = true) :
    ((quantify Γ t).subst σ).closed N = true := by
  induction d with
  | zero => exact h _ _ _
  | succ d ih =>
    unfold quantify
    apply ih
    intro Δ v η
    exact (HOL4.Term.denote_all_iff _ N η).mpr fun _ => h _ _ _

theorem hol4_sat {g : Group F S} {M : Model (F.sum S.fragment)} (valid : g.Valid M)
    (std : Standard B N.families) (agree : Agrees L (M.sum builtinModel) N)
    (hc : c ∈ (g.rules i).clauses) (σ : Fin n → HOL4.Ty O 0) :
    (HOL4.room H).Sat (.mk N) (c.hol4Equation i L σ) := by
  apply quantify_true
  intro Δ v η
  let δ := params N.families σ
  let ρ : Env δ c.ctx := fun j =>
    cast (value_ty std σ (c.ctx j)) ((HOL4.Term.var ((v j).subst σ)).denote N η)
  have vars : ∀ j, HEq ((HOL4.Term.var ((v j).subst σ)).denote N η) (ρ j) :=
    fun j => (cast_heq _ _).symm
  have e := (g.core_equation_iff M δ i c hc ρ).mpr (congrFun ((g.valid_iff M).mp valid δ) _)
  apply (HOL4.Term.denote_eq_iff _ _ N η).mpr
  exact eq_of_heq ((eval_translate std agree σ (c.lhs i) v ρ η vars).trans
    ((heq_of_eq e).trans (eval_translate std agree σ c.body.lower v ρ η vars).symm))

theorem hol4_reflect {g : Group F S} {M : Model (F.sum S.fragment)} (valid : g.Valid M)
    (sep : B.Separated) (inj : Function.Injective L.name)
    (E : Set (Sentence (target F S))) (p : Sentence (target F S)) (P : Parameters B p.params)
    (h : (HOL4.room H).Entails (g.hol4Equations L ∪ instances L E) (assertion L p P.args))
    (premises : ∀ q ∈ E, q.holds ⟨I, M.sum builtinModel⟩) : p.holds ⟨I, M.sum builtinModel⟩ := by
  intro δ
  obtain ⟨_, std⟩ := realize_types sep I
  obtain ⟨_, st, he⟩ := P.assign std δ
  obtain ⟨N, rfl, agree⟩ := realize st inj (M.sum builtinModel)
  subst δ
  apply (assertion_iff st agree p P.args).mp
  apply h
  rintro _ (⟨j, clause, hc, σ, rfl⟩ | ⟨q, hq, σ, rfl⟩)
  · exact hol4_sat j clause valid st agree hc σ
  · exact (assertion_iff st agree q σ).mpr (premises q hq _)

end Silmaril.Logic.Lem.Recursion.Proofs
