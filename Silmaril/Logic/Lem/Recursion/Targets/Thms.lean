module

public import Silmaril.Logic.Lem.Recursion.Targets.Closed
import Silmaril.Proofs.Logic.Lem.Recursion.ClosedTargets
import Silmaril.Proofs.Logic.Lem.Recursion.Targets

/-! # Transferring recursive equations and borrowing target consequence

`Group.Valid` is supplied by `extend_valid`, `checkedExtend_valid`,
`extendWF_valid` or a separate construction, such as `IsTail.valid`.
-/

public section

namespace Silmaril.Logic.Lem.Recursion

open Core

theorem closedTargets_iff {I : TypeModel} {n : Nat} {F : Fragment} {J : Type} {t : J → Ty n}
    (sides : (j : J) → Term F Fin.elim0 (t j) × Term F Fin.elim0 (t j)) (N : Model F) :
    ClosedTargets sides N ↔ ∀ j δ, (sides j).1.value N δ = (sides j).2.value N δ :=
  Proofs.closedTargets_iff sides N

variable {I : TypeModel} {n k : Nat} {F : Fragment} {S : Signature n k}
  {g : Group F S} {M : Model (F.sum S.fragment)}

namespace Group

namespace Valid

variable (valid : g.Valid M)

include valid

/-- Any common frame may be used, including a proof's frame with other hypotheses. -/
theorem isabelle_at {i : Fin k} {c : Clause F S (S.dom i) (S.cod i)} (hc : c ∈ (g.rules i).clauses)
    {L : ToIsabelle.Frame (target F S) n} {a b : Nat} (hl : L.Fits a (c.lhs i))
    (hr : L.Fits b c.body.lower) (δ : TyEnv n) :
    Isabelle.Pure.Valid (Isabelle.HOL.expand (L.model (M.sum builtinModel) δ)) (hl.equation hr) :=
  (hl.valid_equation_iff _ δ hr).mpr fun ρ =>
    (g.core_equation_iff M δ i c hc ρ).mpr (congrFun ((g.valid_iff M).mp valid δ) _)

theorem isabelle_sat {e : ToIsabelle.Judgment (target F S)} (he : e ∈ g.isabelleEquations) :
    e.holds (ToIsabelle.expand ⟨I, M.sum builtinModel⟩) := by
  obtain ⟨i, c, hc, rfl⟩ := he
  have hv := valid.isabelle_at hc (c.fits_lhs i) (c.fits_rhs i)
  rw [← ToIsabelle.decodeTable_encodeTable (M.sum builtinModel)] at hv
  exact hv

theorem isabelle_reflect (E : Set (Sentence (target F S))) (p : Sentence (target F S))
    (h : (ToIsabelle.plain.room _).Entails (g.isabelleEquations ∪ ToIsabelle.translate '' E)
      (ToIsabelle.translate p))
    (premises : ∀ q ∈ E, q.holds ⟨I, M.sum builtinModel⟩) : p.holds ⟨I, M.sum builtinModel⟩ :=
  Proofs.isabelle_reflect (fun _ he => valid.isabelle_sat he) E p h premises

open HOL4.FromLem

variable {O : HOL4.TypeOps} {H : HOL4.Signature O} {B : Library O}
  {L : Link B (target F S) H} {N : HOL4.Model H}

/-- All ground equations in every target model that realizes the linked
declarations and interprets the source carriers. -/
theorem hol4_sat (std : Standard B N.families) (agree : Agrees L (M.sum builtinModel) N)
    {e : HOL4.Sentence H} (he : e ∈ g.hol4Equations L) : (HOL4.room H).Sat (.mk N) e := by
  obtain ⟨i, c, hc, σ, rfl⟩ := he
  exact Proofs.hol4_sat i c valid std agree hc σ

/-- A separated library and injective naming allow simultaneous realization
of the entire group, including all ground instances. -/
theorem hol4_realize (sep : B.Separated) (inj : Function.Injective L.name) :
    ∃ N : HOL4.Model H, Standard B N.families ∧ Agrees L (M.sum builtinModel) N ∧
      ∀ e ∈ g.hol4Equations L, (HOL4.room H).Sat (.mk N) e := by
  obtain ⟨_, st⟩ := realize_types sep I
  obtain ⟨N, rfl, agree⟩ := realize st inj (M.sum builtinModel)
  exact ⟨N, st, agree, fun _ he => valid.hol4_sat st agree he⟩

/-- The target may use the group equations as premises. Fresh ground
parameters for the conclusion let its type assignment vary arbitrarily. -/
theorem hol4_reflect (sep : B.Separated) (inj : Function.Injective L.name)
    (E : Set (Sentence (target F S))) (p : Sentence (target F S)) (P : Parameters B p.params)
    (h : (HOL4.room H).Entails (g.hol4Equations L ∪ instances L E) (assertion L p P.args))
    (premises : ∀ q ∈ E, q.holds ⟨I, M.sum builtinModel⟩) : p.holds ⟨I, M.sum builtinModel⟩ :=
  Proofs.hol4_reflect valid sep inj E p P h premises

end Valid

/-- In the coherent target interpretation with the generated primitives fixed,
the clause judgments characterize exactly the validating interpretations. -/
theorem isabelle_iff (g : Group F S) (M : Model (F.sum S.fragment)) :
    (∀ e ∈ g.isabelleEquations, e.holds (ToIsabelle.expand ⟨I, M.sum builtinModel⟩)) ↔ g.Valid M :=
  ⟨Proofs.valid_of_isabelle, fun hv _ he => hv.isabelle_sat he⟩

end Group

end Silmaril.Logic.Lem.Recursion
