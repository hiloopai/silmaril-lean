module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering.Defs

/-! # From universal predicates and the installed Maybe equality to the ordinary bodies -/

public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering.Proofs
open Core Elaboration
open Indreln.Source.Adapter (maybeTy)
variable {w : World} (i : Input w) (q : Quant)
    (o : Options i) (l : Slot i .lookup) (eq : Comparison i inner (maybeTy V))
    (Q : Full i) (δ : TyEnv 2)

private theorem test_eval (ρ : @Env _ _ (types i.base) δ inner) :
    letI := types i.base
    (test i q o l eq).eval i.model δ ρ = true ↔
      (if q = .any then ¬ ρ 3 (ρ 1) (ρ 0) = true else ρ 3 (ρ 1) (ρ 0) = true) ∧
        ρ 2 (ρ 1) = some (ρ 0) := by
  let _ := types i.base
  unfold test
  erw [Sugar.eval_branch i.L]
  simp only [Term.eval]
  erw [read_lookup o, present]
  have branch (p b : Bool) : (if p then b else false) = true ↔ p = true ∧ b = true := by
    cases p <;> simp
  erw [branch, eq.law, (pack o V δ).injective.eq_iff]
  cases q
  · rfl
  · simp only [flip]
    erw [Sugar.eval_neg i.L]; rfl

theorem template_eval :
    letI := types i.base
    ∀ dk dv P m, (template i q o l eq Q).value i.model δ dk dv P m = true ↔
      q.pairs m (fun k v => P k v = true) := by
  let _ := types i.base
  intro dk dv P m
  simp only [template, Term.value, Term.eval]
  cases q <;> simp only [flip, Sugar.eval_neg, every_eval, test_eval, Quant.pairs, Map.anyPair, Map.allPairs] <;> rfl

theorem validated (s : sym w q)
    (ok : letI := types i.base
      ∀ δ ρ, (expand w i.target s.term).eval i.model δ ρ = (template i q o l eq Q).eval i.model δ ρ) :
    letI := types i.base
    ∀ dk dv P m, i.model sig s.sym δ dk dv P m = true ↔ q.pairs m (fun k v => P k v = true) := by
  let _ := types i.base
  have h := (expand_eval i.same i.target s.term δ (Recursion.emptyEnv δ)).symm.trans (ok δ _)
  have e : s.term.value i.model δ = i.model sig s.sym δ :=
    eq_of_heq ((Ref.mk sig s.sym Ty.param).eval_term sig.body.subst_id _ _ _)
  change s.term.value i.model δ = (template i q o l eq Q).value i.model δ at h
  rw [← e, h]
  exact template_eval i q o l eq Q δ

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering.Proofs
