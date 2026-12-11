module

public import Silmaril.Logic.Lem.Indreln.Source.Mapped.Link.Defs

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Mapped.Proofs

open Core
open Elaboration (World Frame Key)

variable {w v z : World} {s : Elaboration.Scope} {rs : List Surface.Relation} {rules : List Surface.Rule}
  {g : Scoped w s rs rules} {Q : Adapter.Full w.types} {C : g.Codecs}

theorem after (h : Represents g Q C v.frame) (e : Elaboration.Extension v z) :
    Represents g Q C z.frame := by
  obtain ⟨ht, f, hm, keys⟩ := h
  exact ⟨e.types_eq.trans ht, f.comp e.hom,
    (congrArg (@Model.reduct w.types _ _ f) (e.runtimeAt_reduct ht)).trans hm,
    fun c => e.lookup (keys c)⟩

theorem sentences {a : Frame} (h : Represents g Q C a) :
    ∃ f : Hom (w.frag.sum g.fragment) a.frag,
      (∀ c, a.lookup (s.key (g.spelling c)) = some (c.map (Hom.right.comp f))) ∧
      ∀ p : Sentence (w.frag.sum g.fragment),
        (p.map f).holds ⟨a.types, a.runtime⟩ ↔
          p.holds ⟨w.types, @Model.sum w.types _ _ w.runtime (g.model Q C)⟩ := by
  obtain ⟨ht, f, hm, keys⟩ := h
  have eq : (⟨a.types, a.runtime⟩ : Interpretation a.frag) = ⟨w.types, a.runtimeAt ht⟩ := by
    cases a; cases ht; rfl
  exact ⟨f, keys, fun p => by rw [eq, Sentence.holds_map, Interpretation.reduct, hm]⟩

theorem checker_exact {a : Frame} (h : Represents g Q C a) (i : Fin rs.length) (hc : (rs.get i).check.isSome) :
    ∃ (ht : a.types = w.types) (x : a.frag.Const ⟨0, g.checkerType i⟩),
      a.lookup (s.key ((rs.get i).check.get hc).val) = some ⟨_, x⟩ ∧
      ∀ xs : Args w.types g.sig Fin.elim0 i,
        (∃ v, (C.results.maybeAt Fin.elim0 _).symm (a.runtimeAt ht _ x Fin.elim0 v) =
          some (Adapter.bundle C.results Fin.elim0 (g.sig i).types xs)) ↔ xs ∈ g.denotes i := by
  obtain ⟨ht, f, eq, keys⟩ := h
  let sym : (w.frag.sum g.fragment).Const ⟨0, g.checkerType i⟩ := .inr (.check i hc)
  refine ⟨ht, f _ sym, keys ⟨_, .check i hc⟩, fun xs => ?_⟩
  have value : a.runtimeAt ht _ (f _ sym) Fin.elim0 = g.checker Q i C hc :=
    congrFun (congrFun (congrFun eq _) sym) Fin.elim0
  rw [value]
  exact g.checker_exact Q i C hc xs

variable {r : Elaboration.Rules} {level : String → Nat} {D : TypeModel} {inputs : List Surface.File}

theorem source_relations (own : Adapter.OwnsRelations r)
    (a : Elaboration.DevelopmentWith ((policy r.target level).union r rfl) D inputs)
    {ts path} (src : Elaboration.InSources inputs path (.relations ts rs rules)) (on : Elaboration.selected r.target ts) :
    Realized level a.world.frame path rs rules ∨ Adapter.Realized a.world path rs rules := by
  obtain ⟨s, span, pub, pathEq, _, w, job, ext, _⟩ := a.adapted src on rfl
  obtain ⟨r', hr, hj⟩ := job.justified
  have he : some ((policy r.target level).union r rfl) = some r' :=
    a.files.extension.rules_eq.symm.trans (ext.rules_eq.trans (job.extension.rules_eq.trans hr))
  cases Option.some.inj he
  rcases hj with ((h | h) | ⟨cs, h | h, _⟩)
  · obtain ⟨_, _, _, u, b, q, c, he, _, _, _, ha, ord, rep⟩ := h
    cases he
    exact .inl ⟨u, s, b, q, c, pathEq, ha, ord, after rep ext⟩
  · exact .inr (pathEq ▸ Adapter.realized_of_justified (own _ _ _ _ _ _ _ _ (.inl h)) ext)
  · exact h.elim
  · exact .inr (pathEq ▸ Adapter.realized_of_justified (own _ _ _ _ _ _ _ _ (.inr ⟨cs, h⟩)) ext)

private theorem noMention {ban e} (h : Ordinary ban e) : mentions ban e = false := by
  induction h <;> simp_all [mentions]

private theorem noNested {ban e} (h : Ordinary ban e) : nested ban e = false := by
  fun_induction nested ban e with
  | case1 => cases h with | app _ hx => exact noMention hx
  | case2 | case3 => cases h; apply_assumption; assumption
  | case4 =>
    cases h with | binop op =>
      cases op with | app l r =>
        cases l with | app _ a => simp_all
  | case5 => rfl

private theorem spine_clean {ban e x args} (sp : Spine e x args)
    (ok : ∀ a ∈ args, Ordinary ban a.val) : nested ban e = false := by
  induction sp with
  | ident => rfl
  | app => exact noMention (ok _ (List.mem_append_right _ (List.mem_singleton_self _)))
  | paren _ ih | block _ ih => exact ih ok

private theorem direct {m} {names : Fin m → String} {arity e} (h : Positive names arity e) :
    nested (List.ofFn names) e = false := by
  induction h with
  | test h => exact noNested h
  | call h sat => obtain ⟨_, _, _, ok⟩ := sat; exact spine_clean h ok
  | paren _ ih | block _ ih => exact ih
  | both _ _ _ a b => simp [nested, a, b]

theorem no_direct (h : hasNested rs rules) {path} : ¬ Adapter.Realized w path rs rules := by
  rintro ⟨_, _, b, _⟩
  obtain ⟨r, mem, hit⟩ := List.any_eq_true.mp h
  exact Bool.noConfusion (hit.symm.trans (direct (b.source_positive r mem).2))

end Silmaril.Logic.Lem.Indreln.Source.Mapped.Proofs
