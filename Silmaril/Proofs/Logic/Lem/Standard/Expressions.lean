module

public import Silmaril.Logic.Lem.Standard.Defs
public import Silmaril.Logic.Lem.Sugar.Adapter.Composition.Thms

/-! # Recovering first-match and collection rules in the composed policy -/

namespace Silmaril.Logic.Lem.Standard.Proofs
open Core Elaboration

variable {target : Surface.Target} (p : Prepared target) {w : Frame} {ns : Namespace}
  {ps ls : List String} {Γ : Ctx ps.length ls.length} {e : Surface.ExprNode} {a : Ty ps.length}
  {u : Term w.frag Γ a} {cs : List (Premise w.frag ps)}

private abbrev restricted (e : Surface.ExprNode) :=
  Sugar.Adapter.extensionOnly e = true ∨ Pattern.Linker.needsStep e

private theorem notResolved {v : World} {tree} (resolved : Resolved v ns ls e tree)
    (he : restricted e) : False := by
  cases resolved <;> rcases he with bad | bad <;> try cases bad
  all_goals simp_all [Pattern.Linker.needsStep]

private theorem noExpression (he : restricted e) (h : p.rules.expression w ns ps ls Γ e a u) : False := by
  rcases h with imp | ((l | ls | r) | ((((dt | n) | pat) | sug) | cls)) | (rel | ((ord | dir) | (tok | comb)))
  all_goals try contradiction
  · obtain ⟨_, _, rfl, _⟩ := p.importReference imp
    rcases he with bad | bad <;> cases bad
  · obtain ⟨_, h⟩ := l
    cases h <;> rcases he with bad | bad <;> cases bad
  · cases n; rcases he with bad | bad <;> cases bad
  · cases cls with
    | numeral => rcases he with bad | bad <;> cases bad
    | mk _ _ _ law =>
      obtain ⟨_, term, _, resolved, _⟩ := law
      exact notResolved resolved he
  · cases ord; rcases he with bad | bad <;> cases bad
  · cases dir; rcases he with bad | bad <;> cases bad
  · cases tok <;> rcases he with bad | bad <;> cases bad
  · cases comb <;> rcases he with bad | bad <;> cases bad

private theorem steps (he : restricted e) (h : p.rules.step w ns ps ls Γ e a u cs) :
    Pattern.Linker.step p.patterns w ns ps ls Γ e a u cs ∨ Sugar.Adapter.Step p.sugar w ns ps ls Γ e a u cs := by
  rcases h with imp | ((l | ls | r) | ((((dt | n) | pat) | sug) | cls)) | (rel | ((ord | dir) | (tok | comb)))
  all_goals try contradiction
  · exact (p.noImportStep imp).elim
  · cases dt with
    | split _ eq => cases e <;> first | cases eq | rcases he with bad | bad <;> cases bad
    | _ => rcases he with bad | bad <;> cases bad
  · obtain ⟨_, h⟩ := n
    cases h <;> rcases he with bad | bad <;> cases bad
  · exact .inl pat
  · exact .inr sug
  · cases cls; rcases he with bad | bad <;> cases bad
  · cases dir; rcases he with bad | bad <;> cases bad

public theorem sugar : Sugar.Adapter.Governed p.sugar p.rules := by
  intro f ns ps ls Γ e he a u
  refine ⟨noExpression p (.inl he), fun cs h => ?_⟩
  rcases steps p (.inl he) h with pat | sug
  · exact (Sugar.Adapter.Governed.patterns (t := target) p.patterns p.types f ns ps ls Γ e he a u).2 cs pat
  · exact sug

public theorem pattern {v : World} {code : Core.Linked v.frag ps.length ls.length}
    (hr : v.rules = some p.rules) (he : Pattern.Linker.needsStep e) (h : Lowers v ns ps ls Γ e a code) :
    Pattern.Linker.Origin p.patterns v ns ps ls Γ e a code := by
  cases h with
  | adapter w f _ _ hw rule =>
    rw [Option.some.inj (hw.symm.trans (f.rules_eq.symm.trans hr))] at rule
    exact (noExpression p (.inr he) rule).elim
  | step w f _ t cs hw rule children =>
    rw [Option.some.inj (hw.symm.trans (f.rules_eq.symm.trans hr))] at rule
    rcases steps p (.inr he) rule with pat | sug
    · exact ⟨w, f, t, cs, rfl, pat, children⟩
    · have active := sug.1
      cases e <;> (try cases he) <;> cases active
  | lam _ dom _ =>
    obtain ⟨_, _, eq, _⟩ := dom
    exact nomatch he.symm.trans eq
  | letIn eq _ _ => exact nomatch he.symm.trans eq
  | _ => cases he

end Silmaril.Logic.Lem.Standard.Proofs
