module

public import Silmaril.Logic.Lem.Pattern.Partial.Function.Defs

public section
namespace Silmaril.Logic.Lem.Pattern.Partial.Function.Proofs
open Core Elaboration Linker
variable {P : Profile} {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length}
  {rows : Expression.Rows} {r : Ty ps.length}

private theorem of_total {f : Frame} {t : Term f.frag Γ r} {cs : List (Premise f.frag ps)}
    (h : Linker.step P f ns ps ls Γ (.cases none rows) r t cs) :
    Step P f ns ps ls Γ (.cases none rows) r t cs := by
  obtain ⟨lib, ev, l, s, spec⟩ := h
  let _ := f.types
  let _ := P.observations ev
  generalize ht : s.inward t = v at spec
  cases spec with
  | input _ _ _ shape => cases shape
  | function ts clauses _ params aligned cover first arities =>
    cases params
    have ne : rows ≠ [] := fun e =>
      cover.ne_nil (List.length_eq_zero_iff.mp (aligned.1.symm.trans (by rw [e]; rfl)))
    exact .cases rows ne lib ev l s ts _ clauses t aligned arities
      (fun δ ρ xs => .inl (ht.symm ▸ first δ ρ xs))

theorem origin {q : Rules} {v : World} {t : Term v.frag Γ r}
    (only : GovernedExpr P q (.cases none rows)) (hr : v.rules = some (Partial.Function.rules P q))
    (h : Lowers v ns ps ls Γ (.cases none rows) r t.erase) :
    ∃ (w : World) (f : Extension w v) (u : Term w.frag Γ r) (cs : List (Premise w.frag ps)),
      t = u.map f.hom ∧ Step P w.frame ns ps ls Γ (.cases none rows) r u cs ∧
      ∀ c ∈ cs, Lowers v ns ps c.locals c.ctx c.node c.type (c.term.map f.hom).erase := by
  generalize ht : t.erase = code at h
  cases h with
  | adapter w f _ _ hw rule =>
    rw [Option.some.inj (hw.symm.trans (f.rules_eq.symm.trans hr))] at rule
    exact (only.direct rule).elim
  | step w f _ u cs hw rule children =>
    rw [Option.some.inj (hw.symm.trans (f.rules_eq.symm.trans hr))] at rule
    exact ⟨w, f, u, cs, Term.erase_injective ht, rule.elim (fun e => of_total (only.children e)) id, children⟩

end Silmaril.Logic.Lem.Pattern.Partial.Function.Proofs
