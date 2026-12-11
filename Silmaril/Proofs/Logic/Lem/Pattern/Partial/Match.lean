module

public import Silmaril.Logic.Lem.Pattern.Partial.Defs

public section
namespace Silmaril.Logic.Lem.Pattern.Partial.Proofs
open Core Linker

variable {I : TypeModel} {O : @Observations I} {F : Fragment} {M : @Model I F}
  {n : Nat} {l : Locals n} {a r : Ty n}

theorem atInput_returns (R : Resolver M n) (L : Includes M Lists.model)
    (u : Term F l.ctx a) (cs : List (Clause M l a r)) (δ : TyEnv n) (ρ : Env δ l.ctx) :
    Returns δ ρ (u.eval M δ ρ) cs (r.denote δ).point ((atInput R L u cs).eval M δ ρ) := by
  unfold atInput
  cases h : compileTotal? R.data u cs with
  | some t => exact .inl (compileTotal?_sound R.data δ ρ u h).2
  | none =>
    let d : Term F l.ctx r := Optional.defaultTerm R.data L R.primitives r
    change Returns δ ρ (u.eval M δ ρ) cs _ ((compile R.data u d cs).value.eval M δ ρ)
    by_cases ok : ∃ i y, First δ ρ (u.eval M δ ρ) cs i y
    · obtain ⟨i, y, hi⟩ := ok
      rw [(compile_hit R.data δ ρ u d hi).2]
      exact .inl ⟨i, hi⟩
    · refine .inr ⟨mt (first_exists_iff δ ρ _ cs).mpr ok, ?_⟩
      rw [(compile_miss R.data δ ρ u d ok).2]
      simp only [d, Optional.defaultTerm, Term.eval, Includes.eval, Data.eval_fst, Lists.eval_nil]
      rfl

end Silmaril.Logic.Lem.Pattern.Partial.Proofs

namespace Silmaril.Logic.Lem.Pattern.Partial.Proofs
open Core Elaboration Linker

variable {P : Profile} {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length}
  {src : Surface.Expr} {rows : Expression.Rows} {r : Ty ps.length}

private theorem of_total {f : Frame} {t : Term f.frag Γ r} {cs : List (Premise f.frag ps)}
    (h : Linker.step P f ns ps ls Γ (.cases (some src) rows) r t cs) :
    Step P f ns ps ls Γ (.cases (some src) rows) r t cs := by
  obtain ⟨lib, ev, l, s, spec⟩ := h
  let _ := f.types
  let _ := P.observations ev
  generalize ht : s.inward t = v at spec
  cases spec with
  | input u clauses _ input aligned cover first arities =>
    cases input
    have ne : rows ≠ [] := fun e =>
      cover.ne_nil (List.length_eq_zero_iff.mp (aligned.1.symm.trans (by rw [e]; rfl)))
    exact ⟨src, rows, rfl, ne, arities, lib, ev, l, s, _, u, clauses, aligned, rfl,
      fun δ ρ => .inl (ht.symm ▸ first δ ρ)⟩
  | function _ _ _ param _ _ _ _ => cases param

theorem origin {q : Rules} {v : World} {t : Term v.frag Γ r}
    (only : GovernedExpr P q (.cases (some src) rows)) (hr : v.rules = some (Partial.rules P q))
    (h : Lowers v ns ps ls Γ (.cases (some src) rows) r t.erase) :
    ∃ (w : World) (f : Extension w v) (u : Term w.frag Γ r) (cs : List (Premise w.frag ps)),
      t = u.map f.hom ∧ Step P w.frame ns ps ls Γ (.cases (some src) rows) r u cs ∧
      ∀ c ∈ cs, Lowers v ns ps c.locals c.ctx c.node c.type (c.term.map f.hom).erase := by
  generalize ht : t.erase = code at h
  cases h with
  | adapter w f _ _ hw rule =>
    rw [Option.some.inj (hw.symm.trans (f.rules_eq.symm.trans hr))] at rule
    exact (only.direct rule).elim
  | step w f _ u cs hw rule children =>
    rw [Option.some.inj (hw.symm.trans (f.rules_eq.symm.trans hr))] at rule
    exact ⟨w, f, u, cs, Term.erase_injective ht, rule.elim (fun e => of_total (only.children e)) id, children⟩

end Silmaril.Logic.Lem.Pattern.Partial.Proofs
