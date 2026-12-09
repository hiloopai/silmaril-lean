module

public import Silmaril.Logic.Milawa.Level5.ClauseUpdate.Defs
public import Silmaril.Logic.Milawa.Level5.Context.Defs
import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Level5.Context
import Silmaril.Proofs.Logic.Milawa.Level5.Propositional
import Silmaril.Proofs.Logic.Milawa.Level5.Equivalence

public section

namespace Silmaril.Milawa.Level5.ClauseUpdate.Proofs

open Level5.Proofs
open Formula (pequal por)
open Level1 (Derives)

variable {ctx : Context}

private def row (kind : Kind) (ab : Term × Term) : Formula :=
  match kind with
  | .iff => equation "IFF" ab.1 ab.2
  | _ => pequal ab.1 ab.2

set_option linter.unusedSimpArgs false in
private theorem pair_eq {kind : Kind} {p : Option Formula} {f : Formula} {ab : Term × Term}
    (h : pair kind p f = some ab) : f = withDisjunct p (row kind ab) := by
  fun_cases pair kind p f <;> simp_all [pair, row, equation, call, Arguments.ofList]
  all_goals first
    | obtain rfl := h; rfl
    | split at h
      · rename_i heq
        obtain rfl := Option.some.inj h
        simp [heq]
      · contradiction

private theorem rowsDerive {kind : Kind} {p : Option Formula}
    {fs : List Formula} {pairs : List (Term × Term)}
    (h : fs.mapM (pair kind p) = some pairs) (hyps : ∀ f ∈ fs, Derives ctx f) :
    ∀ ab ∈ pairs, Derives ctx (withDisjunct p (row kind ab)) := by
  induction fs generalizing pairs with
  | nil =>
    have e := Option.some.inj h
    subst pairs
    simp
  | cons f fs ih =>
    simp only [List.mapM_cons] at h
    cases e : pair kind p f with
    | none => simp [e] at h
    | some ab =>
      cases es : fs.mapM (pair kind p) with
      | none => simp [e, es] at h
      | some tail =>
        have he : ab :: tail = pairs := by simpa [e, es] using h
        subst pairs
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact pair_eq e ▸ hyps f (by simp)
        · exact ih es (fun g hg => hyps g (List.mem_cons_of_mem _ hg)) x hx

private theorem replacement (ad : SourceContext ctx) (kind : Kind) (p : Option Formula)
    (ab : Term × Term) (eq : Derives ctx (withDisjunct p (row kind ab)))
    (lit : Derives ctx (withDisjunct p (literal ab.2))) :
    Derives ctx (withDisjunct p (literal ab.1)) :=
  match kind with
  | .iff => replaceIffLiteral ad p eq lit
  | .equal | .disjoined => replaceLiteral ad p eq lit

private theorem push (p : Option Formula) {l f : Formula}
    (wf : l.wellFormed ctx.hasArity = true) (pf : Derives ctx (withDisjunct p f)) :
    Derives ctx (por (withDisjunct p l) f) :=
  match p with
  | none => expand wf (formulaSyntax wf) pf
  | some _ => assoc (expandInside wf (formulaSyntax wf) pf)

private theorem pull (p : Option Formula) {l f : Formula}
    (pf : Derives ctx (por (withDisjunct p l) f)) : Derives ctx (withDisjunct p (por l f)) :=
  match p with
  | none => pf
  | some _ => assocRev pf

private theorem move (p : Option Formula) {l f : Formula}
    (pf : Derives ctx (withDisjunct p (por l f))) : Derives ctx (por (withDisjunct p f) l) :=
  match p with
  | none => commute pf
  | some _ => assoc (commuteRight pf)

private theorem changeHead (ad : SourceContext ctx) (kind : Kind) (p : Option Formula)
    (ab : Term × Term) {rest : Formula} (rowPf : Derives ctx (withDisjunct p (row kind ab)))
    (pf : Derives ctx (withDisjunct p (por (literal ab.2) rest))) :
    Derives ctx (withDisjunct p (por (literal ab.1) rest)) := by
  have wf := (Bool.and_eq_true_iff.mp (stripWellFormed pf)).2
  have out := replacement ad kind (some (withDisjunct p rest)) ab (push p wf rowPf) (move p pf)
  exact commuteWith p (pull p out)

private theorem update (ad : SourceContext ctx) (kind : Kind) (p : Option Formula)
    (head : Term × Term) (tail : List (Term × Term))
    (rows : ∀ ab ∈ head :: tail, Derives ctx (withDisjunct p (row kind ab)))
    (pf : Derives ctx (withDisjunct p (clause head.2 (tail.map Prod.snd)))) :
    Derives ctx (withDisjunct p (clause head.1 (tail.map Prod.fst))) := by
  cases tail with
  | nil => exact replacement ad kind p head (rows head (by simp)) pf
  | cons next rest =>
    have first := changeHead ad kind p head (rows head (by simp)) pf
    have lit := (Bool.and_eq_true_iff.mp (stripWellFormed first)).1
    have updated := update ad kind (some (withDisjunct p (literal head.1))) next rest
      (fun ab hab => push p lit (rows ab (List.mem_cons_of_mem _ hab)))
      (move p (commuteWith p first))
    exact pull p updated

private theorem infer_eq {kind : Kind} {first c : Formula} {p : Option Formula}
    (h : infer kind first = some (p, c)) : first = withDisjunct p c := by
  fun_cases infer kind first <;> simp_all [infer, withDisjunct] <;> rw [← h.1]

theorem derives (ad : SourceContext ctx) {kind : Kind} {claim : Formula} {premises : List Formula}
    (ok : sourceOk kind claim premises = true)
    (hyps : ∀ f ∈ premises, Derives ctx f) : Derives ctx claim := by
  obtain _ | ⟨main, _ | ⟨next, rest⟩⟩ := premises
  · cases ok
  · cases ok
  cases hm : infer kind main with
  | none => simp [sourceOk, hm] at ok
  | some m =>
    obtain ⟨p, c⟩ := m
    cases hn : pair kind p next with
    | none => simp [sourceOk, hm, hn] at ok
    | some ab =>
      cases hr : rest.mapM (pair kind p) with
      | none => simp [sourceOk, hm, hn, hr] at ok
      | some pairs =>
        have e : c = clause ab.2 (pairs.map Prod.snd) ∧
            claim = withDisjunct p (clause ab.1 (pairs.map Prod.fst)) := by
          simpa [sourceOk, hm, hn, hr] using ok
        obtain ⟨rfl, rfl⟩ := e
        refine update ad kind p ab pairs ?_ (infer_eq hm ▸ hyps main (by simp))
        intro row hrow
        rcases List.mem_cons.mp hrow with rfl | hrow
        · exact pair_eq hn ▸ hyps next (by simp)
        · exact rowsDerive hr (fun f hf => hyps f (by simp [hf])) row hrow

end Silmaril.Milawa.Level5.ClauseUpdate.Proofs
