module

public import Silmaril.Logic.Milawa.Level5.Lambda.Defs
public import Silmaril.Logic.Milawa.Level5.Context.Defs
import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Level5.Context
import Silmaril.Proofs.Logic.Milawa.Level5.Equivalence
import Silmaril.Proofs.Logic.Milawa.Level5.Propositional

public section

namespace Silmaril.Milawa.Level5.Lambda.Proofs

open Level5.Proofs
open Level1 (Derives)
open Formula (pequal por pnot)

variable {ctx : Context} {p : Option Formula}

private inductive Related (ctx : Context) (p : Option Formula) : Arguments → Arguments → Prop where
  | nil : Related ctx p .nil .nil
  | cons {x y : Term} {xs ys : Arguments} :
    Derives ctx (withDisjunct p (pequal x y)) → Related ctx p xs ys →
    Related ctx p (.cons x xs) (.cons y ys)

private theorem Related.wf {xs ys : Arguments} (h : Related ctx p xs ys) :
    xs.wellFormed ctx.hasArity (fun _ => true) = true ∧
    ys.wellFormed ctx.hasArity (fun _ => true) = true := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons eq _ ih =>
    have ⟨wx, wy⟩ := Bool.and_eq_true_iff.mp (stripWellFormed eq)
    exact ⟨Bool.and_eq_true_iff.mpr ⟨wx, ih.1⟩, Bool.and_eq_true_iff.mpr ⟨wy, ih.2⟩⟩

private def withArgumentGuards (f : Formula) : Arguments → Arguments → Formula
  | .cons x xs, .cons y ys => por (pnot (pequal x y)) (withArgumentGuards f xs ys)
  | _, _ => f

private theorem Related.guardOk {xs ys : Arguments} (h : Related ctx p xs ys) (n : String)
    (left right : List Term) :
    Level1.functionalEqualityOk left right
      (withArgumentGuards (pequal (call n (left.reverse ++ xs.toList))
        (call n (right.reverse ++ ys.toList))) xs ys) = true := by
  induction h generalizing left right with
  | nil =>
    simp [withArgumentGuards, Level1.functionalEqualityOk, call, Arguments.toList]
    induction left.reverse <;> simp_all [Arguments.ofList, Arguments.toList]
    induction right.reverse <;> simp_all [Arguments.ofList, Arguments.toList]
  | cons _ _ ih =>
    simp only [withArgumentGuards, Level1.functionalEqualityOk]
    simpa [Arguments.toList, List.reverse_cons, List.append_assoc] using ih (_ :: left) (_ :: right)

private theorem Related.discharge {xs ys : Arguments} (h : Related ctx p xs ys) {f : Formula}
    (pf : Derives ctx (withDisjunct p (withArgumentGuards f xs ys))) : Derives ctx (withDisjunct p f) := by
  induction h with
  | nil => exact pf
  | cons eq _ ih => exact ih (usePremise p eq pf)

private theorem argsRoundtrip (a : Arguments) : Arguments.ofList a.toList = a := by
  cases a with
  | nil => rfl
  | cons x xs => simp [Arguments.ofList, Arguments.toList, argsRoundtrip xs]

private theorem argsGuardWf {xs ys : Arguments} (h : Related ctx p xs ys) {f : Formula}
    (wf : f.wellFormed ctx.hasArity = true) :
    (withArgumentGuards f xs ys).wellFormed ctx.hasArity = true := by
  induction h with
  | nil => exact wf
  | cons eq _ ih => exact orOk (stripWellFormed (f := pequal _ _) eq) ih

private theorem callCongr (sideOk : ∀ f ∈ p.toList, f.wellFormed ctx.hasArity = true) {n : String}
    {xs ys : Arguments} (h : Related ctx p xs ys)
    (wx : TermOk ctx (.call n xs)) (wy : TermOk ctx (.call n ys)) :
    Derives ctx (withDisjunct p (pequal (.call n xs) (.call n ys))) := by
  let f := pequal (.call n xs) (.call n ys)
  have ok : Level1.functionalEqualityOk [] [] (withArgumentGuards f xs ys) = true := by
    simpa [f, call, argsRoundtrip] using h.guardOk n [] []
  have wf : (withArgumentGuards f xs ys).wellFormed ctx.hasArity = true :=
    argsGuardWf h (pequalOk wx wy)
  have proof : Derives ctx (withArgumentGuards f xs ys) :=
    .step (method := .functionalEquality) (premises := []) (extras := .none)
      (by simp [Level1.step, ok, wf, formulaSyntax wf]) (by simp)
  exact h.discharge (weaken p sideOk (fun f hf => formulaSyntax (sideOk f hf)) proof)

private theorem beta {fs : List String} {body : Term} {as : Arguments}
    (wa : TermOk ctx (.lambda fs body as))
    (ws : TermOk ctx (body.substitute (fs.zip as.toList))) :
    Derives ctx (pequal (.lambda fs body as) (body.substitute (fs.zip as.toList))) := by
  have wf := pequalOk wa ws
  exact .step (method := .betaReduction) (premises := []) (extras := .none)
    (by simp [Level1.step, wf, formulaSyntax wf]) (by simp)

private theorem lookup (ad : SourceContext ctx) (sideOk : ∀ f ∈ p.toList, f.wellFormed ctx.hasArity = true)
    {xs ys : Arguments} (r : Related ctx p xs ys) (fs : List String) (n : String)
    (hn : TermOk ctx (.var n)) :
    Derives ctx (withDisjunct p (pequal (Term.substitute (fs.zip xs.toList) (.var n))
      (Term.substitute (fs.zip ys.toList) (.var n)))) := by
  induction r generalizing fs with
  | nil =>
    simpa [Arguments.toList, Term.substitute, List.lookup] using
      weaken p sideOk (fun f hf => formulaSyntax (sideOk f hf)) (eqRefl ad hn)
  | cons eq _ ih =>
    cases fs with
    | nil =>
      simpa [Term.substitute, List.lookup] using
        weaken p sideOk (fun f hf => formulaSyntax (sideOk f hf)) (eqRefl ad hn)
    | cons f fs =>
      cases he : (n == f) <;> simp [Term.substitute, Arguments.toList, List.lookup, he]
      · exact ih fs
      · exact eq

private theorem argsLength {as : Arguments} (s : Substitution) :
    (as.substitute s).length = as.length := by
  cases as with
  | nil => rfl
  | cons x xs => simp [Arguments.length, Arguments.substitute, argsLength (as := xs) s]

private theorem lambdaWf {fs : List String} {body : Term} {as : Arguments}
    (vars : fs.all variableName = true) (unique : fs.Nodup)
    (len : fs.length = as.length) (bodyOk : body.wellFormed ctx.hasArity fs.contains = true)
    (actualsOk : as.wellFormed ctx.hasArity (fun _ => true) = true) :
    TermOk ctx (.lambda fs body as) := by
  simp [TermOk, Term.wellFormed, vars, unique, len, bodyOk, actualsOk]

private theorem lambdaFromBody (ad : SourceContext ctx) (sideOk : ∀ f ∈ p.toList, f.wellFormed ctx.hasArity = true)
    {fs : List String} {body : Term} {xs ys : Arguments}
    (wx : TermOk ctx (.lambda fs body xs)) (wy : TermOk ctx (.lambda fs body ys))
    (pf : Derives ctx (withDisjunct p (pequal (body.substitute (fs.zip xs.toList))
      (body.substitute (fs.zip ys.toList))))) :
    Derives ctx (withDisjunct p (pequal (.lambda fs body xs) (.lambda fs body ys))) := by
  have ⟨wa, wb⟩ := Bool.and_eq_true_iff.mp (stripWellFormed pf)
  have x := weaken p sideOk (fun f hf => formulaSyntax (sideOk f hf)) (beta wx wa)
  have y := weaken p sideOk (fun f hf => formulaSyntax (sideOk f hf)) (beta wy wb)
  exact eqTrans ad p wx wb wy (eqTrans ad p wx wa wb x pf) (eqSym ad p wy wb y)

private abbrev SubstitutionsRelated (ctx : Context) (p : Option Formula) (s t : Substitution) :=
  ∀ n, TermOk ctx (.var n) → Derives ctx (withDisjunct p
    (pequal (Term.substitute s (.var n)) (Term.substitute t (.var n))))

mutual
  private theorem congrTerm (ad : SourceContext ctx) (sideOk : ∀ f ∈ p.toList, f.wellFormed ctx.hasArity = true)
      (body : Term) (s t : Substitution) (rel : SubstitutionsRelated ctx p s t)
      (wf : TermOk ctx body) :
      Derives ctx (withDisjunct p (pequal (body.substitute s) (body.substitute t))) := by
    cases body with
    | var n => exact rel n wf
    | quote value => exact weaken p sideOk (fun f hf => formulaSyntax (sideOk f hf)) (eqRefl ad wf)
    | call n as =>
      obtain ⟨guard, aw⟩ := Bool.and_eq_true_iff.mp wf
      have related := congrArgs ad sideOk as s t rel aw
      simp only [Term.substitute]
      apply callCongr sideOk related
      · exact Bool.and_eq_true_iff.mpr ⟨by simpa only [argsLength] using guard, related.wf.1⟩
      · exact Bool.and_eq_true_iff.mpr ⟨by simpa only [argsLength] using guard, related.wf.2⟩
    | lambda fs body as =>
      simp only [TermOk, Term.wellFormed, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at wf
      obtain ⟨⟨⟨⟨vars, unique⟩, len⟩, bodyOk⟩, aw⟩ := wf
      have r := congrArgs ad sideOk as s t rel aw
      have xw := lambdaWf vars unique (show fs.length = (as.substitute s).length by rwa [argsLength])
        bodyOk r.wf.1
      have yw := lambdaWf vars unique (show fs.length = (as.substitute t).length by rwa [argsLength])
        bodyOk r.wf.2
      have openBody : TermOk ctx body := termMono body (fun _ _ h => h) (fun _ _ => rfl) bodyOk
      exact lambdaFromBody ad sideOk xw yw
        (congrTerm ad sideOk body _ _ (fun n hn => lookup ad sideOk r fs n hn) openBody)

  private theorem congrArgs (ad : SourceContext ctx) (sideOk : ∀ f ∈ p.toList, f.wellFormed ctx.hasArity = true)
      (as : Arguments) (s t : Substitution) (rel : SubstitutionsRelated ctx p s t)
      (wf : as.wellFormed ctx.hasArity (fun _ => true) = true) :
      Related ctx p (as.substitute s) (as.substitute t) := by
    cases as with
    | nil => exact .nil
    | cons a as =>
      have ⟨wa, ws⟩ := Bool.and_eq_true_iff.mp wf
      exact .cons (congrTerm ad sideOk a s t rel wa) (congrArgs ad sideOk as s t rel ws)
end

private theorem decoded {fs : List Formula} {pairs : List (Term × Term)}
    (h : fs.mapM (pair p) = some pairs) (hyps : ∀ f ∈ fs, Derives ctx f) :
    fs.length = pairs.length ∧
    Related ctx p (Arguments.ofList (pairs.map Prod.fst)) (Arguments.ofList (pairs.map Prod.snd)) := by
  induction fs generalizing pairs with
  | nil =>
    have e := Option.some.inj h
    subst pairs
    exact ⟨rfl, .nil⟩
  | cons f fs ih =>
    cases ef : pair p f with
    | none => simp [ef] at h
    | some ab =>
      cases er : fs.mapM (pair p) with
      | none => simp [ef, er] at h
      | some rows =>
        have ep : ab :: rows = pairs := by simpa [ef, er] using h
        subst pairs
        obtain ⟨a, b⟩ := ab
        have eq : f = withDisjunct p (pequal a b) := by
          fun_cases pair p f <;> simp_all [pair]
          · cases p <;> simp_all [withDisjunct]
          · exact ef.1 ▸ ef.2 ▸ rfl
        have ⟨len, rel⟩ := ih er (fun g hg => hyps g (List.mem_cons_of_mem _ hg))
        exact ⟨by simp [len], .cons (eq ▸ hyps f (by simp)) rel⟩

private theorem lengthOfList (ts : List Term) : (Arguments.ofList ts).length = ts.length := by
  induction ts <;> simp_all [Arguments.length, Arguments.ofList]

private theorem extend {premises : List Formula} {pairs : List (Term × Term)}
    {formals : List String} {body : Term} (ad : SourceContext ctx) (h : premises.mapM (pair p) = some pairs)
    (hyps : ∀ f ∈ premises, Derives ctx f)
    (sideOk : ∀ f ∈ p.toList, f.wellFormed ctx.hasArity = true)
    (vars : formals.all variableName = true) (uniq : formals.Nodup)
    (len : premises.length = formals.length) (bodyOk : body.wellFormed ctx.hasArity formals.contains = true) :
    Derives ctx (withDisjunct p (equationOf formals body pairs)) := by
  obtain ⟨count, related⟩ := decoded h hyps
  have lenLeft : formals.length = (Arguments.ofList (pairs.map Prod.fst)).length := by
    simpa [lengthOfList] using len.symm.trans count
  have lenRight : formals.length = (Arguments.ofList (pairs.map Prod.snd)).length := by
    simpa [lengthOfList] using len.symm.trans count
  have wx := lambdaWf vars uniq lenLeft bodyOk related.wf.1
  have wy := lambdaWf vars uniq lenRight bodyOk related.wf.2
  have openBody : TermOk ctx body := termMono body (fun _ _ h => h) (fun _ _ => rfl) bodyOk
  exact lambdaFromBody ad sideOk wx wy (congrTerm ad sideOk body _ _
    (fun n hn => lookup ad sideOk related formals n hn) openBody)

set_option linter.unusedSimpArgs false in
theorem derives (ad : SourceContext ctx) {disjoined : Bool} {claim : Formula} {premises : List Formula}
    {formals : List String} {body : Term}
    (ok : sourceOk ctx disjoined claim premises formals body = true)
    (hyps : ∀ f ∈ premises, Derives ctx f) : Derives ctx claim := by
  simp only [sourceOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨vars, unique⟩, len⟩, bodyOk⟩, result⟩ := ok
  split at result
  · split at result
    · contradiction
    · rename_i pairs h
      obtain rfl := of_decide_eq_true result
      exact extend ad h hyps (by simp) vars unique len bodyOk
  · rename_i p rhs
    simp only [Bool.and_eq_true] at result
    obtain ⟨pw, result⟩ := result
    split at result
    · contradiction
    · rename_i pairs h
      obtain rfl := of_decide_eq_true result
      exact extend ad h hyps (by simpa) vars unique len bodyOk
  · contradiction

end Silmaril.Milawa.Level5.Lambda.Proofs
