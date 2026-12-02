module

public import Silmaril.Logic.Milawa.Level3.Fixed.Defs

public section

namespace Silmaril.Milawa.Level3.Fixed.Proofs

private theorem bind_append (a b : Holes) (env : Env) :
    (a.append b).bind env = (a.bind env).append (b.bind env) := by
  cases a
  cases b
  simp [Holes.append, Holes.bind, Captures.append]

mutual
  private theorem capture_term_eval (p : TermPattern) (env : Env) :
      p.capture (p.eval env) = some ((Holes.mk p.holes []).bind env) := by
    cases p with
    | hole => rfl
    | literal => simp [TermPattern.capture, TermPattern.eval, TermPattern.holes, Holes.bind]
    | call name ps =>
      simpa [TermPattern.capture, TermPattern.eval, TermPattern.holes] using capture_args_eval ps env

  private theorem capture_args_eval (ps : List TermPattern) (env : Env) :
      TermPattern.captureArgs ps (TermPattern.evalArgs env ps) =
        some ((Holes.mk (TermPattern.holesArgs ps) []).bind env) := by
    cases ps with
    | nil => rfl
    | cons p ps =>
      simp [TermPattern.captureArgs, TermPattern.evalArgs, TermPattern.holesArgs,
        capture_term_eval p env, capture_args_eval ps env, Holes.bind, Captures.append]
end

private theorem capture_formula_eval (p : FormulaPattern) (env : Env) :
    p.capture (p.eval env) = some (p.holes.bind env) := by
  cases p with
  | hole => rfl
  | equal a b =>
    simp [FormulaPattern.capture, FormulaPattern.eval, FormulaPattern.holes, capture_term_eval,
      Holes.bind, Captures.append]
  | neg p =>
    exact capture_formula_eval p env
  | or p q =>
    simp [FormulaPattern.capture, FormulaPattern.eval, FormulaPattern.holes,
      capture_formula_eval p env, capture_formula_eval q env, bind_append]

private theorem capture_formulas_eval (ps : List FormulaPattern) (env : Env) :
    captureFormulas ps (ps.map (FormulaPattern.eval env)) = some ((holesFormulas ps).bind env) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp [captureFormulas, holesFormulas, capture_formula_eval, ih, bind_append]

mutual
  private theorem term_congr (p : TermPattern) {a b : Env}
      (h : ∀ x ∈ p.holes, a.terms x = b.terms x) : p.eval a = p.eval b := by
    cases p with
    | hole x => exact h x (by simp [TermPattern.holes])
    | literal => rfl
    | call name ps =>
      exact congrArg (Term.call name) (args_congr ps h)

  private theorem args_congr (ps : List TermPattern) {a b : Env}
      (h : ∀ x ∈ TermPattern.holesArgs ps, a.terms x = b.terms x) :
      TermPattern.evalArgs a ps = TermPattern.evalArgs b ps := by
    cases ps with
    | nil => rfl
    | cons p ps =>
      simp only [TermPattern.holesArgs, List.mem_append] at h
      simp [TermPattern.evalArgs, term_congr p (fun x hx => h x (.inl hx)),
        args_congr ps (fun x hx => h x (.inr hx))]
end

private theorem formula_congr (p : FormulaPattern) {a b : Env}
    (ht : ∀ x ∈ p.holes.terms, a.terms x = b.terms x)
    (hf : ∀ x ∈ p.holes.formulas, a.formulas x = b.formulas x) :
    p.eval a = p.eval b := by
  induction p with
  | hole x => exact hf x (by simp [FormulaPattern.holes])
  | equal l r =>
    simp only [FormulaPattern.holes, List.mem_append] at ht
    simp [FormulaPattern.eval, term_congr l (fun x hx => ht x (.inl hx)),
      term_congr r (fun x hx => ht x (.inr hx))]
  | neg p ih => exact congrArg Formula.pnot (ih ht hf)
  | or p q ihp ihq =>
    simp only [FormulaPattern.holes, Holes.append, List.mem_append] at ht hf
    simp [FormulaPattern.eval, ihp (fun x hx => ht x (.inl hx)) (fun x hx => hf x (.inl hx)),
      ihq (fun x hx => ht x (.inr hx)) (fun x hx => hf x (.inr hx))]

private theorem formulas_congr (ps : List FormulaPattern) {a b : Env}
    (ht : ∀ x ∈ (holesFormulas ps).terms, a.terms x = b.terms x)
    (hf : ∀ x ∈ (holesFormulas ps).formulas, a.formulas x = b.formulas x) :
    ps.map (FormulaPattern.eval a) = ps.map (FormulaPattern.eval b) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [holesFormulas, Holes.append, List.mem_append] at ht hf
    simp [formula_congr p (fun x hx => ht x (.inl hx)) (fun x hx => hf x (.inl hx)),
      ih (fun x hx => ht x (.inr hx)) (fun x hx => hf x (.inr hx))]

private theorem guard_congr (g : Guard) {a b : Env}
    (h : ∀ x ∈ g.holes, a.terms x = b.terms x) :
    g.check a = g.check b := by
  cases g with
  | constant p => simp [Guard.check, term_congr p h]
  | distinct p q =>
    simp only [Guard.holes, List.mem_append] at h
    simp [Guard.check, term_congr p (fun x hx => h x (.inl hx)),
      term_congr q (fun x hx => h x (.inr hx))]

private theorem lookup_map {α : Type} (values : String → α) (keys : List String)
    {x : String} (mem : x ∈ keys) :
    (keys.map fun key => (key, values key)).lookup x = some (values x) := by
  induction keys with
  | nil => simp at mem
  | cons y ys ih =>
    by_cases h : x = y
    · subst y
      simp
    · have neq : (x == y) = false := by simpa using h
      simp [List.lookup_cons, neq, ih ((List.mem_cons.mp mem).resolve_left h)]

private theorem mem_holesArgs (p : TermPattern) {ps : List TermPattern} (mem : p ∈ ps) :
    ∀ x ∈ p.holes, x ∈ TermPattern.holesArgs ps := by
  induction ps with
  | nil => simp at mem
  | cons q qs ih =>
    intro x hx
    rw [TermPattern.holesArgs, List.mem_append]
    obtain rfl | later := List.mem_cons.mp mem
    · exact .inl hx
    · exact .inr (ih later x hx)

private theorem mem_holesFormulas (p : FormulaPattern) {ps : List FormulaPattern} (mem : p ∈ ps) :
    (∀ x ∈ p.holes.terms, x ∈ (holesFormulas ps).terms) ∧
    (∀ x ∈ p.holes.formulas, x ∈ (holesFormulas ps).formulas) := by
  induction ps with
  | nil => simp at mem
  | cons q qs ih =>
    simp only [holesFormulas, Holes.append, List.mem_append]
    obtain rfl | later := List.mem_cons.mp mem
    · exact ⟨fun _ hx => .inl hx, fun _ hx => .inl hx⟩
    · exact ⟨fun x hx => .inr ((ih later).1 x hx), fun x hx => .inr ((ih later).2 x hx)⟩

private theorem all_eq_on {α : Type} (xs : List α) {p q : α → Bool}
    (h : ∀ x ∈ xs, p x = q x) : xs.all p = xs.all q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [h x (by simp), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem supplied_congr {s : Schema} (bound : s.bound = true) (ctx : Context)
    {a b : Env} (ht : ∀ x ∈ s.holes.terms, a.terms x = b.terms x)
    (hf : ∀ x ∈ s.holes.formulas, a.formulas x = b.formulas x) :
    s.checkSupplied ctx a = s.checkSupplied ctx b := by
  simp only [Schema.bound, Holes.within, Bool.and_eq_true, List.all_eq_true,
    List.contains_iff_mem] at bound
  have termEq : s.terms.all (fun p => (p.eval a).wellFormed ctx.hasArity (fun _ => true)) =
      s.terms.all (fun p => (p.eval b).wellFormed ctx.hasArity (fun _ => true)) := by
    apply all_eq_on
    intro p hp
    rw [term_congr p (fun x hx => ht x (bound.1.1 x
      (List.mem_append_left _ (mem_holesArgs p hp x hx))))]
  have formulaEq : s.formulas.all (fun p => (p.eval a).wellFormed ctx.hasArity) =
      s.formulas.all (fun p => (p.eval b).wellFormed ctx.hasArity) := by
    apply all_eq_on
    intro p hp
    obtain ⟨mt, mf⟩ := mem_holesFormulas p hp
    rw [formula_congr p (fun x hx => ht x (bound.2.1 x (mt x hx)))
      (fun x hx => hf x (bound.2.2 x (mf x hx)))]
  have guardEq : s.guards.all (Guard.check a) = s.guards.all (Guard.check b) := by
    apply all_eq_on
    intro g hg
    exact guard_congr g fun x hx =>
      ht x (bound.1.1 x (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨g, hg, hx⟩)))
  simp only [Schema.checkSupplied, termEq, formulaEq, guardEq]

theorem matchStep_spec {s : Schema} {ctx : Context} {tag : String}
    {claim : Formula} {children : List Formula} {extras : Extras} {env : Env}
    (matched : s.matchStep ctx tag claim children extras = some env) :
    tag = s.name ∧ extras.isNil = true ∧ s.result.eval env = claim ∧
      s.premises.map (FormulaPattern.eval env) = children ∧ s.checkSupplied ctx env = true := by
  unfold Schema.matchStep at matched
  by_cases h : tag = s.name <;> by_cases nilExtras : extras.isNil = true <;>
    simp [h, nilExtras] at matched
  cases hc : captureFormulas (s.result :: s.premises) (claim :: children) <;> simp [hc] at matched
  obtain ⟨⟨⟨he, hs⟩, supplied⟩, rfl⟩ := matched
  exact ⟨h, nilExtras, he, hs, supplied⟩

theorem check_iff_source {s : Schema} (bound : s.bound = true) (ctx : Context)
    (tag : String) (claim : Formula) (children : List Formula) (extras : Extras) :
    s.check ctx tag claim children extras = true ↔ s.SourceAccepts ctx tag claim children extras := by
  constructor
  · intro h
    obtain ⟨env, matched⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨ht, he, hc, hs, hg⟩ := matchStep_spec matched
    exact ⟨ht, he, env, hc, hs, hg⟩
  · rintro ⟨rfl, nilExtras, env, rfl, rfl, supplied⟩
    let newEnv := (s.holes.bind env).env
    have ht (x : String) (hx : x ∈ s.holes.terms) : newEnv.terms x = env.terms x := by
      simp [newEnv, Captures.env, Holes.bind, lookup_map env.terms s.holes.terms hx]
    have hf (x : String) (hx : x ∈ s.holes.formulas) : newEnv.formulas x = env.formulas x := by
      simp [newEnv, Captures.env, Holes.bind, lookup_map env.formulas s.holes.formulas hx]
    have eqs := formulas_congr (s.result :: s.premises) ht hf
    have checked := (supplied_congr bound ctx ht hf).trans supplied
    have cap := capture_formulas_eval (s.result :: s.premises) env
    simp only [Schema.check, Schema.matchStep, bne_self_eq_false, nilExtras, Bool.not_true,
      Bool.or_self]
    change ((captureFormulas _ ((s.result :: s.premises).map (FormulaPattern.eval env))).bind _).isSome = true
    rw [cap]
    change (if decide ((s.result :: s.premises).map (FormulaPattern.eval newEnv) =
      (s.result :: s.premises).map (FormulaPattern.eval env)) && s.checkSupplied ctx newEnv then
        some newEnv else none).isSome = true
    simp [eqs, checked]

end Silmaril.Milawa.Level3.Fixed.Proofs
