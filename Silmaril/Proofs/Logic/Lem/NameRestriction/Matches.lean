module

public import Silmaril.Logic.Lem.NameRestriction.Binders
public import Silmaril.Logic.Lem.Pattern.Thms
public import Silmaril.Logic.Lem.Pattern.Linker.Expression.Defs

public section
namespace Silmaril.Logic.Lem.NameRestriction.Proofs
open Core Pattern Elaboration
variable {I : TypeModel} {O : @Observations I} {F : Fragment} {M : @Model I F} {n d : Nat}
    {Γ : Ctx n d} {a r : Ty n} {l : Locals n} {ns : Namespace} {rs : Table}

private theorem strip_add (m k : Nat) (t : Linked F n d) :
    stripArgs (m+k) t = (stripArgs k t).bind (stripArgs m) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih => cases t <;> first | rfl | exact ih _

theorem strip_feed (p : Pat M a) (u : Term F Γ a) (f : Term F Γ (p.arrows r)) :
    stripArgs (p.scope []).length (p.feed u f).erase = some f.erase := by
  induction p generalizing r with
  | wild | bind _ => rfl
  | via z _ ih => exact ih (z.select u) f
  | both p q ih ik =>
    simp only [Pat.feed, Pat.scope]
    rw [Pat.scope_eq q, List.length_append, Nat.add_comm, strip_add, ik, Option.bind_some]
    exact ih u f

theorem row_iff {ls : List String} {C : Ctx n ls.length} {src rhs : Surface.Expr} {p rows}
    {f : Ref F n} {test hit rest : Linked F n ls.length} :
    Safe rs ns ls C (.cases (some src) ((p, rhs) :: rows)) (.app (.app (.app (.global f) test) hit) rest) ↔
      (∃ u, stripArgs (rowParams ns p ls).length hit = some u ∧ Safe rs ns ls C (curry (rowParams ns p ls) rhs).val u) ∧
      Safe rs ns ls C (.cases (some src) rows) rest := by
  constructor
  · rintro ⟨_, sites, ok⟩
    cases sites with
    | row h x y =>
      exact ⟨⟨_, h, _, x, fun i m => ok i (List.mem_append_left _ m)⟩,
        _, y, fun i m => ok i (List.mem_append_right _ m)⟩
  · rintro ⟨⟨_, h, _, a, ha⟩, _, b, hb⟩
    exact ⟨_, .row h a b, fun i m => (List.mem_append.mp m).elim (ha i) (hb i)⟩

variable {ls : List String} {C : Ctx n ls.length} (src : Surface.Expr)
    (D : Includes M Data.model) (lift : {b : Ty n} → Term F l.ctx b → Term F C b)
    (u : Term F C a) (fallback : Term F C r) {rows : List (Surface.Pattern × Surface.Expr)}
    {cs : List (Clause M l a r)}

theorem compiled_iff
    (counts : List.Forall₂ (fun row c => (rowParams ns row.1 ls).length = (c.pat.scope []).length) rows cs) :
    Safe rs ns ls C (.cases (some src) rows) (Pattern.compileWith D lift u fallback cs).value.erase ↔
      (∃ xs, scrutinee? ls C src = some xs ∧ ∀ i ∈ xs, Allowed rs i.type i.name.val) ∧
      List.Forall₂ (fun row c => Safe rs ns ls C (curry (rowParams ns row.1 ls) row.2).val
        (lift (c.pat.close l c.body)).erase) rows cs := by
  induction counts with
  | nil =>
    constructor
    · rintro ⟨_, h, ok⟩
      cases h with | endRows eq => exact ⟨⟨_, eq, ok⟩,.nil⟩
    · rintro ⟨⟨xs, h, ok⟩, _⟩
      exact ⟨xs, .endRows h, ok⟩
  | @cons row c rows cs hc _ ih =>
    obtain ⟨p, rhs⟩ := row
    dsimp only at hc
    simp only [Pattern.compileWith, branch, Data.cond, Term.map, Term.erase]
    rw [row_iff, hc, strip_feed, ih]
    constructor
    · rintro ⟨⟨_, eq, ok⟩, sub, more⟩
      cases Option.some.inj eq
      exact ⟨sub, .cons ok more⟩
    · rintro ⟨sub, more⟩
      cases more with
      | cons h tl => exact ⟨⟨_, rfl, h⟩, sub, tl⟩

private def leading {d : Nat} : Linked F n d → List (Ty n)
  | .lam t b => t :: leading b
  | _ => []

private theorem domains (p : Pat M a) (b : Term F (p.scope l).ctx r) :
    leading (p.close l b).erase = ((p.scope []).reverse.map Prod.snd) ++ leading b.erase := by
  induction p generalizing l r with
  | wild | bind _ => rfl
  | via _ _ ih => exact ih b
  | both p q ih ik =>
    change Term F (q.scope (p.scope l)).ctx r at b
    change leading (p.close l (q.close (p.scope l) b)).erase =
      (q.scope (p.scope [])).reverse.map Prod.snd ++ leading b.erase
    rw [ih (l := l) (q.close (p.scope l) b), ik (l := p.scope l) b, Pat.scope_eq q (p.scope []), List.reverse_append, List.map_append, List.append_assoc]

private theorem accepts_binders {ds : Locals n} {sp rhs} {z : Linked F n ls.length} {more}
    (h : Safe rs ns ls C (curry (ds.map (fun d => binder sp d.1)) rhs).val z)
    (shape : leading z = ds.map Prod.snd ++ more) :
    ∀ x ∈ ds, Allowed rs x.2 x.1 := by
  induction ds generalizing ls with
  | nil => simp
  | cons x ds ih =>
    cases z <;> simp only [leading, List.map_cons, List.cons_append, List.cons.injEq, reduceCtorEq] at shape
    rename_i t body
    have src : Safe rs ns ls C (.lambda (binder sp x.1 :: ds.map (fun d => binder sp d.1)) rhs)
      (.lam t body) := h
    have ok := Safe.lambda (ty := none) (x := ⟨sp, x.1⟩) (by rfl) src
    have head : Allowed rs x.2 x.1 := by rw [← shape.1]; exact ok.1
    exact List.forall_mem_cons.mpr ⟨head, ih ok.2 shape.2⟩

private theorem leading_binders (p : Pat M a) (b : Term F (p.scope l).ctx r) {pat : Surface.Pattern} {rhs : Surface.Expr}
    {z : Linked F n ls.length} (eq : leading z = leading (p.close l b).erase)
    (names : rowNames ns ls pat = (p.scope []).map Prod.fst)
    (safe : Safe rs ns ls C (curry (rowParams ns pat ls) rhs).val z) :
    ∀ x ∈ p.scope [], Allowed rs x.2 x.1 := by
  have shape := eq.trans (domains p b)
  rw [rowParams, names, ← List.map_reverse, List.map_map] at safe
  have ok := accepts_binders safe shape
  simpa only [List.mem_reverse] using ok

theorem closed_binders (p : Pat M a) (b : Term F (p.scope l).ctx r) {pat : Surface.Pattern} {rhs : Surface.Expr}
    {z : Linked F n ls.length} (eq : ls.length = l.length)
    (code : HEq z (p.close l b).erase)
    (names : rowNames ns ls pat = (p.scope []).map Prod.fst)
    (safe : Safe rs ns ls C (curry (rowParams ns pat ls) rhs).val z) :
    ∀ x ∈ p.scope [], Allowed rs x.2 x.1 := by
  have same {m k} {x : Linked F n m} {y : Linked F n k} (h : m = k) (e : HEq x y) :
      leading x = leading y := by cases h; cases e; rfl
  exact leading_binders p b (same eq code) names safe

open Pattern.Linker (Telescope SameScope)

private def castTerm {s t : Telescope n} (h : s = t) (x : Term F s.2 a) : Term F t.2 a :=
  cast (congrArg (fun ts : Telescope n => Term F ts.2 a) h) x

private theorem cast_compile {t : Telescope n} (h : (⟨_, l.ctx⟩ : Telescope n) = t)
    (x : Term F l.ctx a) (z : Term F l.ctx r) :
    castTerm h (Pattern.compile D x z cs).value =
      (Pattern.compileWith D (fun y => castTerm h y) (castTerm h x) (castTerm h z) cs).value := by
  cases h; rfl

private theorem leading_cast {s t : Telescope n} (h : s = t) (x : Term F s.2 a) :
    leading (castTerm h x).erase = leading x.erase := by cases h; rfl

private theorem direct_sub {b body} {t v : Linked F n ls.length}
    (pat : (bindingRhs b).all fun h => (ns.constructorAt [h.1.val]).isSome)
    (safe : Safe rs ns ls C (.letIn b body) t)
    (feed : stripArgs (rowParams ns (Shape.localRow ns b).1 ls).length t = some v) :
    (∃ xs, scrutinee? ls C (Shape.localRow ns b).2 = some xs ∧ ∀ i ∈ xs, Allowed rs i.type i.name.val) ∧
    (leading v = [] ∨ Safe rs ns ls C (curry (rowParams ns (Shape.localRow ns b).1 ls) body).val v) := by
  obtain ⟨_,sites,ok⟩ := safe
  cases sites with
  | letIn spell var _ _ => simp [spell,var] at pat
  | letCases sub =>
    unfold localCases at sub
    cases sub with
    | row _ _ tail =>
      cases tail with
      | endRows inp =>
        refine ⟨⟨_,inp,fun i mem => ok i (List.mem_append_right _ mem)⟩, .inl ?_⟩
        generalize (rowParams ns (Shape.localRow ns b).1 ls).length = k at feed
        rcases k with _|_|_|_|k <;> simp only [stripArgs, Option.some.injEq, reduceCtorEq] at feed
        all_goals subst v; rfl
  | letDirect _ inp eq sub =>
    cases Option.some.inj (eq.symm.trans feed)
    exact ⟨⟨_,inp, fun i mem => ok i (List.mem_append_left _ mem)⟩,
      .inr ⟨_,sub,fun i mem => ok i (List.mem_append_right _ mem)⟩⟩

private theorem strip_out {t : Telescope n} (h : (⟨_, l.ctx⟩ : Telescope n) = t)
    (p : Pat M a) (u : Term F l.ctx a) (f : Term F l.ctx (p.arrows r)) :
    stripArgs (p.scope []).length (castTerm h (p.feed u f)).erase = some (castTerm h f).erase := by
  cases h; exact strip_feed p u f

theorem direct_binders (s : SameScope l ls C) {b body} (p : Pat M a)
    (x : Term F l.ctx a) (rhs : Term F (p.scope l).ctx r)
    (names : rowNames ns ls (Shape.localRow ns b).1 = (p.scope []).map Prod.fst)
    (pat : (bindingRhs b).all fun h => (ns.constructorAt [h.1.val]).isSome)
    (safe : Safe rs ns ls C (.letIn b body) (s.outward (p.feed x (p.close l rhs))).erase) :
    (∃ xs, scrutinee? ls C (Shape.localRow ns b).2 = some xs ∧ ∀ i ∈ xs, Allowed rs i.type i.name.val) ∧
    ∀ x ∈ p.scope [], Allowed rs x.2 x.1 := by
  have len : (rowParams ns (Shape.localRow ns b).1 ls).length = (p.scope []).length := by
    simp [rowParams, names]
  have eq := strip_out s.types p x (p.close l rhs)
  rw [← len] at eq
  obtain ⟨inp,ok | ok⟩ := direct_sub pat safe eq
  · rw [leading_cast, domains] at ok
    have empty : p.scope [] = [] := by simpa using (List.append_eq_nil_iff.mp ok).1
    exact ⟨inp, by simp [empty]⟩
  · exact ⟨inp, leading_binders p rhs (leading_cast s.types _) names ok⟩

private theorem leading_rename {k} {Γ' : Ctx n k} (f : Indreln.Binders.Ren Γ Γ') (t : Term F Γ a) :
    leading (Indreln.Binders.rename f t).erase = leading t.erase := by
  induction t generalizing k with
  | lam _ ih => exact congrArg (_ :: ·) (ih _)
  | var i =>
    have aux (j : Fin k) (b : Ty n) (h : Γ' j = b) :
        leading (h ▸ Term.var (F := F) (Γ := Γ') j).erase = [] := by cases h; rfl
    exact aux _ _ (f i).2
  | app | global | bool => rfl

private theorem lifted_rows
    (domainsEq : ∀ {b} (x : Term F l.ctx b), leading (lift x).erase = leading x.erase)
    (names : List.Forall₂ (fun row c => rowNames ns ls row.1 = (c.pat.scope []).map Prod.fst) rows cs)
    (safe : Safe rs ns ls C (.cases (some src) rows) (Pattern.compileWith D lift u fallback cs).value.erase) :
    ∀ c ∈ cs, ∀ b ∈ c.pat.scope [], Allowed rs b.2 b.1 := by
  have sizes : List.Forall₂ (fun row c => (rowParams ns row.1 ls).length = (c.pat.scope []).length) rows cs := by
    clear safe
    induction names with
    | nil => exact .nil
    | cons eq _ ih => exact .cons (by simp [rowParams, eq]) ih
  have arms := ((compiled_iff src D lift u fallback sizes).mp safe).2
  clear safe sizes
  induction names with
  | nil => simp
  | cons name _ ih =>
    cases arms with
    | cons h tl =>
      rw [List.forall_mem_cons]
      exact ⟨leading_binders _ _ (domainsEq _) name h, ih tl⟩

theorem input_rows (s : SameScope l ls C) (x : Term F l.ctx a) (z : Term F l.ctx r)
    (names : List.Forall₂ (fun row c => rowNames ns ls row.1 = (c.pat.scope []).map Prod.fst) rows cs)
    (safe : Safe rs ns ls C (.cases (some src) rows) (s.outward (Pattern.compile D x z cs).value).erase) :
    ∀ c ∈ cs, ∀ b ∈ c.pat.scope [], Allowed rs b.2 b.1 := by
  have eq := cast_compile D (cs := cs) s.types x z
  change s.outward (Pattern.compile D x z cs).value =
    (Pattern.compileWith D s.outward (s.outward x) (s.outward z) cs).value at eq
  rw [eq] at safe
  exact lifted_rows src D s.outward _ _ (fun t => leading_cast s.types t) names safe

private theorem cast_matrix {t : Telescope n} (h : (⟨_, l.ctx⟩ : Telescope n) = t)
    {b} (cur : Term F l.ctx (.arr (.arr a r) b)) (z : Term F (l.ctx.push a) r) :
    castTerm h (.app cur (.lam (Pattern.compileWith D
      (fun y => Indreln.Binders.rename (Directives.Inline.shift l.ctx a) y) (.var 0) z cs).value)) =
    .app (castTerm h cur) (.lam (Pattern.compileWith D
      (fun y => Indreln.Binders.rename (Directives.Inline.shift t.2 a) (castTerm h y)) (.var 0)
      (castTerm (congrArg (Telescope.push · a) h) z) cs).value) := by
  cases h; rfl

private theorem function_safe {node arity} (h : Pattern.Linker.Parameters node arity rows)
    {f : Linked F n ls.length} {t : Linked F n (ls.length+1)}
    (safe : Safe rs ns ls C node (.app f (.lam a t))) :
    Safe rs ns ("" :: ls) (C.push a) (parameters rows) t := by
  obtain ⟨xs, sites, ok⟩ := safe
  cases h <;> cases sites <;> exact ⟨xs, by assumption, ok⟩

theorem parameter_rows (s : SameScope l ls C) {node arity b}
    (h : Pattern.Linker.Parameters node arity rows)
    (cur : Term F l.ctx (.arr (.arr a r) b)) (z : Term F (l.ctx.push a) r)
    (names : List.Forall₂ (fun row c => rowNames ns ("" :: ls) row.1 = (c.pat.scope []).map Prod.fst) rows cs)
    (safe : Safe rs ns ls C node (s.outward (.app cur (.lam (Pattern.compileWith D
      (fun y => Indreln.Binders.rename (Directives.Inline.shift l.ctx a) y) (.var 0) z cs).value))).erase) :
    ∀ c ∈ cs, ∀ x ∈ c.pat.scope [], Allowed rs x.2 x.1 := by
  have eq := cast_matrix D (cs := cs) s.types cur z
  unfold SameScope.outward at safe
  unfold castTerm at eq
  rw [eq] at safe
  have arms := function_safe h safe
  apply lifted_rows (ls := "" :: ls) _ D _ _ _ _ names arms
  intro _ t
  exact (leading_rename _ _).trans (leading_cast s.types t)

end Silmaril.Logic.Lem.NameRestriction.Proofs
