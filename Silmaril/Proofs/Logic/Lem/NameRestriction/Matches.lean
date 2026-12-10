module

public import Silmaril.Logic.Lem.NameRestriction.Binders
public import Silmaril.Logic.Lem.Pattern.Thms
public import Silmaril.Logic.Lem.Pattern.Linker.Scope.Defs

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

private theorem scope_eq (p : Pat M a) (l : Locals n) : p.scope l = p.scope [] ++ l := by
  induction p generalizing l with
  | wild | bind _ => rfl
  | via _ _ ih => exact ih l
  | both p q ih ik => simp only [Pat.scope]; rw [ik, ih, ik (p.scope []), List.append_assoc]

theorem strip_feed (p : Pat M a) (u : Term F Γ a) (f : Term F Γ (p.arrows r)) :
    stripArgs (p.scope []).length (p.feed u f).erase = some f.erase := by
  induction p generalizing r with
  | wild | bind _ => rfl
  | via z _ ih => exact ih (z.select u) f
  | both p q ih ik =>
    simp only [Pat.feed, Pat.scope]
    rw [scope_eq q, List.length_append, Nat.add_comm, strip_add, ik, Option.bind_some]
    exact ih u f

theorem row_iff {ls : List String} {C : Ctx n ls.length} {src rhs : Surface.Expr} {p rows}
    {f : Ref F n} {test hit rest : Linked F n ls.length} :
    Safe rs ns ls C (.cases (some src) ((p, rhs) :: rows)) (.app (.app (.app (.global f) test) hit) rest) ↔
      (∃ u, stripArgs (rowParams ns p).length hit = some u ∧ Safe rs ns ls C (curry (rowParams ns p) rhs).val u) ∧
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
    (counts : List.Forall₂ (fun row c => (rowParams ns row.1).length = (c.pat.scope []).length) rows cs) :
    Safe rs ns ls C (.cases (some src) rows) (Pattern.compileWith D lift u fallback cs).value.erase ↔
      (∃ xs, scrutinee? ls C src = some xs ∧ ∀ i ∈ xs, Allowed rs i.type i.name.val) ∧
      List.Forall₂ (fun row c => Safe rs ns ls C (curry (rowParams ns row.1) row.2).val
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
    rw [ih (l := l) (q.close (p.scope l) b), ik (l := p.scope l) b, scope_eq q (p.scope []), List.reverse_append, List.map_append, List.append_assoc]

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

theorem closed_binders (p : Pat M a) (b : Term F (p.scope l).ctx r) {pat : Surface.Pattern} {rhs : Surface.Expr}
    {z : Linked F n ls.length} (eq : ls.length = l.length)
    (code : HEq z (p.close l b).erase)
    (names : Pattern.Linker.names ns pat = (p.scope []).map Prod.fst)
    (safe : Safe rs ns ls C (curry (rowParams ns pat) rhs).val z) :
    ∀ x ∈ p.scope [], Allowed rs x.2 x.1 := by
  have same {m k} {x : Linked F n m} {y : Linked F n k} (h : m = k) (e : HEq x y) :
      leading x = leading y := by cases h; cases e; rfl
  have shape := (same eq code).trans (domains p b)
  rw [rowParams, names, ← List.map_reverse, List.map_map] at safe
  have ok := accepts_binders safe shape
  simpa only [List.mem_reverse] using ok

open Pattern.Linker (Telescope SameScope)

private def castTerm {s t : Telescope n} (h : s = t) (x : Term F s.2 a) : Term F t.2 a :=
  cast (congrArg (fun ts : Telescope n => Term F ts.2 a) h) x

private theorem cast_compile {t : Telescope n} (h : (⟨_, l.ctx⟩ : Telescope n) = t)
    (x : Term F l.ctx a) (z : Term F l.ctx r) :
    castTerm h (Pattern.compile D x z cs).value =
      (Pattern.compileWith D (fun y => castTerm h y) (castTerm h x) (castTerm h z) cs).value := by
  cases h; rfl

private theorem cast_erase {s t : Telescope n} (h : s = t) (x : Term F s.2 a) :
    HEq (castTerm h x).erase x.erase := by cases h; rfl

theorem all_rows (s : SameScope l ls C) (x : Term F l.ctx a) (covers : Covers cs)
    (names : List.Forall₂ (fun row c => Pattern.Linker.names ns row.1 = (c.pat.scope []).map Prod.fst) rows cs)
    (safe : Safe rs ns ls C (.cases (some src) rows) (s.outward (compileTotal D x cs covers)).erase) :
    ∀ c ∈ cs, ∀ b ∈ c.pat.scope [], Allowed rs b.2 b.1 := by
  have sizes : List.Forall₂ (fun row c => (rowParams ns row.1).length = (c.pat.scope []).length) rows cs := by
    clear safe covers
    induction names with
    | nil => exact .nil
    | cons eq _ ih => exact .cons (by simp [rowParams, eq]) ih
  let c := cs.head covers.ne_nil
  let z := c.pat.feed x (c.pat.close l c.body)
  have eq := cast_compile D (cs := cs) s.types x z
  change s.outward (compileTotal D x cs covers) =
    (Pattern.compileWith D s.outward (s.outward x) (s.outward z) cs).value at eq
  rw [eq] at safe
  have arms := ((compiled_iff src D s.outward (s.outward x) (s.outward z) sizes).mp safe).2
  have depth : ls.length = l.length := (congrArg Sigma.fst s.types).symm
  clear safe eq z c covers sizes
  induction names with
  | nil => simp
  | cons name _ ih =>
    cases arms with
    | cons h tl =>
      rw [List.forall_mem_cons]
      exact ⟨closed_binders _ _ depth (cast_erase s.types _) name h, ih tl⟩

end Silmaril.Logic.Lem.NameRestriction.Proofs
