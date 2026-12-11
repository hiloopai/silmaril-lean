module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Renaming

public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression.Proofs
open Core Elaboration Indreln.Binders
variable {N : Nat} {ls : List String} {Γ : Ctx N ls.length} {S : String → Prop}

theorem keeps_push (r : Move ls Γ) (k : r.Keeps S) (x : String) (a : Ty N) :
    (r.push x a).Keeps (fun y => y = x ∨ S y) := by
  intro y hy
  unfold Move.keepsName
  simp only [Move.push, List.finIdxOf?_cons]
  by_cases eq : x = y
  · subst y
    simp [Ren.push]
  · have old := k y (hy.resolve_left (Ne.symm eq))
    rw [show r.locals.finIdxOf? y = _ from old]
    simp only [beq_iff_eq, eq, ↓reduceIte]
    cases ls.finIdxOf? y <;> rfl

theorem keeps_insert (x : String) (b : Ty N) :
    (Move.insert ls Γ x b).Keeps (· ≠ x) := by
  intro y ne
  simp [Move.keepsName, Move.insert, List.finIdxOf?_cons, Ne.symm ne]

theorem insert_capture (x : String) (b : Ty N) :
    ¬ (Move.insert ls Γ x b).keepsName x := by
  intro eq
  simp only [Move.keepsName, Move.insert, List.finIdxOf?_cons, beq_self_eq_true, ↓reduceIte] at eq
  cases h : ls.finIdxOf? x with
  | none => simp [h] at eq
  | some i =>
    rw [h, Option.map_some] at eq
    exact Nat.noConfusion (congrArg Fin.val (Option.some.inj eq))

variable {ps : List String} {Γ : Ctx ps.length ls.length}
    {w : World} {ns : Namespace} {X : Forms ps} {e : Surface.ExprNode} {a : Ty ps.length}
    {code : Handler X (Site.Code w.frag)} {ok : Condition X w.frag}

theorem compatible (t : Tree w.lookup ns ps X ls Γ e a) (h : t.UsesOnly S)
    (r : Move ls Γ) (p : t.Plan r) : t.Compatible code ok r p := by
  induction t generalizing S with
  | form => exact h.elim
  | bool | var | global | nil => trivial
  | paren _ i | block _ i | typed _ _ i | binop _ i | cons _ i | lam _ _ _ i => exact i h _ p
  | app _ _ i j | pair _ _ i j | tuple _ _ i j | list _ _ i j | letIn _ _ _ i j =>
    exact ⟨i h.1 _ p.1, j h.2 _ p.2⟩
  | ite _ _ _ i j k => exact ⟨i h.1 _ p.1, j h.2.1 _ p.2.1, k h.2.2 _ p.2.2⟩

private theorem moveVar {path : Surface.Path} {i} (localName : path.rest = [])
    (found : ls.finIdxOf? path.root.val = some i) (eq : Γ i = a) :
    let v : Tree w.lookup ns ps X ls Γ (.ident path) a := eq ▸ Tree.var localName found
    v.Meets code ok ∧ v.emit code = (eq ▸ Term.var i) := by
  cases eq
  exact ⟨trivial, rfl⟩

theorem moved (t : Tree w.lookup ns ps X ls Γ e a) (r : Move ls Γ) (p : t.Plan r)
    (h : t.Compatible code ok r p) :
    (t.move r p).Meets code ok ∧ (t.move r p).emit code = rename r.ren (t.emit code) := by
  induction t with
  | form op ts ih =>
    have parts i := ih i (p.1.children i) (p.2 i) (h.2 i)
    have all := funext fun i => (parts i).2
    exact ⟨⟨(congrArg (ok p.1.tag) all).mpr h.1.1, fun i => (parts i).1⟩,
      (congrArg (code p.1.tag) all).trans h.1.2⟩
  | @var ls Γ path i a b => exact moveVar a _ (r.ren i).2
  | bool | global | nil => exact ⟨trivial, rfl⟩
  | paren _ i | block _ i | typed _ _ i | binop _ i | cons _ i => exact i r p h
  | lam _ _ _ i =>
    have b := i _ p h
    exact ⟨b.1, congrArg Term.lam b.2⟩
  | letIn _ _ _ i j =>
    have x := i _ p.1 h.1
    have y := j _ p.2 h.2
    exact ⟨⟨x.1, y.1⟩, congrArg₂ Term.letIn x.2 y.2⟩
  | app _ _ i j | pair _ _ i j | tuple _ _ i j | list _ _ i j =>
    have x := i _ p.1 h.1
    have y := j _ p.2 h.2
    refine ⟨⟨x.1, y.1⟩, ?_⟩
    simp only [Tree.move, Tree.emit, x.2, y.2]
    rfl
  | ite _ _ _ i j k =>
    have c := i _ p.1 h.1
    have x := j _ p.2.1 h.2.1
    have y := k _ p.2.2 h.2.2
    refine ⟨⟨c.1, x.1, y.1⟩, ?_⟩
    simp only [Tree.move, Tree.emit, c.2, x.2, y.2]
    rfl

end Silmaril.Logic.Lem.Reconstruction.Expression.Proofs
