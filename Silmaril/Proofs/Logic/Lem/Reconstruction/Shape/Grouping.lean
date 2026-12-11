module

public import Silmaril.Logic.Lem.Reconstruction.Shape.Grouping
import Silmaril.Logic.Lem.Elaboration.Shape.Thms
import Silmaril.Proofs.Logic.Lem.Reconstruction.Shape.Binders

public section
namespace Silmaril.Logic.Lem.Reconstruction.Shape.Proofs
open Core Elaboration
open Elaboration.Shape (Grouping Locals parts sourceScheme)
open Expression (Tree)
variable {w : World} {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length}
    {δ : Locals Γ} {e : Surface.ExprNode} {a : Ty ps.length} {k : TupleShape.Key a}

theorem parts_tuple {n} (ks : List (Ty n)) (wide : 2 ≤ ks.length) :
    parts (TupleShape.tuple ks) = some ks := by
  rcases ks with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;> try contradiction
  · rfl
  · have tag : TupleShape.tagged (TupleShape.tupleHead (x :: y :: z :: zs).length) := by
      simp [TupleShape.tagged, TupleShape.tupleHead]
    simp only [parts, TupleShape.tuple, tag, ↓reduceIte]
    exact congrArg some List.ofFn_getElem

private theorem tuple_groups {es : List Surface.Expr} {ks : List (Ty ps.length)}
    (groups : Grouping w ns ps ls Γ δ (.tuple es) a)
    (read : parts a = some ks) (width : es.length = ks.length) :
    ∀ i, Grouping w ns ps ls Γ δ (es.get i).val (ks.get (i.cast width)) := by
  cases groups with
  | tuple xs wide hs =>
    rw [parts_tuple _ (by simpa using wide)] at read
    cases Option.some.inj read
    intro i
    simpa using hs i
  | clear cl =>
    cases a <;> try contradiction
    case prod x y =>
      have both : TupleShape.clear x ∧ TupleShape.clear y := by
        cases y <;> simp_all [TupleShape.clear]
      cases Option.some.inj read
      intro i
      apply Grouping.clear
      have ok : ∀ z ∈ [x,y], TupleShape.clear z := by simpa using both
      exact ok _ (List.get_mem _ _)
    case named c v ts =>
      simp only [parts] at read
      split at read
      · next tag =>
        have bad := congrArg TypeCtor.name (of_decide_eq_true tag).1
        simp [TupleShape.clear, bad, TupleShape.tupleHead] at cl
      · contradiction

private theorem pair_group {l r : Surface.Expr} {x y : Ty ps.length}
    (hl : Grouping w ns ps ls Γ δ l.val x) (hr : Grouping w ns ps ls Γ δ r.val y) :
    Grouping w ns ps ls Γ δ (.tuple [l, r]) (.prod x y) := by
  let ks : Fin 2 → Ty ps.length := Fin.cases x (fun _ => y)
  have hs : ∀ i, Grouping w ns ps ls Γ δ ([l, r].get i).val (ks i) := by
    intro i
    exact Fin.cases hl (fun j => by have : j = 0 := Fin.fin_one_eq_zero j
                                    subst j; exact hr) i
  exact .tuple (ps := ps) (es := [l, r]) ks (by simp) hs

private theorem more_group {l m r : Surface.Expr} {es : List Surface.Expr} {b : Ty ps.length}
    {x : TupleShape.Key a} {y : TupleShape.Key b} {z : TupleShape.Key (.prod a b)}
    (more : More (es.length + 2) x y z)
    (hl : Grouping w ns ps ls Γ δ l.val x.val)
    (hr : Grouping w ns ps ls Γ δ (.tuple (m :: r :: es)) y.val) :
    Grouping w ns ps ls Γ δ (.tuple (l :: m :: r :: es)) z.val := by
  obtain ⟨rest, read, width, eq⟩ := more
  have len : (m :: r :: es).length = rest.length := width.symm
  let ks : Fin (m :: r :: es).length → Ty ps.length := fun i => rest.get (i.cast len)
  have tail : List.ofFn ks = rest := by
    apply List.ext_getElem
    · simpa using len
    · intro i h₁ h₂; rw [List.getElem_ofFn]; rfl
  let all : Fin (l :: m :: r :: es).length → Ty ps.length := Fin.cases x.val ks
  have head : List.ofFn all = x.val :: rest := by
    rw [List.ofFn_succ]; exact congrArg (List.cons x.val) tail
  rw [eq, ← head]
  exact .tuple all (by simp) (fun i => Fin.cases hl (tuple_groups hr read len) i)

private theorem list_groups {es : List Surface.Expr} {x : Ty ps.length}
    (h : Grouping w ns ps ls Γ δ (.list es) (.list x)) :
    ∀ i, Grouping w ns ps ls Γ δ (es.get i).val x := by
  cases h with
  | clear cl => exact fun _ => .clear cl
  | nil => exact fun i => i.elim0
  | list a b => exact fun i => Fin.cases a b i

private theorem var_group {p : Surface.Path} {i : Fin ls.length} {x : TupleShape.Key (Γ i)}
    (bare : p.rest = []) (name : ls.finIdxOf? p.root.val = some i) (h : δ.get i = some x) :
    Grouping w ns ps ls Γ δ (.ident p) x.val := by
  cases atKey : δ i with
  | some k =>
    have : k = x := by simpa [Locals.get, atKey] using h
    exact .localKey name bare (this ▸ atKey)
  | none =>
    have recov : Elaboration.Shape.recover (Γ i) = some x := by simpa [Locals.get, atKey] using h
    have cl := (Elaboration.Shape.recover_iff x).mp recov
    rw [x.eq_of_clear cl]
    exact .clear cl

theorem grouping (t : Tree w.lookup ns ps (Expression.ordinary ps) ls Γ e a)
    (v : VariableBinders t) (h : Tracks (sourceScheme w ns) ordinary t δ k) :
    Grouping w ns ps ls Γ δ e k.val := by
  induction t with
  | form op => exact nomatch op
  | var p i => exact var_group p i h
  | global r free res found =>
    obtain ⟨f, decl, args, rfl⟩ := h
    exact .globalKey (entry := ⟨r.scheme, r.sym⟩) (fun i => (args i).val) free res found decl
      (fun i => (args i).property.1)
  | bool => rw [show _ = boolean from h]; exact .clear rfl
  | paren _ ih => exact .paren (ih v h)
  | block _ ih => exact .block (ih v h)
  | typed _ _ ih =>
    rcases h.1 with full | inst
    · exact .typed full (ih v h.2)
    · rename_i k
      have cl := k.property.2 ▸ inst.1
      rw [k.eq_of_clear cl]
      exact .clear cl
  | binop _ ih => exact .binop (ih v h)
  | cons _ ih => exact .cons (ih v h)
  | app _ _ i j =>
    obtain ⟨_, fn, arg⟩ := h
    exact .app (i v.1 fn) (j v.2 arg)
  | lam _ dom _ ih =>
    obtain ⟨d, _, rfl, _, body⟩ := h
    exact lambda (d := d) dom v.1 (ih v.2 body)
  | letIn eq _ _ i j =>
    obtain ⟨d, x, body⟩ := h
    exact binding eq v.1 (i v.2.1 x) (j v.2.2 body)
  | ite _ _ _ _ i j => exact .ite (i v.2.1 h.2.1) (j v.2.2 h.2.2)
  | pair _ _ i j =>
    obtain ⟨_, _, rfl, x, y⟩ := h
    exact pair_group (i v.1 x) (j v.2 y)
  | tuple _ _ i j =>
    obtain ⟨_, _, more, x, y⟩ := h
    exact more_group more (i v.1 x) (j v.2 y)
  | nil => obtain ⟨x, rfl⟩ := h; exact .nil x.property.1
  | list _ _ i j =>
    obtain ⟨_, rfl, x, y⟩ := h
    exact .list (i v.1 x) (list_groups (j v.2 y))

theorem tuple_shape {known keys} {es : List Surface.Expr}
    (h : Typed known keys ns ps ordinary ls Γ δ (.tuple es) k) :
    ∃ xs, xs.length = es.length ∧ 2 ≤ xs.length ∧ k.val = TupleShape.tuple xs := by
  cases h with
  | form op => exact nomatch op
  | @pair _ _ _ _ _ _ _ x y => exact ⟨[x.val, y.val], rfl, Nat.le_refl _, rfl⟩
  | tuple more _ _ =>
    obtain ⟨xs, _, size, eq⟩ := more
    exact ⟨_, by simp [size], by simp [size], eq⟩

theorem ite_width {known keys c u v} {xs ys : List Surface.Expr}
    (h : Typed known keys ns ps ordinary ls Γ δ (.ite c ⟨u, .tuple xs⟩ ⟨v, .tuple ys⟩) k) :
    xs.length = ys.length := by
  cases h with
  | form op => exact nomatch op
  | ite _ x y =>
    obtain ⟨us, lu, hu, eu⟩ := tuple_shape x
    obtain ⟨vs, lv, hv, ev⟩ := tuple_shape y
    have eq := congrArg parts (eu.symm.trans ev)
    rw [parts_tuple us hu, parts_tuple vs hv] at eq
    exact lu.symm.trans ((congrArg List.length (Option.some.inj eq)).trans lv)

end Silmaril.Logic.Lem.Reconstruction.Shape.Proofs
