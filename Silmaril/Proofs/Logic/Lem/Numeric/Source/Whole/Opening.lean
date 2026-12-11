module

public import Silmaril.Logic.Lem.Numeric.Source.Pattern.Thms
public import Silmaril.Logic.Lem.Numeric.Source.Whole.Wrapping
public import Silmaril.Logic.Lem.Numeric.Source.Whole.Forward

public section
namespace Silmaril.Logic.Lem.Numeric.Source.Whole.Proofs
open Elaboration (Namespace Frame annotate curry bindingRhs)
open Surface (ExprNode)
variable {F : Core.Fragment} {s : Signature} {ls : Locals s} {a k : s.params.Ty}
  {ns : Namespace} {raw e : ExprNode}

theorem outer {b name rhs} (h : bindingRhs b = some (name, rhs)) : Outer b.body.val rhs.val := by
  have tail := (Outer.raw (raw := b.body.val)).annotated (x := b.body) b.annotation
  cases head : b.head with
  | function f ps =>
    simp [bindingRhs, head] at h
    rw [← h.2]; exact tail.curried ps
  | value p =>
    cases name' : Elaboration.simple p with
    | none => simp [bindingRhs, head, name'] at h
    | some pair =>
      cases pair with
      | mk x t =>
        simp [bindingRhs, head, name'] at h
        rw [← h.2]; exact tail.annotated t

variable {gs : Resolution F s} {t : Expr F s.scheme.ranges (ctx ls) a}

theorem open_body_eq (h : LowersIn gs ls e t k) (outer : Outer raw e) :
    ∃ (u : OpenTerm F s) (j : s.params.Ty) (hdr : Header gs.ns raw u.locals u.type ls e a),
      LowersIn gs u.locals raw u.term j ∧ hdr.wrap u.term = t ∧ hdr.Agrees (u := u) t := by
  have self {l x b k} {v : Expr F s.scheme.ranges (ctx l) b}
      (seen : LowersIn gs l x v k) :
      ∃ (u : OpenTerm F s) (j : s.params.Ty) (hdr : Header gs.ns x u.locals u.type l x b),
        LowersIn gs u.locals x u.term j ∧ hdr.wrap u.term = v ∧ hdr.Agrees (u := u) v :=
    ⟨⟨l, b, v⟩, k, .raw, seen, rfl, fun _ _ _ _ _ _ => rfl⟩
  have orig := h
  induction h with
  | convert _ ih | keyedConvert _ _ ih =>
    obtain ⟨u, j, closed, body, eq, law⟩ := ih outer (by assumption)
    refine ⟨u, j, .convert (by assumption) closed, body, by simp only [Header.wrap, eq], ?_⟩
    intro T M ν ok δ ρ
    simp only [Header.close, Expr.eval]
    rw [law T M ν ok δ ρ]
  | typed ty prev ih =>
    cases outer with
    | raw => exact self orig
    | ann opened =>
      obtain ⟨u, j, closed, body, eq, law⟩ := ih opened prev
      exact ⟨u, j, .typed ty closed, body, eq, law⟩
  | lam lin dom prev ih =>
    cases outer with
    | raw => exact self orig
    | param opened =>
      obtain ⟨u, j, closed, body, eq, law⟩ := ih opened prev
      refine ⟨u, j, .lam lin dom closed, body, by simp only [Header.wrap, eq], ?_⟩
      intro T M ν ok δ ρ
      exact funext fun _ => law T M ν ok δ _
  | patternLam lin dom prev ih =>
    cases outer with
    | raw => exact self orig
    | param opened =>
      obtain ⟨u, j, closed, body, eq, law⟩ := ih opened prev
      refine ⟨u, j, .capture _ lin dom closed, body, by simp only [Header.wrap, eq], ?_⟩
      intro T M ν ok δ ρ
      exact funext fun x => (law T M ν ok δ _).trans (Capture.lambda_eq ν ok δ _ _ ρ _ x).symm
  | _ => cases outer; exact self orig

theorem open_body (h : LowersIn gs ls e t k) (outer : Outer raw e) :
    ∃ (u : OpenTerm F s) (j : s.params.Ty) (hdr : Header gs.ns raw u.locals u.type ls e a),
      LowersIn gs u.locals raw u.term j ∧ hdr.Agrees (u := u) t := by
  obtain ⟨u, j, hdr, hu, _, val⟩ := open_body_eq h outer
  exact ⟨u, j, hdr, hu, val⟩

open Adapter (Forward ForwardForm ForwardArgs)
open Reconstruction.Expression
variable {w : Frame} {s : Signature} {ns : Namespace} {raw e : ExprNode}
  {qs : List Surface.Pattern} {p : Surface.Path} {bs : List String} {ty : Option Surface.Ty}

private theorem untyped {ann} {x : Surface.Expr} (h : ForwardForm ns qs (annotate ann x).val p bs ty) :
    ∃ t, ForwardForm ns qs x.val p bs t ∧ (t = none ∨ t = ty) := by
  cases ann with
  | none => exact ⟨_, h, .inr rfl⟩
  | some _ =>
    cases h with
    | body impossible _ => cases impossible
    | typed sp args => exact ⟨none, .body sp args, .inl rfl⟩

private theorem uncurried {x : Surface.Expr} (h : ForwardForm ns [] (curry qs x).val p bs ty) :
    ForwardForm ns qs x.val p bs ty := by
  cases qs with
  | nil => exact h
  | cons _ _ =>
    cases h with
    | body impossible _ => cases impossible
    | lam h => exact h

private theorem written {b name rhs} (eq : bindingRhs b = some (name, rhs))
    (h : ForwardForm ns [] rhs.val p bs ty) :
    ∃ t, ForwardForm ns (parameters b) b.body.val p bs t ∧ (t = none ∨ t = ty) := by
  cases head : b.head with
  | function f ps =>
    simp [bindingRhs, head] at eq
    rw [← eq.2] at h
    simpa [parameters, head] using untyped (uncurried h)
  | value pat =>
    cases hp : Elaboration.simple pat with
    | none => simp [bindingRhs, head, hp] at eq
    | some pair =>
      cases pair with
      | mk x t =>
        simp [bindingRhs, head, hp] at eq
        rw [← eq.2] at h
        obtain ⟨_, mid, ann⟩ := untyped h
        obtain ⟨_, src, kept⟩ := untyped mid
        simp only [parameters, head]
        exact ⟨_, src, kept.elim Or.inl (fun same => same.symm ▸ ann)⟩

private theorem length_args {xs x} (h : ForwardArgs ns x qs xs bs) : qs.length = bs.length := by
  induction h with | nil => rfl | cons _ _ _ _ _ _ _ _ ih => exact congrArg Nat.succ ih

private theorem length_form (h : ForwardForm ns qs e p bs ty) : qs.length ≤ bs.length := by
  induction h with
  | body _ args | typed _ args => exact (length_args args).le
  | lam _ ih => simp only [List.length_append] at ih; omega
  | block _ ih | paren _ ih => exact ih

theorem has_prefix {b name rhs} (eq : bindingRhs b = some (name, rhs)) (u : Forward w ns rhs.val s) :
    Nonempty (Prefix u (parameters b) b.body.val) := by
  obtain ⟨t,h,keep⟩ := written eq u.form
  obtain ⟨ds,a,len,arr,_⟩ := u.arrows
  let m := (parameters b).length
  have le : m ≤ u.binders.length := length_form h
  refine ⟨⟨t, h, keep, ds.take m, (ds.drop m).foldr Ty.arr a, ?_, le, ?_⟩⟩
  · simp only [List.length_take, len, min_eq_left le, m]
  · rw [← List.foldr_append, List.take_append_drop, arr]

end Silmaril.Logic.Lem.Numeric.Source.Whole.Proofs
