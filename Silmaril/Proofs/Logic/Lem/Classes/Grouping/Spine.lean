module

public import Silmaril.Logic.Lem.Classes.Grouping.Spine

public section
namespace Silmaril.Logic.Lem.Classes.Grouping.Proofs
open Core
open Elaboration (Namespace)
open Elaboration.Shape (Locals Fits)
open Reconstruction.Shape (Typed Call ordinary arrow Schemes)
open Adapter (Domains Spine)

variable {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length} {δ : Locals Γ}
    {known : Elaboration.Key → Core.Scheme → Prop} {keys : Schemes}
    {e : Surface.ExprNode} {p : Surface.Path} {xs : List Surface.Expr}
    {a b : Ty ps.length} {k : TupleShape.Key a}

private theorem zero {R : Elaboration.Shape.Judgment Γ} {ds} (h : Domains R δ b [] ds a) :
    ds = [] ∧ a = b := by
  cases h; exact ⟨rfl, rfl⟩

private theorem append {R : Elaboration.Shape.Judgment Γ} {ds c} {x : Surface.Expr}
    (s : Domains R δ b xs ds (.arr a c)) (h : R δ x.val k) :
    Domains R δ b (xs ++ [x]) (ds ++ [k.val]) c := by
  generalize eq : Ty.arr a c = d at s
  induction s with
  | nil => cases eq; exact .cons k h (.nil c)
  | cons t r _ ih => exact .cons t r (ih eq)

private theorem splitLast {R : Elaboration.Shape.Judgment Γ} {ds} {x : Surface.Expr}
    (s : Domains R δ b (xs ++ [x]) ds a) :
    ∃ us d, ∃ j : TupleShape.Key d, ds = us ++ [j.val] ∧ Domains R δ b xs us (.arr d a) ∧ R δ x.val j := by
  induction xs generalizing b ds with
  | nil =>
    cases s with
    | cons t h tl =>
      cases tl
      exact ⟨[], _, t, rfl, .nil _, h⟩
  | cons y ys ih =>
    cases s with
    | cons t h tl =>
      obtain ⟨us, _, j, rfl, pre, last⟩ := ih tl
      exact ⟨t.val :: us, _, j, rfl, .cons t h pre, last⟩

theorem call (shape : Spine e p xs) (free : ls.finIdxOf? p.root.val = none) :
    Typed known keys ns ps ordinary ls Γ δ e k ↔ Call known keys ns ps ls Γ δ p xs k := by
  induction shape generalizing a with
  | name p =>
    constructor
    · intro t
      cases t with
      | form op => exact nomatch op
      | var _ found _ => rw [free] at found; cases found
      | global σ _ res has inst =>
        obtain ⟨f, hf, args, rfl⟩ := inst
        exact ⟨_, _, f, σ, args, [], res, has, hf, .nil _, rfl, by simp⟩
    · rintro ⟨name, s, f, σ, args, ds, res, has, hf, scopes, fit⟩
      obtain ⟨rfl, rfl⟩ := zero scopes
      exact .global σ free res has ⟨f, hf, args, Subtype.ext fit.1.symm⟩
  | paren _ ih =>
    constructor
    · intro t
      cases t with
      | form op => exact nomatch op
      | paren u => exact (ih free).mp u
    · exact fun h => .paren ((ih free).mpr h)
  | block _ ih =>
    constructor
    · intro t
      cases t with
      | form op => exact nomatch op
      | block u => exact (ih free).mp u
    · exact fun h => .block ((ih free).mpr h)
  | app _ ih =>
    constructor
    · intro t
      cases t with
      | form op => exact nomatch op
      | app fn arg =>
        obtain ⟨name, s, f, σ, args, ds, res, has, hf, scopes, fit⟩ := (ih free).mp fn
        refine ⟨name, s, f, σ, args, _, res, has, hf, append scopes arg, ?_, by simp⟩
        rw [List.foldr_append]
        exact fit.1
    · rintro ⟨name, s, f, σ, args, ds, res, has, hf, scopes, fit⟩
      obtain ⟨us, _, j, rfl, pre, last⟩ := splitLast scopes
      refine .app ((ih (k := arrow j k) free).mpr ⟨name, s, f, σ, args, us, res, has, hf, pre, ?_, by simp⟩) last
      simpa only [List.foldr_append, List.foldr_cons, List.foldr_nil, arrow] using fit.1

private theorem residual {n} (ds : List (Ty n)) {a b : Ty n}
    (eq : ds.foldr Ty.arr a = ds.foldr Ty.arr b) : a = b := by
  induction ds with
  | nil => exact eq
  | cons _ _ ih => exact ih (Ty.arr.inj eq).2

theorem agreed {n} {s : Core.Scheme} {f : Elaboration.Shape.Scheme s} {σ : Fin s.arity → Ty n}
    {ds b expected τ t} (inst : Elaboration.Shape.Specialization f σ ds b expected)
    (fit : Fits f.val ds (expected.map Subtype.val) τ t) :
    τ = (fun i => (inst.args i).val) ∧ t = inst.result.val := by
  have eq := inst.determined _ _ fit
  subst τ
  exact ⟨rfl, residual ds (fit.1.symm.trans inst.fits.1)⟩

end Silmaril.Logic.Lem.Classes.Grouping.Proofs
