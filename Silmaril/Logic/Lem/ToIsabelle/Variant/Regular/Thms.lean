module

public import Silmaril.Logic.Lem.ToIsabelle.Variant.Regular.Defs
import Silmaril.Proofs.Logic.Lem.ToIsabelle.Variant.Regular.Transport

/-! # Constructor and case equations on all values of a regular group -/

public section
namespace Silmaril.Logic.Lem.ToIsabelle.Variant.Regular

open Datatype Core
universe u
variable {H : Header} {G : Group H} {V : H.Atom → Type} {Y : Type u}
  {D : TypeModel} (h : G.Realizes D) {ν : Sizes H.lengths} {δ : TyEnv H.params}
  (e : ∀ a, H.values D ν δ a ≃ V a) (i : H.Index) (c : G.Tag i)

@[simp] theorem out_ctor (ys : Args G V i c) :
    out G V i (ctor G V i c ys) = ⟨c, ys⟩ :=
  (out G V i).apply_symm_apply _

@[simp] theorem cases_ctor (b : ∀ c, Args G V i c → Y) (ys : Args G V i c) :
    cases G V i b (ctor G V i c ys) = b c ys := by
  unfold cases; rw [out_ctor]

private theorem curry_uncurry {n k : Nat} (θ : TyEnv n) (a : Fin k → Ty n) (r : Ty n)
    (f : @Val _ D θ (Ty.arrows a r)) : Curried.curry θ a r (Curried.uncurry θ a r f) = f :=
  Proofs.curry_uncurry θ a r f

/-- View the complete curried function in native field coordinates.
At arity zero there is a unique empty field vector. -/
def callable {r : Ty H.params} (y : Val δ r ≃ Y) :
    Val δ (Ty.arrows (G.args ν i c) r) ≃ (Args G V i c → Y) :=
  let fields := G.args ν i c
  let unc : Val δ (Ty.arrows fields r) ≃ (Curried.Args δ fields → Val δ r) :=
    ⟨Curried.uncurry δ fields r, Curried.curry δ fields r, curry_uncurry δ fields r,
      fun f => funext (Curried.uncurry_curry δ fields r f)⟩
  unc.trans ((args h e i c).arrowCongr y)

theorem callable_apply {r : Ty H.params} (y : Val δ r ≃ Y) (f : Val δ (Ty.arrows (G.args ν i c) r))
    (xs : Curried.Args δ (G.args ν i c)) :
    callable h e i c y f (args h e i c xs) = y (Curried.uncurry δ _ r f xs) :=
  congrArg (fun zs => y (Curried.uncurry δ _ r f zs)) ((args h e i c).symm_apply_apply xs)

theorem make (xs : Curried.Args δ (G.args ν i c)) :
    coordinates h e (.member i) (h.make ν δ i c xs) = ctor G V i c (args h e i c xs) :=
  Proofs.make h e i c xs

/-- Exact decomposition, including the field vector at the recovered tag. -/
theorem split (x : Val δ (H.self ν i)) :
    out G V i (coordinates h e (.member i) x) =
      (Equiv.sigmaCongrRight (args h e i)) (h.out ν δ i x) := by
  obtain ⟨⟨t, xs⟩, rfl⟩ := (h.out ν δ i).symm.surjective x
  change out G V i (coordinates h e (.member i) (h.make ν δ i t xs)) = _
  rw [make, out_ctor, Equiv.apply_symm_apply]; rfl

/-- Only the selected branch is used, even for empty or higher-order payloads. -/
theorem match_eq (b : ∀ c, Args G V i c → Y) (x : Val δ (H.self ν i)) :
    cases G V i b (coordinates h e (.member i) x) =
      let p := h.out ν δ i x
      b p.1 (args h e i p.1 p.2) := by
  unfold cases; rw [split]; rfl

/-- The pattern compiler's successful tag test licenses exactly this
selection. Values of selectors on every other tag are irrelevant. -/
theorem cases_hit (b : ∀ t, Args G V i t → Y) (x : Val δ (H.self ν i))
    (hit : h.test ν δ i c x = true) :
    cases G V i b (coordinates h e (.member i) x) =
      b c (args h e i c (h.select ν δ i c x)) := by
  conv_lhs => rw [← h.make_select ν δ i c x hit, make, cases_ctor]

/-- Apply the curried functions in constructor order. A product field
is passed intact, and a nullary branch is already a result. -/
theorem cases_curried {r : Ty H.params} (y : Val δ r ≃ Y)
    (b : ∀ t : G.Tag i, Val δ (Ty.arrows (G.args ν i t) r)) (x : Val δ (H.self ν i)) :
    cases G V i (fun t => callable h e i t y (b t)) (coordinates h e (.member i) x) =
      let p := h.out ν δ i x
      y (Curried.uncurry δ _ r (b p.1) p.2) := by
  rw [match_eq]; exact callable_apply h e i _ y _ _

theorem elim_iff {X : Type} (r : X ≃ Y) (f : Val δ (H.self ν i) → X)
    (b : ∀ c, Args G V i c → Y) :
    (coordinates h e (.member i)).arrowCongr r f = cases G V i b ↔
      ∀ t xs, r (f (h.make ν δ i t xs)) = b t (args h e i t xs) := by
  erw [funext_iff, ← (coordinates h e (.member i)).forall_congr_right, ← (h.out ν δ i).symm.forall_congr_right, Sigma.forall]
  refine forall_congr' fun t => forall_congr' fun xs => ?_
  erw [Equiv.arrowCongr_apply, Function.comp_apply, Function.comp_apply, Equiv.symm_apply_apply, make, cases_ctor]; rfl

/-- A simultaneous fold visits every recursive position in nested fields.
The induced source algebra sends external values through their leaf maps. -/
theorem fold {R : H.Index → Type} (b : G.Algebra V R) (x : Val δ (H.self ν i)) :
    Group.Tree.fold b (coordinates h e (.member i) x) = h.fold ν δ (branches e b) i x :=
  Proofs.fold_map e b ((h.fieldEquiv ν δ (.member i)).symm x)

end Silmaril.Logic.Lem.ToIsabelle.Variant.Regular
