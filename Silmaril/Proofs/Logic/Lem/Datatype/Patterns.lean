module

public import Silmaril.Logic.Lem.Datatype.Operators.Thms
public import Silmaril.Logic.Lem.Pattern.Primitives.Thms

public section
namespace Silmaril.Logic.Lem.Datatype.Group.Proofs
open Core

private theorem transfer {A B C D : Type} (a : A = C) (b : B = D)
    {mk : B → A} {test : A → Bool} {get : A → B}
    {mk' : D → C} {test' : C → Bool} {get' : C → D}
    (m : HEq mk mk') (t : HEq test test') (g : HEq get get')
    (inv : ∀ x y, x = mk' y ↔ test' x = true ∧ get' x = y) :
    ∀ x y, x = mk y ↔ test x = true ∧ get x = y := by
  cases a; cases b; cases m; cases t; cases g
  exact inv

private theorem transferZero {A C : Type} (a : A = C)
    {mk : A} {test : A → Bool} {mk' : C} {test' : C → Bool}
    (m : HEq mk mk') (t : HEq test test') (inv : ∀ x, test' x = true ↔ x = mk') :
    ∀ x, test x = true ↔ x = mk := by
  cases a; cases m; cases t
  exact inv

variable {H : Header} {G : Group H} {I : TypeModel} {h : G.Realizes I}
  {F : Fragment} {M : Model F} (f : Pattern.Includes M h.model)
  {n : Nat} (ν : Sizes H.lengths) (i : H.Index) (c : G.Tag i)
  (σ : Fin H.params → Ty n) (δ : TyEnv n)

private theorem refEval {a : Ty H.params} (o : G.Op ν i c a) :
    HEq (((o.ref σ).map f.hom).eval M δ) (h.evalOp (fun j => (σ j).denote δ) o) := by
  change HEq ((o.ref σ).eval (M.reduct f.hom) δ) _
  rw [f.agrees]
  exact cast_heq _ _

theorem payload (hn : (G.layout i c).arity ≠ 0)
    (x : Val δ ((H.self ν i).subst σ)) (y : Val δ ((G.payload ν i c).subst σ)) :
    x = ((Op.ref (ν := ν) (i := i) (c := c) .make σ).map f.hom).eval M δ y ↔
      ((Op.ref (ν := ν) (i := i) (c := c) .test σ).map f.hom).eval M δ x = true ∧
      ((Op.ref (ν := ν) (i := i) (c := c) .select σ).map f.hom).eval M δ x = y := by
  exact transfer (congrArg HOL.Pointed.carrier ((H.self ν i).denote_subst σ δ))
    (congrArg HOL.Pointed.carrier ((G.payload ν i c).denote_subst σ δ))
    (refEval f ν i c σ δ .make) (refEval f ν i c σ δ .test) (refEval f ν i c σ δ .select)
    (fun u v => h.payload_iff ν i c _ u hn v) x y

theorem literal (hz : (G.layout i c).arity = 0) (x : Val δ ((H.self ν i).subst σ)) :
    ((Op.ref (ν := ν) (i := i) (c := c) .test σ).map f.hom).eval M δ x = true ↔
      x = ((Op.ref (ν := ν) (i := i) (c := c) (.literal hz) σ).map f.hom).eval M δ := by
  exact transferZero (congrArg HOL.Pointed.carrier ((H.self ν i).denote_subst σ δ))
    (refEval f ν i c σ δ (.literal hz)) (refEval f ν i c σ δ .test)
    (fun u => h.literal_iff ν i c _ u hz) x

private theorem transferField {A B C D : Type} (a : A = C) (b : B = D)
    {get : A → B} {put : A → B → A} {get' : C → D} {put' : C → D → C}
    (g : HEq get get') (s : HEq put put')
    (gs : ∀ x y, get' (put' x y) = y) (sg : ∀ x, put' x (get' x) = x) :
    (∀ x y, get (put x y) = y) ∧ (∀ x, put x (get x) = x) := by
  cases a; cases b; cases g; cases s
  exact ⟨gs, sg⟩

theorem field (single : ∀ d, d = c) (j : G.Slot i c) :
    let get := ((Op.ref (ν := ν) (i := i) (c := c) (.get j) σ).map f.hom).eval M δ
    let put := ((Op.ref (ν := ν) (i := i) (c := c) (.set j) σ).map f.hom).eval M δ
    (∀ x y, get (put x y) = y) ∧ (∀ x, put x (get x) = x) := by
  exact transferField (congrArg HOL.Pointed.carrier ((H.self ν i).denote_subst σ δ))
    (congrArg HOL.Pointed.carrier ((G.args ν i c j).denote_subst σ δ))
    (refEval f ν i c σ δ (.get j)) (refEval f ν i c σ δ (.set j))
    (fun x y => h.get_update ν _ i c x j y) (fun x => h.update_get ν _ i c x j single)

end Silmaril.Logic.Lem.Datatype.Group.Proofs
