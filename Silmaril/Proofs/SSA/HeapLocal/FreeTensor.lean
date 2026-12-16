module

public import Silmaril.SSA.HeapLocal.Generating.Thms

public section

namespace Silmaril.SSA.HeapLocal.Algebra.Proofs

open _root_.SSA HeapSlice CategoryTheory
variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H] {b : Bool}
  {X Y Z W : Alg A H b} {U V : Family A H}

variable {D : Family A H}

/-- Effectful substitution into the argument of a linear section. -/
theorem linear_subst {k : Hom (tensor U Y.A) Z.A} (h : LinearRight U Y Z k)
    (v : Arr b D V) (l : Hom V Y.A) :
    pull Z (ctx U v) ((tensorMap (Hom.id U) l).comp k) =
      (tensorMap (Hom.id U) (pull Y v l)).comp k := by
  rw [← pull_ret Z, ← ctx_ret, ← pull_comp, ← ctx_kc]
  exact congrArg (tensorMap (Hom.id U) (kc v (ret b l))).comp h.symm

theorem free_right (k : Hom (tensor U V) Z.A) :
    LinearRight U (Free b V) Z (pull Z (ctx U (Hom.id (T b V))) k) := by
  change (tensorMap (Hom.id U) (extend (Hom.id (T b V)))).comp _ =
    pull Z (ctx U (Hom.id (T b (T b V)))) (pull Z (ctx U (Hom.id (T b V))) k)
  rw [← pull_comp, ← ctx_kc]
  rfl

theorem free_unit_right (k : Hom (tensor U V) Z.A) :
    (tensorMap (Hom.id U) (seeds b V)).comp (pull Z (ctx U (Hom.id (T b V))) k) = k := by
  change pull Z (ctx U (HeapLocal.unit b V)) k = k
  rw [ctx_unit]
  exact pull_ret Z (Hom.id _) k

theorem free_right_unique {k : Hom (tensor U (Free b V).A) Z.A}
    (h : LinearRight U (Free b V) Z k) :
    pull Z (ctx U (Hom.id (T b V))) ((tensorMap (Hom.id U) (seeds b V)).comp k) = k := by
  rw [linear_subst h]
  have e : pull (Free b V) (Hom.id (T b V)) (seeds b V) = Hom.id (T b V) :=
    ((tripleOver A H b).monad_extend (HeapLocal.unit b V)).trans (extend_unit b V)
  rw [e]
  rfl

theorem box_seeds_generate {u : Chart U X} (h : Generates u) (V : Family A H) :
    Generates (box u (seeds b V)) := by
  intro Z f g e
  apply box_generates_left h (Free b V) Z
  rw [← free_right_unique (param_linear u f), ← free_right_unique (param_linear u g)]
  exact congrArg (pull Z (ctx U (Hom.id (T b V)))) e

end Silmaril.SSA.HeapLocal.Algebra.Proofs
