module

public import Silmaril.SSA.Krishnaswami.Seg.Dinat.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/Fix.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The fixed points of an idempotent in a complete Elgot monad (model 5.8; theorems (G1), (G2))

Let `w` be a computation of a monad `M` with `w ; w = w`.  A computation `m` is *fixed* by `w` if
`w ; m = m` and `m ; w = m`, where `m ; w` is `m` and then `w` with the result of `m`.

* `ElgotMonad.Fixed`: fixed by `w`.  `fixed_bind`, `fixed_dagger`: closed under sequencing and
  iteration.  For the iteration this is dinaturality (`SSA/Seg/Dinat.lean`): a `w` before each
  round of a loop of fixed bodies changes nothing.
* `ElgotMonad.fix M w hw`: the fixed computations are a complete Elgot monad, with the unit
  `w ; ret x`, and the sequencing and iteration of `M`.
* `ElgotMonad.f_bind_mono`, `ElgotMonad.f_dagger_mono`: sequencing and iteration of the fixed
  computations are monotone for the order inherited from `M`, if those of `M` are.
* `ElgotMonad.Hom.toFix`: a family of maps from a monad `K` that keeps sequencing and iteration,
  and takes the unit to `w ; ret x`, is a morphism from `K` to `fix M w hw`.

For the segments `w` is the waiting element: the environment moves while its frames fit the part.
"`ret x` is the unit" is the two conditions (start) and (end) of model 5.8.
-/

@[expose] public section

universe a u v v'

namespace SSA

open Nom

namespace ElgotMonad

variable {𝔸 : Type a} [DecidableEq 𝔸] (M : ElgotMonad.{a, u, v} 𝔸) {U : Type u} [Nominal 𝔸 U]
  (w : M.T U) {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

/-- `w ; ret x`: the unit of the fixed computations. -/
def waitRet (x : X) : M.T X := M.bind w fun _ => M.ret x

/-- `m` is fixed by `w`: `w ; m = m` and `m ; w = m`. -/
def Fixed (m : M.T X) : Prop :=
  M.bind w (fun _ => m) = m ∧ M.bind m (M.waitRet w) = m

theorem adm_waitRet : M.Adm (M.waitRet w : X → M.T X) :=
  M.adm_bind (f := fun _ => w) (g := fun x _ => M.ret x) (M.adm_const w) (M.adm_pure FsFun.fst)

theorem wait_bind (m : M.T X) {f : X → M.T Y} (hf : M.Adm f) :
    M.bind (M.bind w fun _ => m) f = M.bind w fun _ => M.bind m f :=
  M.bind_assoc w (M.adm_const m) hf

theorem wait_wait (hw : M.bind w (fun _ => w) = w) (m : M.T X) :
    M.bind w (fun _ => M.bind w fun _ => m) = M.bind w fun _ => m :=
  (M.wait_bind w w (M.adm_const m)).symm.trans (congrArg (fun t => M.bind t fun _ => m) hw)

theorem waitRet_bind (x : X) {f : X → M.T Y} (hf : M.Adm f) :
    M.bind (M.waitRet w x) f = M.bind w fun _ => f x :=
  (M.wait_bind w (M.ret x) hf).trans (congrArg (fun t => M.bind w fun _ => t) (M.ret_bind x hf))

theorem fixed_waitRet (hw : M.bind w (fun _ => w) = w) (x : X) : M.Fixed w (M.waitRet w x) :=
  ⟨M.wait_wait w hw _, (M.waitRet_bind w x (M.adm_waitRet w)).trans (M.wait_wait w hw _)⟩

/-- `w ; z ; w`. -/
def wrap (z : M.T X) : M.T X := M.bind (M.bind w fun _ => z) (M.waitRet w)

/-- The body of a loop, with a `w` after each end: the body on the right of naturality for
`waitRet`. -/
def waitBody (f : X → M.T (Y ⊕ X)) (x : X) : M.T (Y ⊕ X) :=
  M.bind (f x) (Sum.elim (fun y => M.bind (M.waitRet w y) fun y' => M.ret (Sum.inl y'))
    fun x' => M.ret (Sum.inr x'))

/-- A `w`, and then the next round. -/
def waitInr (x' : X) : M.T (Y ⊕ X) := M.waitRet w (Sum.inr x')

/-! ## The monad of the fixed computations -/

section Monad

variable (hw : M.bind w (fun _ => w) = w)

/-- The unit. -/
def fret (x : X) : {m : M.T X // M.Fixed w m} := ⟨M.waitRet w x, M.fixed_waitRet w hw x⟩

end Monad

end ElgotMonad

end SSA
