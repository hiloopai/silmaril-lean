module

public import Silmaril.SSA.Krishnaswami.Seg.Elgot.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/Dinat.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Dinaturality in a complete Elgot monad

`ElgotMonad.dagger_dinat`: `(g ; [inl, h])† = g ; [ret, (h ; [inl, g])†]`, for `g : X → T (Y + Z)`
and `h : Z → T (Y + X)`.  It follows from fixpoint, codiagonal and uniformity: the loop on
`X + Z` that runs `g` and `h` in turn (`dinK`) is, from `X`, the loop of `g ; [inl, h]`
(`dagger_dinK_inl`), and from `Z` the loop of `h ; [inl, g]` (`dagger_dinK_inr`).

It is what makes the fixed points of an idempotent closed under iteration (`SSA/Seg/Fix.lean`).
-/

@[expose] public section

universe a u v

namespace SSA

open Nom

namespace ElgotMonad

variable {𝔸 : Type a} [DecidableEq 𝔸] (M : ElgotMonad.{a, u, v} 𝔸)
  {X Y Z W : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 W]

theorem elim_congr {A B C : Type*} {a a' : A → C} {b b' : B → C} (ha : ∀ x, a x = a' x)
    (hb : ∀ y, b y = b' y) : Sum.elim a b = Sum.elim a' b' := by
  rw [funext ha, funext hb]

/-- `g ; [inl, h]`. -/
def dinBody (g : X → M.T (Y ⊕ Z)) (h : Z → M.T (Y ⊕ X)) (x : X) : M.T (Y ⊕ X) :=
  M.bind (g x) (Sum.elim (fun y => M.ret (Sum.inl y)) h)

/-- The loop on `X + Z` that runs `g` and `h` in turn. -/
def dinK (g : X → M.T (Y ⊕ Z)) (h : Z → M.T (Y ⊕ X)) : X ⊕ Z → M.T (Y ⊕ (X ⊕ Z)) :=
  Sum.elim
    (fun x => M.bind (g x)
      (Sum.elim (fun y => M.ret (Sum.inl y)) fun z => M.ret (Sum.inr (Sum.inr z))))
    (fun z => M.bind (h z)
      (Sum.elim (fun y => M.ret (Sum.inl y)) fun x => M.ret (Sum.inr (Sum.inl x))))

/-- The loop of loops whose merged loop is `dinK`: `g` goes on in the inner loop, `h` goes out to
the outer one. -/
def dinF (g : X → M.T (Y ⊕ Z)) (h : Z → M.T (Y ⊕ X)) :
    X ⊕ Z → M.T ((Y ⊕ (X ⊕ Z)) ⊕ (X ⊕ Z)) :=
  Sum.elim
    (fun x => M.bind (g x)
      (Sum.elim (fun y => M.ret (Sum.inl (Sum.inl y))) fun z => M.ret (Sum.inr (Sum.inr z))))
    (fun z => M.bind (h z)
      (Sum.elim (fun y => M.ret (Sum.inl (Sum.inl y)))
        fun x => M.ret (Sum.inl (Sum.inr (Sum.inl x)))))

end ElgotMonad

end SSA
