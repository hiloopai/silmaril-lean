module

public import Silmaril.SSA.Krishnaswami.Dom.ContMonad.Thms
public import Silmaril.SSA.KrishnaswamiCAS.Cat.Types.Thms
public import Silmaril.SSA.Krishnaswami.Cat.ElgotMonad.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Dom/ContStrong.lean
   Revision 1e57f9a6d08ccf249e943f48566cb0243248574f. See docs/ssa/ssa-v2/krishnaswami-protocols.md. -/

/-!
# An ω-continuous monad on types is a strong Elgot monad
(notes/concurrent/bridge.md 2.1, (B1b))

`ContMonad` (`Dom/ContMonad.lean`) is a monad on types as a Kleisli triple, with iteration in a
context as a least fixed point.  Here it is put in the categorical form of `Cat/ElgotMonad.lean`.

* `ContMonad.dg f`: iteration with no context, `f† x = iter (f ∘ snd) ((), x)`; its five laws
  `dg_fix`, `dg_nat`, `dg_codiag`, `dg_unif`, `dg_str`, as equations between functions.  The
  law of strength follows from naturality and uniformity.
* `ContMonad.toMonad`: Mathlib's monad on the category of types, from `ret` and `bind`.
* `ContMonad.toStrongMonad`: with the strength `(δ, t) ↦ bind t (x ↦ ret (δ, x))`.
* `ContMonad.toStrongElgotMonad`: **a `ContMonad` is a `StrongElgotMonad (Type u)`**.

So the trees over a signature are a strong Elgot monad in the sense of proofs.md 1.8
(`Tree.contMonad`), and every construction for strong Elgot monads applies to them.
-/

@[expose] public section

universe u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace ContMonad

variable (M : ContMonad.{u}) {Δ X X' Y Z : Type u}

/-! ## Iteration with no context -/

/-- Iteration with no context: `f†`. -/
noncomputable def dg (f : X → M.T (Y ⊕ X)) (x : X) : M.T Y :=
  M.iter (Δ := PUnit.{u + 1}) (fun p => f p.2) (PUnit.unit, x)

theorem dg_eq (f : X → M.T (Y ⊕ X)) :
    M.iter (Δ := PUnit.{u + 1}) (fun p => f p.2) = fun p => M.dg f p.2 := rfl

/-- fixpoint -/
theorem dg_fix (f : X → M.T (Y ⊕ X)) (x : X) :
    M.dg f x = M.bind (f x) (Sum.elim M.ret (M.dg f)) :=
  M.iter_apply (Δ := PUnit.{u + 1}) (fun p => f p.2) (PUnit.unit, x)

/-! ## The monad of the category of types -/

/-- The strength: `(δ, t) ↦ bind t (x ↦ ret (δ, x))`. -/
def str (Δ X : Type u) : Δ ⊗ M.T X ⟶ M.T (Δ ⊗ X) :=
  ↾fun p : Δ × M.T X => M.bind p.2 fun x => M.ret ((p.1, x) : Δ × X)

/-- codiagonal -/
theorem dg_codiag (f : X → M.T ((Y ⊕ X) ⊕ X)) (x : X) :
    M.dg (M.dg f) x = M.dg (fun x => M.bind (f x) fun z => M.ret (codiag z)) x :=
  congrFun (M.iter_codiag (Δ := PUnit.{u + 1}) (fun p => f p.2)) (PUnit.unit, x)

end ContMonad

end SSA
