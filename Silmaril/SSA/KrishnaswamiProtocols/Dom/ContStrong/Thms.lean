module

public import Silmaril.SSA.KrishnaswamiProtocols.Dom.ContStrong.Defs
import Silmaril.Proofs.SSA.KrishnaswamiProtocols.Dom.ContStrong

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Dom/ContStrong.lean
   Revision 1e57f9a6d08ccf249e943f48566cb0243248574f. See docs/ssa/ssa-v2/krishnaswami-protocols.md. -/

@[expose] public section

universe u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace ContMonad

variable (M : ContMonad.{u}) {Δ X X' Y Z : Type u}

/-- naturality -/
theorem dg_nat (f : X → M.T (Y ⊕ X)) (g : Y → M.T Z) (x : X) :
    M.bind (M.dg f x) g =
      M.dg (fun x => M.bind (f x)
        (Sum.elim (fun y => M.bind (g y) fun z => M.ret (Sum.inl z))
          fun x' => M.ret (Sum.inr x'))) x :=
  proof_dg_nat M f g x

/-- uniformity -/
theorem dg_unif (f : X → M.T (Y ⊕ X)) (g : X' → M.T (Y ⊕ X')) (h : X → X')
    (hyp : ∀ x, M.bind (f x) (Sum.elim (fun y => M.ret (Sum.inl y))
      fun x' => M.ret (Sum.inr (h x'))) = g (h x)) (x : X) :
    M.dg f x = M.dg g (h x) :=
  proof_dg_unif M f g h hyp x

/-- strength: iteration beside a parameter.  From naturality and uniformity. -/
theorem dg_str (f : X → M.T (Y ⊕ X)) (d : Δ) (x : X) :
    M.bind (M.dg f x) (fun y => M.ret (d, y)) =
      M.dg (fun q : Δ × X => M.bind (f q.2)
        (Sum.elim (fun y => M.ret (Sum.inl (q.1, y))) fun x' => M.ret (Sum.inr (q.1, x'))))
        (d, x) :=
  proof_dg_str M f d x

/-- Mathlib's monad on the category of types, from `ret` and `bind`. -/
def toMonad : Monad (Type u) where
  obj X := M.T X
  map f := ↾fun t => M.bind t fun x => M.ret (f x)
  map_id := by exact (proof_toMonad M).map_id
  map_comp := by exact (proof_toMonad M).map_comp
  η :=
    { app X := ↾fun x => M.ret x
      naturality := by exact (proof_toMonad M).η.naturality }
  μ :=
    { app X := ↾fun tt => M.bind tt fun t => t
      naturality := by exact (proof_toMonad M).μ.naturality }
  assoc := by exact (proof_toMonad M).assoc
  left_unit := by exact (proof_toMonad M).left_unit
  right_unit := by exact (proof_toMonad M).right_unit

/-- An ω-continuous monad on types is a strong monad. -/
def toStrongMonad : StrongMonad (Type u) where
  toMonad := M.toMonad
  str Δ X := M.str Δ X
  str_naturality := by exact (proof_toStrongMonad M).str_naturality
  str_leftUnitor := by exact (proof_toStrongMonad M).str_leftUnitor
  str_associator := by exact (proof_toStrongMonad M).str_associator
  str_eta := by exact (proof_toStrongMonad M).str_eta
  str_mu := by exact (proof_toStrongMonad M).str_mu

/-- Kleisli extension, at a point. -/
theorem toStrongMonad_ext_apply {X Y : Type u} (k : X ⟶ M.T Y) (t : M.T X) :
    M.toStrongMonad.ext k t = M.bind t fun x => k x :=
  proof_toStrongMonad_ext_apply M k t

open Distributive in
/-- **An ω-continuous monad on types is a strong Elgot monad** (proofs.md 1.8). -/
noncomputable def toStrongElgotMonad : StrongElgotMonad (Type u) where
  toStrongMonad := M.toStrongMonad
  dagger f := ↾M.dg fun x => f x
  fixpoint := by exact (proof_toStrongElgotMonad M).fixpoint
  naturality := by exact (proof_toStrongElgotMonad M).naturality
  codiagonal := by exact (proof_toStrongElgotMonad M).codiagonal
  uniformity := by exact (proof_toStrongElgotMonad M).uniformity
  strength := by exact (proof_toStrongElgotMonad M).strength

end ContMonad

end SSA
