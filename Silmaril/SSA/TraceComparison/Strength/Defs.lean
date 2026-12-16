module

public import Silmaril.SSA.Krishnaswami.Seg.Elgot.Thms

/-! Cartesian strength in **Neel Krishnaswami**'s Kleisli interface for
*ssa-v2*, (G1–G2). These definitions are new to Silmaril.
See NOTICES/KrishnaswamiSSA for the source revision. -/

@[expose] public section

universe a u v w

namespace SSA.ElgotMonad

open Nom

variable {𝔸 : Type a} [DecidableEq 𝔸] (M : ElgotMonad.{a, u, v} 𝔸)
  {P Q X Y Z : Type u} [Nominal 𝔸 P] [Nominal 𝔸 Q]
  [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

/-- Pair a result with a fixed parameter. Nominal bind takes bound
names apart from the pairing function. -/
def strength (p : P) (m : M.T X) : M.T (P × X) :=
  M.bind m fun x => M.ret (p, x)

/-- Carry the parameter through both exits and feedback. -/
def carry (f : X → M.T (Y ⊕ X)) (s : P × X) : M.T ((P × Y) ⊕ (P × X)) :=
  M.bind (f s.2) fun r => M.ret (Sum.map (Prod.mk s.1) (Prod.mk s.1) r)

end SSA.ElgotMonad
