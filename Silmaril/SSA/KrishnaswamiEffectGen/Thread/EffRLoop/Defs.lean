module

public import Silmaril.SSA.KrishnaswamiEffectGen.Thread.EffRBind.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/EffRLoop.lean
   Revision 85c8a51549491e30ec0193ed6b5333229ba071b8.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-effect-gen.md. -/

/-! Read-only iteration by a body that either returns a value or diverges. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W}
  {A Y : Type u} [Nominal 𝔸 A] [Nominal 𝔸 Y]

open Classical in
/-- Select a return above the body in the run order, or bottom if no eligible return exists. -/
noncomputable def roBody (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (D : Finset 𝔸)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (Inv : A → Prop) (p : Part 𝔸 W Fml) :
    A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A) := fun a =>
  if h : (supp a ⊆ D ∧ Inv a) ∧ ∃ z, LeRet M sem D (c a) (Tree.ret z) p then
    Tree.ret (Classical.choose h.2) else ⊥

end Pool

end SSA
