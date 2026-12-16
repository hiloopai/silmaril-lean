module

public import Silmaril.SSA.Krishnaswami.Thread.TEqThrF.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEqRefl.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEqThrF.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

namespace Machine

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Q' : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {p : Part 𝔸 W Fml}

variable (M sem) in
/-- The postcondition of a tree of the model before the continuation `d`: the continuation is safe
from the part, and the part of the thread is `τ`. -/
def contPostRev (Q' : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)) (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml))
    (d : X → Tree (thrSigF 𝔸 Fml S).R Y) (τ : Tok 𝔸 Fml) :
    Finset 𝔸 → Set (X × Part 𝔸 W Fml) :=
  fun D => {y | y.2.2 = τ ∧ M.SafeDRev sem Q' Sp D (d y.1) y.2}

omit [Nominal 𝔸 X] in
/-- The postcondition of a tree of the model before a continuation grows with the names known. -/
theorem monotone_contPostRev (hQ : Monotone Q') (hSp : Monotone Sp)
    (d : X → Tree (thrSigF 𝔸 Fml S).R Y) (τ : Tok 𝔸 Fml) :
    Monotone (M.contPostRev sem Q' Sp d τ) := fun _ _ h _ hy =>
  ⟨hy.1, hy.2.weaken h (fun _ _ h' => hQ h') fun _ _ h' => hSp h'⟩

end Machine

end SSA
