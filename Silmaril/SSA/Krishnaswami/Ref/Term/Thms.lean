module

public import Silmaril.SSA.Krishnaswami.Ref.Term.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Ref.Term

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Term.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom

namespace Tree

variable {𝔸 : Type*} {S : ActSig.{u}} [∀ k, MulAction (FinPerm 𝔸) (S.Arg k)]
  [∀ k, MulAction (FinPerm 𝔸) (S.Ret k)] {X Y : Type u} [MulAction (FinPerm 𝔸) X]
  [MulAction (FinPerm 𝔸) Y]

theorem smul_dagger_le (π : FinPerm 𝔸) {c c' : X → Tree S.R (Y ⊕ X)}
    (h : ∀ x, π • c x = c' (π • x)) (x : X) : π • dagger c x ≤ dagger c' (π • x) :=
  proof_smul_dagger_le π h x

/-- `†` is equivariant. -/
theorem smul_dagger (π : FinPerm 𝔸) {c c' : X → Tree S.R (Y ⊕ X)}
    (h : ∀ x, π • c x = c' (π • x)) (x : X) : π • dagger c x = dagger c' (π • x) :=
  proof_smul_dagger π h x

end Tree

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]

namespace Model

variable (I : Model 𝔸 S W)

theorem smul_act (π : FinPerm 𝔸) (f : S.EOp) (a : I.ty (S.esrc f)) :
    π • I.act f a = I.act f (π • a) :=
  proof_smul_act I π f a

theorem smul_inhale (π : FinPerm 𝔸) (A : S.Ty) (𝓟 : Fam 𝔸 (I.ty A) W) :
    π • I.inhale A 𝓟 = I.inhale A (π • 𝓟) :=
  proof_smul_inhale I π A 𝓟

theorem smul_exhale (π : FinPerm 𝔸) (A : S.Ty) (𝓟 : Fam 𝔸 (I.ty A) W) :
    π • I.exhale A 𝓟 = I.exhale A (π • 𝓟) :=
  proof_smul_exhale I π A 𝓟

theorem smul_observe (π : FinPerm 𝔸) (A : S.Ty) (𝓟 : Fam 𝔸 (I.ty A) W) :
    π • I.observe A 𝓟 = I.observe A (π • 𝓟) :=
  proof_smul_observe I π A 𝓟

theorem smul_new (π : FinPerm 𝔸) : π • I.new = I.new :=
  proof_smul_new I π

end Model

namespace RTm

variable {I : Model 𝔸 S W}

/-- (M0): the denotation is equivariant in the environment. -/
theorem den_smul (π : FinPerm 𝔸) : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} → (t : RTm I Γ l P) →
    (γ : I.env Γ) → SemRel I π l P (t.den γ) (t.den (π • γ)) :=
  @proof_den_smul 𝔸 _ _ S W _ I π

end RTm

end Ref

end SSA
