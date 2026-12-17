module

public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffREnd.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/EffRSmul.lean
   Revision 26b65f27bbb41acd9277548fd81c824699bcaaa2. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.Pool

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

/-- Rename the known atoms and pool, and map the observer state by `f`. -/
def stMap {Q Q' : Type u} (π : FinPerm 𝔸) (f : Q → Q')
    (u : Finset 𝔸 × Cfg 𝔸 S W Fml X × Q) : Finset 𝔸 × Cfg 𝔸 S W Fml X × Q' :=
  (u.1.map π.toEmbedding, π • u.2.1, f u.2.2)

/-- A copy of `Q` in which `τ` acts on the underlying state as `π * τ * π⁻¹`. -/
structure ConjQ (π : FinPerm 𝔸) (Q : Type u) : Type u where
  /-- State in the original coordinates. -/
  val : Q

instance ConjQ.instMulAction (π : FinPerm 𝔸) (Q : Type u) [MulAction (FinPerm 𝔸) Q] :
    MulAction (FinPerm 𝔸) (ConjQ π Q) where
  smul τ q := ⟨(π * τ * π⁻¹) • q.val⟩
  one_smul q := by
    show (⟨(π * 1 * π⁻¹) • q.val⟩ : ConjQ π Q) = q
    rw [mul_one, mul_inv_cancel, one_smul]
  mul_smul τ τ' q := by
    show (⟨(π * (τ * τ') * π⁻¹) • q.val⟩ : ConjQ π Q) = ⟨(π * τ * π⁻¹) • (π * τ' * π⁻¹) • q.val⟩
    simp [← mul_smul, mul_assoc]

/-- Pull an observer back by `π`. Parts move by `π⁻¹` and proposed moves are tested in `E` via `π`. -/
def Env.conj (E : Env 𝔸 W Fml X) (π : FinPerm 𝔸) : Env 𝔸 W Fml X where
  Q := ConjQ π E.Q
  part q := π⁻¹ • E.part q.val
  move q B N l acc q' :=
    E.move q.val (B.map π.toEmbedding) (N.map π.toEmbedding) (π • l) acc q'.val

instance Env.conj.instMulAction (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q]
    (π : FinPerm 𝔸) : MulAction (FinPerm 𝔸) (E.conj π).Q :=
  ConjQ.instMulAction π E.Q

end SSA.Pool

namespace SSA.SC.Pool
export _root_.SSA.Pool (stMap ConjQ)
end SSA.SC.Pool

namespace SSA.SC.Pool.ConjQ
export _root_.SSA.Pool.ConjQ (mk val instMulAction)
end SSA.SC.Pool.ConjQ

namespace SSA.SC.Pool.Env
export _root_.SSA.Pool.Env (conj)
end SSA.SC.Pool.Env

namespace SSA.SC.Pool.Env.conj
export _root_.SSA.Pool.Env.conj (instMulAction)
end SSA.SC.Pool.Env.conj
