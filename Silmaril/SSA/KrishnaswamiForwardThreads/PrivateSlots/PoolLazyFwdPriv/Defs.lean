module

public import Silmaril.SSA.KrishnaswamiForwardThreads.PrivateSlots.PoolLazyFwdKey.Thms
public import Silmaril.SSA.KrishnaswamiPoolScript.Thread.PoolSidesOne.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdPriv.lean
   Revision 3d458426bf8193e9c250397f91c85c21fafa2091. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V3d458426.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.Ve2a996fe.SC.Pool

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

/-- The clauses `privLk` and `privTh` of `FwdAt`, of a table `T`, with `A` the entries that the rest
made and `P` the threads of the rest. -/
def PrivOk (sem : Fml → Set (Part 𝔸 W Fml)) (T : Tbl 𝔸 W Fml) (A P : Finset 𝔸) : Prop :=
  (∀ (n : 𝔸) (φ : Fml) (e : LockE (Part 𝔸 W Fml)), T.lk.val n = some (φ, e) →
    ∀ r ∈ sem φ, Disjoint (tkn r) A) ∧
  (∀ (n : 𝔸) (φ : Fml) (e : ThrE (Part 𝔸 W Fml)), T.th.val n = some (φ, e) →
    (∀ r ∈ sem φ, Disjoint (tkn r) A) ∨ (e = .running ∧ n ∉ P))

end

end SSA.V3d458426.SC.Pool
