module

public import Silmaril.SSA.KrishnaswamiLiberalJoin.Thread.PoolLiberalJoinOk.Thms
public import Silmaril.SSA.KrishnaswamiLiberalJoin.Thread.PoolLazyBackShared.Thms
public import Silmaril.SSA.KrishnaswamiTokNamed.Thread.PoolTokNamed.Thms
public import Silmaril.SSA.KrishnaswamiLiberalJoin.Run.SysLive.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLiberalSoundA.lean
   Revision e4af7af9c2c80e8a1127c424e6398732ed3f78bd. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.Ve4af7af9.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt LbThr stripTok markHeld stripTok_smul stripTok_empty markHeld_empty)
open _root_.SSA.V6807f849.SC.Pool
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

/-- A run token of the whole `z'` of `σ'`, at an id that `σ'` has no entry of, is one of the whole `z`
of `σ`, at an id that `σ` has no entry of; or it is a token of a formula whose parts are the unit. -/
def TokRel (sem : Fml → Set (Part 𝔸 W Fml)) (σ σ' : Cfg 𝔸 S W Fml X) (z z' : Part 𝔸 W Fml) :
    Prop :=
  ∀ (a : 𝔸) (x : Excl Fml), z'.2.2.2.val a = some x → σ'.th.val a = none →
    (z.2.2.2.val a = some x ∧ σ.th.val a = none) ∨ ∀ p ∈ sem x.val, p = emp

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

/-- What the clause `loose` asks of the whole `z` of a pool `σ`: a run token of `z` at an id that is not
of `P` and has no entry has a formula whose parts have no token at a name of `P`. -/
def LooseAt (sem : Fml → Set (Part 𝔸 W Fml)) (P : Finset 𝔸) (σ : Cfg 𝔸 S W Fml X)
    (z : Part 𝔸 W Fml) : Prop :=
  ∀ (a : 𝔸) (Q : Fml), z.2.2.2.val a = some ⟨Q⟩ → a ∉ P → σ.th.val a = none →
    ∀ p ∈ sem Q, stripTok P p = p

end

end SSA.Ve4af7af9.SC.Pool
