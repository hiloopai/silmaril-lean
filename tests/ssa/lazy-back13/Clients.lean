module

import Silmaril.SSA.KrishnaswamiPoolLazySeen.Thms
import Silmaril.SSA.KrishnaswamiPoolLazyBack.Thms
import Silmaril.SSA.KrishnaswamiPoolLazyBack13.Thms

/-! Independent clients of Neel Krishnaswami's thirteenth-pass SC interface.
See NOTICES/KrishnaswamiSSA. -/

universe u

namespace SSA.V35c1ddb8.SC.Pool.Clients

open _root_.SSA.Pool
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
/-- The new prediction implies the historical one on the very same state. -/
theorem historical {Q : Type u} {x : LzSt 𝔸 S W Fml Y Q} (h : PrAt bs x) :
    SSA.V2a3fbcd1.SC.Pool.PrAt bs x := by
  obtain ⟨pre, he, p⟩ := h
  exact ⟨pre, he, p.wait, p.seen, p.nodup⟩

omit [Infinite 𝔸] [Nominal 𝔸 Z] in
/-- If a borrowed lock copy still says held after the source releases the lock,
the new and old target tables must differ. This tests the table equation alone. -/
theorem heldCopy {Q : Type u} [MulAction (FinPerm 𝔸) Q] {σ : Cfg 𝔸 S W Fml Z}
    {x : LzSt 𝔸 S W Fml Y Q} {τ : Cfg 𝔸 S W Fml Y}
    {ρ : FinPerm 𝔸} {Pc : Finset 𝔸} {ℓ : 𝔸} {R : Fml} {r : Part 𝔸 W Fml}
    (h : BackTbl ρ Pc σ x τ) (hc : (ρ • x.pool).lk.val ℓ = some (R, .held))
    (ho : ℓ ∉ x.priv) (hs : σ.lk.val ℓ = some (R, .free r)) :
    τ.lk.val ℓ = some (R, .free r) ∧ ¬ SSA.V2a3fbcd1.SC.Pool.BackTbl ρ Pc σ x τ := by
  have eq := h.lk ℓ
  rw [hc] at eq
  simp [ho, hs, LockE.isHeld] at eq
  refine ⟨eq, fun prev => ?_⟩
  have seen := prev.lk ℓ
  rw [ite_eq_left (FMap.mem_dom_of_eq_some hc), hc, eq] at seen
  cases seen

/-- Choose one list before asking for the two simulation proofs or the initial target. -/
theorem chooseBeforeTransfer
    {f : ℕ → (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs).Q) × BkGh 𝔸}
    (htr : ∀ i, (bkSys M sem (Env.lazyOf M sem E G Rs)).tr (f i) (f (i + 1)))
    (hmk : ∀ i, ∃ j, i ≤ j ∧ (bkSys M sem (Env.lazyOf M sem E G Rs)).move (f j) true (f (j + 1)))
    (hout : ∀ i, (f i).1.2.1.out = FMap.empty) (hsafe : ∀ i, SafeActs M (f i).1.2.1)
    (hK : ∀ i, Known (Env.lazyOf M sem E G Rs) (f i).1.1 (f i).1.2.1 (f i).1.2.2)
    (ha : ∀ c ∈ (lzOf (f 0).1.2.2).bound,
      c.1 ∉ (lzOf (f 0).1.2.2).wait ∧ c.2 ∉ (lzOf (f 0).1.2.2).wait) :
    ∃ bs, (∀ i, PrAt bs (lzOf (f i).1.2.2)) ∧
      ∀ D' σ' x', BackStepOk M sem E fz own G Rs bs → BackMoveOk M sem E fz own G Rs bs →
        LzBack M sem E fz own G bs (f 0).2 (f 0).1.1 (f 0).1.2.1
          ((Env.lazyOf M sem E G Rs).part (f 0).1.2.2) (lzOf (f 0).1.2.2) D' σ' x' →
        (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Inf (D', σ', x') := by
  obtain ⟨bs, hp⟩ := prAt_of_seq htr hout ha
  exact ⟨bs, hp, fun _ _ _ hS hM h0 => back_inf_of hS hM htr hmk hout hsafe hp hK h0⟩

end SSA.V35c1ddb8.SC.Pool.Clients
