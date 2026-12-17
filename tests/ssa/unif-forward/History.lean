module

import Silmaril.SSA.KrishnaswamiUnifForward.Historical.PoolLazyFwd.Thms
import Silmaril.SSA.KrishnaswamiUnifForward.Thread.PoolLazyFwd.Thms

/-! Compare two of Neel Krishnaswami's forward relations. See NOTICES/KrishnaswamiSSA.
These are independent comparison proofs with explicit extra hypotheses. -/

namespace SSA.Vc314fd3e.SC.Pool.Clients

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt)
open SSA.V710257e1.SC.Pool
open scoped ProdAlg

universe u

variable {𝔸 W Fml Y Z Zr : Type u} {S : ActSig.{u}} [DecidableEq 𝔸] [Infinite 𝔸]
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {own : W → Finset 𝔸} {G : Finset 𝔸} {F : E.Q → Prop}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y}
  {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
  {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
  {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
  {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}

/-- The state relations coincide when erasure does nothing and the two
renamed heaps agree. No such agreement is presumed along a whole run. -/
theorem agreeAt (empty : x.env.free = ∅)
    (heap : (θ • r.2.2.2.1).1 = bdPerm pre • x.prod.1) :
    SSA.V9a240ab8.SC.Pool.FwdAt M sem E own G Rs F τz d θ pre gh x r l ↔
      FwdAt M sem E own G Rs F τz d θ pre gh x r l := by
  have ho : LibSt.noFree x.env = x.env := by unfold LibSt.noFree; rw [← empty]
  have hl : LzSt.noFree x = x := by unfold LzSt.noFree; rw [ho]
  constructor
  · intro h
    fail_if_success exact h
    refine { h with
      heap := by rw [heap]; exact h.heap
      phase := ?_
      libFree := ?_
      tkFree := by rw [empty]; exact Finset.disjoint_empty_right _
      gFree := by rw [empty]; exact Finset.disjoint_empty_right _ }
    · rw [ho, hl]
      have hp := h.phase
      unfold BackInvAt at hp
      rw [h.st] at hp
      exact hp
    · rcases h.phase with ⟨_, _, _, hp⟩ | inv
      · exact hp.libConf
      · unfold BackInvAt at inv
        rw [h.st] at inv
        obtain ⟨s, a, b, dis⟩ := inv.libConf
        exact ⟨s, a, b, dis.mono_right Finset.subset_union_right⟩
  · intro h
    fail_if_success exact h
    refine { h with
      heap := by rw [← heap]; exact h.heap
      phase := ?_ }
    have hp := h.phase
    rw [ho, hl] at hp
    unfold BackInvAt
    rw [h.st]
    exact hp

end SSA.Vc314fd3e.SC.Pool.Clients
