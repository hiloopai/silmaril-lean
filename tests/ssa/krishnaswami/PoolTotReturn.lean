module

import Silmaril.SSA.KrishnaswamiPoolRunsTot.Thms
import Silmaril.SSA.KrishnaswamiPoolRunsRo.Std.EqPoolRunsRo.Thms
import Silmaril.SSA.RunEffectInvariant.Thms

/-!
# Total read-only return at Neel Krishnaswami's G1 fork/join

New Silmaril client of *ssa-v2* at `3a3081d7765744e3923f6407a11dfff9a05bec73`.
See `NOTICES/KrishnaswamiSSA`.
-/

namespace SSA.RunEffects.TotalInvariant.PoolTotReturnClient

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg
open scoped ProdAlg

-- Supply both inputs to the corrected region laws, for any thread effect algebra.
example {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
    {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {I : Designated.Ref.Model A 𝒟 W}
    {U : ThrModel I.toInterpretation 𝒩} {𝓔 : CEffAlg U}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW : NomSepAlg.W1 A W) (hL : ∀ a, I.mach.LocalAct a) :
    SSA.Ref.PoolRoLawsOrder U 𝓔 :=
  SSA.Ref.poolRoLawsOrder SSA.Ref.roEndsTot (SSA.Ref.poolRoLawsTrees hE hI hW hL)

-- Krishnaswami names this application poolRoLawsOrder_std at 8692d892.
example {A : Type} [DecidableEq A] [Infinite A] : SSA.Ref.PoolRoLawsOrder (thr A) (eff A) :=
  SSA.Ref.poolRoLawsOrder SSA.SC.Std.roEndsTot_std SSA.SC.Std.poolRoLawsTrees_std

-- A return witness is unique, with support in the original reservation.
example {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
    {D : Finset A} {p : Part A (Heap A) (thr A).Fml} {c : (thr A).Tr X}
    {Q : PostT A (Heap A) (thr A).Fml X} {Sp : PostP A (Heap A) (thr A).Fml}
    {m : WithTop ℕ} {O : Finset ℕ}
    (st : Pool.HasStart (model A).sig X (thr A).sem D p)
    (ht : (model A).Mt.SafeDTotRev True (thr A).sem (thr A).lvl Q Sp D c p m O)
    (ro : Pool.RoR (model A).Mt (thr A).sem D c p) :
    ∃! x, supp x ⊆ D ∧ Pool.LeRet (model A).Mt (thr A).sem D c (Tree.ret x) p :=
  let ⟨x, hx⟩ := SSA.SC.Pool.RoR.ends_of_tot st ht ro
  ⟨x, ⟨hx.supp_ret, hx⟩, fun _ h => Pool.LeRet.ret_unique st h.2 hx⟩

local instance : SepAlg (Part ℕ (Heap ℕ) T.Fml) := NomSepAlg.toSepAlg ℕ
local instance : SepAlg (LPart ℕ (Heap ℕ) T.Fml) := NomSepAlg.toSepAlg ℕ

-- Use the wide post at which G1 is semantically total and read-only.
private theorem wideValid :
    (CJudg.reg (𝓔 := eff ℕ) .tot post parallel pre Fx.one).ValidOrder :=
  ⟨counterexample.1, counterexample.2.1⟩

private theorem fits (l : ℕ) (D : Finset ℕ) (hp : supp (cell l 0) ⊆ D) :
    Pool.HasStart (model ℕ).sig ((model ℕ).lab K) T.sem D (cell l 0) := by
  refine ⟨.still _ emp, inferInstance, insert 0 D, .unit, 0, ⟨FMap.empty, FMap.empty⟩, none,
    Finset.subset_insert _ _, Pool.start_still (by simp [supp_emp]) (by simp)
      (hp.trans (Finset.subset_insert _ _)), ?_⟩
  exact ⟨_, Pool.fitsAt_closed (w := Heap.single l (.num 0)) (join_emp _)⟩

-- The actual fork/join refines return at every reservation covering this input.
-- The strengthened threadwise triple still fails, even with a lockset-free invariant.
example (l : ℕ) (D : Finset ℕ)
    (hg : supp ((.unit, l) : (model ℕ).env Γ) ⊆ D) (hp : supp (cell l 0) ⊆ D) :
    Pool.LeRet (model ℕ).Mt T.sem D (parallel.den (.unit, l)) (Tree.ret ()) (cell l 0) ∧
    inv.LocksetFree ∧ ¬ (scTot T).ValidReg target parallel start := by
  have hq : (cell l 0, Obs.obs ⊤ ∅) ∈ pre.sat (.unit, l) := by
    obtain ⟨q, _, h, rfl, hj⟩ := admits l
    rw [join_func hj (join_emp q)]
    exact h.1
  obtain ⟨x, hx⟩ := SSA.SC.Std.roEndsTot_std wideValid trivial (.unit, l) _ hq D hg hp
    _ (fits l D hp)
  cases x
  exact ⟨hx, counterexample.2.2.1, not_total⟩

end SSA.RunEffects.TotalInvariant.PoolTotReturnClient
