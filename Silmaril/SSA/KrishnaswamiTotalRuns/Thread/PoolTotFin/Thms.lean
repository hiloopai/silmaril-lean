module

public import Silmaril.SSA.KrishnaswamiTotalRuns.Thread.PoolTotFin.Defs
import Silmaril.Proofs.SSA.KrishnaswamiTotalRuns.Thread.PoolTotFin

/- Neel Krishnaswami, ssa-v2, lean/SSA/SC/Thread/PoolTotFin.lean
   Revision 2a6dc9b04c26ee5d743c6330178da0673a4bf605. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {lvl : Fml → ℕ}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A finite interaction followed by autonomous divergence satisfies the test. -/
theorem DivAt.stepsInfAt {E : Env 𝔸 W Fml X} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q q' : E.Q}
    (h : DivAt M sem E D σ q q') : StepsInfAt M sem E D σ q := by
  obtain ⟨D', σ', hr, hd⟩ := h
  exact Sys.StepsInf.of_reach hr hd.stepsInf

/-- Total ranks on all live threads exclude both failures, for every observer. -/
theorem GoodTot.not_stepsInf {E : Env 𝔸 W Fml X} {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    {Rk : 𝔸 → Ordinal.{u}} (hG : GoodTot M sem lvl u.1 u.2.1 Rk) :
    ¬ (sys M sem E).StepsInf u :=
  GoodTot.proof_not_stepsInf hG

/-- P2 for a single totally safe thread. The table, token, observer and additional
known names are arbitrary. -/
theorem _root_.SSA.Machine.SafeDTotRev.not_stepsInf {E : Env 𝔸 W Fml X} {Q : PostT 𝔸 W Fml X}
    {Sp : PostP 𝔸 W Fml} {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    {m : WithTop ℕ} {O : Finset ℕ} (hs : M.SafeDTotRev True sem lvl Q Sp D c p m O) {D₁ : Finset 𝔸}
    (hD : D ⊆ D₁) (T : Tbl 𝔸 W Fml) (t : 𝔸) (o : Option Fml) (q : E.Q) :
    ¬ StepsInfAt M sem E D₁ (Cfg.one T t c p o) q := by
  obtain ⟨α, hα⟩ := hs
  exact GoodTot.not_stepsInf (lvl := lvl) (GoodTot.one ⟨Q, Sp, D, m, O, hD, hα⟩ T t o)

end Pool

end SSA

namespace SSA.SC.Pool.DivAt
export _root_.SSA.Pool.DivAt (stepsInfAt)
end SSA.SC.Pool.DivAt

namespace SSA.SC.Pool.GoodTot
export _root_.SSA.Pool.GoodTot (not_stepsInf)
end SSA.SC.Pool.GoodTot

namespace SSA.Machine.SafeDTot
export _root_.SSA.Machine.SafeDTotRev (not_stepsInf)
end SSA.Machine.SafeDTot
