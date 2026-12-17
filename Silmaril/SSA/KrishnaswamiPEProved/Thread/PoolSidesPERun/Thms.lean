module

public import Silmaril.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEFit.Thms
public import Silmaril.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEStep.Thms
public import Silmaril.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEMove.Thms
public import Silmaril.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEProbe.Thms
import Silmaril.Proofs.SSA.KrishnaswamiPEProved.Thread.PoolSidesPERun

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolSidesPERun.lean
   Revision 2d0080c609ab86c94ceec0991a2a93b69b488fdf. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V2d0080c6.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.Vc314fd3e.SC.Pool
open _root_.SSA.Veacde6ef.SC.Pool
open _root_.SSA.V710257e1.SC.Pool (SafeActs)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {own : W → Finset 𝔸}

omit [Infinite 𝔸] in
/-- A permutation that fixes the names of a set fixes the set. -/
theorem map_eq_self_of_fixes {π : FinPerm 𝔸} {B : Finset 𝔸} (h : ∀ a ∈ B, π a = a) :
    B.map π.toEmbedding = B :=
  proof_map_eq_self_of_fixes h

/-- The swap renames a set into the set with `u'`, if `u'` is not of it. -/
theorem map_swap_subset {u u' : 𝔸} {N : Finset 𝔸} :
    N.map (FinPerm.swap u u').toEmbedding ⊆ N ∪ {u'} ∪ {u} :=
  proof_map_swap_subset

theorem supp_fst_sub (z : Part 𝔸 W Fml) : supp (𝔸 := 𝔸) z.1 ⊆ supp z :=
  proof_supp_fst_sub z

/-- The names of the part of the environment at a state whose names are known. -/
theorem Known.supp_env {G : Finset 𝔸} {H : Set (SHist 𝔸 W Fml X)} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml X} {q : SHist 𝔸 W Fml X} (hK : Known (Env.script G H) D σ q) :
    supp (𝔸 := 𝔸) q.part ⊆ D :=
  Known.proof_supp_env hK

/-- **The renamed run.**  Along a run in `sdCut` from the start, the mixed pool beside the renamed
script runs from the renamed start, with the names known growing at most by `u'`, and the invariant
of the tokens holds. -/
theorem pe_run (hP : PEHyp M sem own) {G : Finset 𝔸} {H : Set (SHist 𝔸 W Fml X)} {u u' : 𝔸}
    {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} {o : Option Fml} {h : SHist 𝔸 W Fml X}
    (hS : Start (Env.script G H) D T t p o h) (huD : u ∈ D) (hc : Supports (↑D : Set 𝔸) c)
    (hp : FinPerm.swap u u' • p = p) (ht : FinPerm.swap u u' t = t)
    (ho : FinPerm.swap u u' • o = o)
    (hsafe : ∀ v, (sdCut M sem (Env.script G H) (FinPerm.swap u u')).Reach
        ((D, Cfg.one T t c p o, h), ∅, ∅) v → SafeActs M v.1.2.1)
    {v : (Finset 𝔸 × Cfg 𝔸 S W Fml X × SHist 𝔸 W Fml X) × Finset 𝔸 × Finset 𝔸}
    (hR : (sdCut M sem (Env.script G H) (FinPerm.swap u u')).Reach
        ((D, Cfg.one T t c p o, h), ∅, ∅) v)
    (hu' : u' ∉ v.1.1) :
    ∃ D' : Finset 𝔸,
      (sys M sem (Env.script (G.map (FinPerm.swap u u').toEmbedding)
          (FinPerm.swap u u' • H))).Reach
        (D ∪ {u'}, Cfg.one (FinPerm.swap u u' • T) t c p o, FinPerm.swap u u' • h)
        (D', mixCfg (FinPerm.swap u u') v.2.1 v.2.2 v.1.2.1, FinPerm.swap u u' • v.1.2.2) ∧
      D' ⊆ v.1.1 ∪ {u'} ∧ PEInv (FinPerm.swap u u') u u' v.2.1 v.2.2 v.1.2.1 v.1.2.2.part ∧
      Known (Env.script G H) v.1.1 v.1.2.1 v.1.2.2 :=
  proof_pe_run hP hS huD hc hp ht ho hsafe hR hu'

/-- **(PE) with `u` known.** -/
theorem peOkKn : PEOkKn (X := X) M sem own :=
  proof_peOkKn

/-- **The corollary that (S3) uses.** -/
theorem givenTakenOk {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} :
    GivenTakenOk (X := X) M sem Sp own :=
  proof_givenTakenOk

end SSA.V2d0080c6.SC.Pool
