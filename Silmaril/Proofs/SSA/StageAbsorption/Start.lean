module

public import Silmaril.SSA.StageAbsorption.Collection.Thms
public import Silmaril.SSA.StageAbsorption.Partition.Thms
public import Silmaril.SSA.KrishnaswamiLiberalSound.Thread.PoolLiberalSoundB.Defs

/-! Independent proofs for Neel Krishnaswami's loop stage. -/

public section

universe u

namespace SSA.Pool.StageAbsorption

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.SC.Pool (LibSt)
open SSA.Ve4af7af9.SC.Pool (LibJoinF)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Z Y : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {o : LibSt 𝔸 S W Fml Y E.Q}
  {D₀ D G sn : Finset 𝔸} {g p : Part 𝔸 W Fml} {t : 𝔸} {tk : Option Fml} {z : Z}
  {σ σ' : Cfg 𝔸 S W Fml Z} {v ρ m : Cfg 𝔸 S W Fml Y}

namespace Proofs

variable {B N : Finset 𝔸} {R : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {whole : Part 𝔸 W Fml}
  {π : FinPerm 𝔸} {s : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {own : W → Finset 𝔸}

private theorem collection_part
    (pre : PreStart M sem E G R F D σ g o sn) (fit : FitsAt sem σ g whole)
    {a : Part 𝔸 W Fml} (mv : Move sem σ g (.cont t z p tk) σ' a) :
    t ∈ D ∧ t ∉ σ'.pool.dom ∧ σ'.tok.dom ⊆ σ.tok.dom ∧
      Supports (↑D : Set 𝔸) a ∧ Disjoint (tkn a) o.free ∧ BigJoin (σ'.part a) σ'.slots whole := by
  cases mv with
  | cont out hp hj =>
    have key := FMap.mem_dom_of_eq_some out
    have visible : ∀ U : Finset 𝔸, Supports (↑U : Set 𝔸) σ →
        t ∈ U ∧ Supports (↑U : Set 𝔸) p ∧ Supports (↑U : Set 𝔸) (σ.tokPart t) := by
      intro U h
      have bound : Supports (↑U : Set 𝔸) σ.out := fun π hπ => congrArg Cfg.out (h π hπ)
      have ht := FMap.dom_subset_of_supports bound key
      refine ⟨ht, fun π hπ => congrArg Prod.snd (FMap.supports_val bound out π hπ), ?_⟩
      intro π hπ
      change π • optTok W t (σ.tok.val t) = optTok W t (σ.tok.val t)
      rw [smul_optTok, Cfg.smul_tok_val, h π hπ, hπ t ht]
    obtain ⟨ht, hdp, hdt⟩ := visible D pre.known.pool
    have both := (supp_join_subset hp).trans
      (Finset.union_subset (supports_iff_supp.mp hdp) (supports_iff_supp.mp hdt))
    have dg := (supports_iff_supp.mp pre.seen.2.2.2).trans pre.seen.1
    refine ⟨ht, Finset.disjoint_left.mp pre.outThr key, ?_,
      supports_iff_supp.mpr ((supp_join_subset hj).trans (Finset.union_subset dg both)), ?_,
      Cfg.bigJoin_cont fit.prod out hp hj⟩
    · change (σ.tok.erase t).dom ⊆ σ.tok.dom
      rw [FMap.dom_erase]
      exact Finset.erase_subset _ _
    obtain ⟨U, hU, dis⟩ := pre.conf
    obtain ⟨-, hu, hut⟩ := visible U hU
    rw [tkn_join hj, tkn_join hp, Finset.disjoint_union_left, Finset.disjoint_union_left]
    exact ⟨pre.tkFree, dis.mono_left (tkn_subset_of_supports hu),
      dis.mono_left (tkn_subset_of_supports hut)⟩

theorem start
    (back : BackHyp M sem E (id : Y → Y) own G)
    (mark : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q))
    (pre : PreStart M sem E G R F D σ g o sn)
    (fit : FitsAt sem σ g whole)
    (cont : LzThr M sem (SSA.SC.Pool.Env.liberal M sem E F) G R
      (LzSt.start S Y g o sn) B N (.cont t z p tk) x)
    (mv : Move sem σ g (.cont t z p tk) σ' (LzSt.shown x))
    (fit' : Fits sem σ' (LzSt.shown x)) (fresh : Disjoint B D)
    (read : PRel (Cont d) NoRes σ' ρ) (sp : Split v ρ (Cfg.one Tbl.nil t (d z) p tk))
    (old : LibJoinF M sem E G π (D₀, v, o) s m) (sub : D₀ ⊆ D) :
    BackStart M sem E own G (fun (_ : Y) _ _ => False) F (D ∪ N ∪ supp (𝔸 := 𝔸) whole.1) ρ x := by
  let D₁ := D ∪ N ∪ supp (𝔸 := 𝔸) whole.1
  obtain ⟨eq, -, -, -, env, wait, priv, bd, park, seen, prod, -⟩ := LzThr.cont_start cont
  obtain ⟨shown, u, -, pool⟩ := collected cont
  obtain ⟨ht, notIn, shrink, hpart, tk, whole'⟩ := collection_part pre fit mv
  obtain ⟨V, vd, vg, hv, oldPool, oldEnv, clear⟩ := old.base.freeX
  have vD := vd.trans sub
  have d1 : D ⊆ D₁ := Finset.subset_union_left.trans Finset.subset_union_left
  have peer := (supports_split sp hv).1
  have avoid : Disjoint V (x.wait ∪ x.env.free) := by
    rw [wait, env, Finset.disjoint_union_right]
    exact ⟨fresh.symm.mono_left vD, clear⟩
  have lib := SSA.SC.Pool.Env.Named.liberal back.w1 back.pers back.equiv back.noInv back.semEq back.named mark
  have named : (Env.lazyOf M sem E G (fun (_ : Y) _ _ => False) F).Named G :=
    SSA.Ve2a996fe.SC.Pool.Env.Named.lazy back.w1 back.pers back.equiv back.noInv back.semEq
      (fun _ _ _ _ _ h => h) lib (fun π hπ q h => mark π hπ q.env h) (fun _ _ _ => rfl)
  have st : Supports (↑sn : Set 𝔸) (LzSt.start S Y g o sn) := by
    refine LzSt.supports_iff.mpr ⟨?_, pre.seen.2.2.2, pre.seen.2.2.1, Finset.empty_subset _,
      Finset.empty_subset _, ?_, subset_rfl, fun π _ => NomSepAlg.smul_emp π⟩
    · intro π _
      change π • (⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y) = _
      rw [Cfg.smul_mk, Tbl.smul_nil, FMap.smul_empty, FMap.smul_empty, FMap.smul_empty, NomSepAlg.smul_emp]
      rfl
    · intro b hb
      exact (List.not_mem_nil hb).elim
  have hs : Supports (↑x.seen : Set 𝔸) x := by
    rw [seen]
    exact (LzThr.made back.w1 back.pers back.noInv lib pre.seen.2.1 st cont).1
  have ss : sn ⊆ x.seen := by rw [seen]; exact Finset.subset_union_left.trans Finset.subset_union_left
  have kd : x.seen ⊆ D₁ := by
    rw [seen, ← eq]
    exact Finset.union_subset
      ((Finset.union_subset_union_left pre.seen.1).trans Finset.subset_union_left)
      ((mv.given_subset pre.known.pool).trans d1)
  have peers : ρ.pool.dom = σ.pool.dom := read.pool.dom_eq.trans (congrArg FMap.dom mv.pool_eq)
  refine
    { tbl := by rw [pool]; rfl
      rout := by rw [pool]; rfl
      priv := priv
      bound := bd
      park := park
      known := ⟨named.mono ((vg.trans vD).trans d1), peer.mono (Finset.coe_subset.mpr (vD.trans d1)),
        fun π hπ => congrArg Sum.inl (hs.mono (Finset.coe_subset.mpr kd) π hπ)⟩
      fit := read.fits_iff.mpr fit'
      prodOk := by rw [env]; exact prod
      libProd := by rw [env]; exact pre.libProd
      libFix := ⟨sn, pre.seen.2.1, env.symm ▸ pre.seen.2.2.1, ss, wait.symm ▸ fresh.symm.mono_left pre.seen.1⟩
      seenPool := (LzSt.supports_iff.mp hs).1
      seenWait := (LzSt.supports_iff.mp hs).2.2.2.1
      conf := ⟨V, peer, avoid⟩
      libConf := by rw [env] at avoid ⊢; exact ⟨V, oldPool, oldEnv, avoid⟩
      noOwn := by rw [← shown, wait]; exact fresh.symm.mono_left ((back.ownSupp _).trans (supp_fst_subset_part hpart))
      shWait := by rw [wait]; exact fresh.symm.mono_left ((supp_snd_subset _).trans (supports_iff_supp.mp hpart))
      restThr := ?_
      libThr := by rw [env, peers]; exact pre.libThr
      libTok := by rw [env, read.tok]; exact pre.libTok.mono_left shrink
      libPrivThr := by rw [env, peers]; exact pre.libPrivThr
      libOld := by rw [env]; exact pre.libOld
      tkFree := by rw [← shown, env]; exact tk
      gFree := by rw [env]; exact pre.gFree
      oldTok := ?_ }
  · rw [pool, read.pool.dom_eq, wait]
    apply Finset.disjoint_singleton_left.mpr
    exact fun h => (Finset.mem_union.mp h).elim notIn (Finset.disjoint_left.mp fresh.symm ht)
  · intro w hw
    rw [(read.fitsAt_iff.mp hw).prod.func whole', env]
    exact pre.oldTok whole fit

end Proofs
end SSA.Pool.StageAbsorption
