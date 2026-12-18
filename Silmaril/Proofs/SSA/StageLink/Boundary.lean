module

public import Silmaril.SSA.StageLink.Apart.Thms
import Silmaril.SSA.KrishnaswamiFwdEnvRest.Thread.PoolLazyFwdEnvERestA.Thms

/-! Independent return boundary proof for Neel Krishnaswami's stage proposal. -/

public section

universe u

namespace SSA.Pool.StageLink

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.SC.Pool (LibSt stripTok)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Z Y : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {R : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {G D sn : Finset 𝔸} {g : Part 𝔸 W Fml}
  {σ : Cfg 𝔸 S W Fml Z} {o : LibSt 𝔸 S W Fml Y E.Q}
  {t : 𝔸} {tk : Option Fml} {p : Part 𝔸 W Fml}

namespace Proofs

open SSA.Vf0941925.SC.Pool (fee_tkn_strip)

-- The support of the product follows from the support of the pool,
-- the underlying state and the names permanently known by the environment.
private theorem shown_tokens (named : E.Named G) (ok : LibOk E G o) :
    Disjoint (tkn (stripTok o.priv o.prod)) o.free := by
  obtain ⟨s, pool, q, dis⟩ := ok.conf
  have sub : (↑s : Set 𝔸) ⊆ ↑(s ∪ G) := Finset.coe_subset.mpr Finset.subset_union_left
  have part := named.supp_part Finset.subset_union_right (q.mono sub)
  have prod := Cfg.supports_prod (pool.mono sub) (supports_iff_supp.mpr part) ok.prod
  exact (Finset.disjoint_union_left.mpr ⟨dis, ok.gFree⟩).mono_left
    ((fee_tkn_strip _ _).1.trans (tkn_subset_of_supports prod))

private theorem product_tokens {ι : Type u} [DecidableEq ι] {f : ι → Part 𝔸 W Fml}
    {s : Finset ι} {w : Part 𝔸 W Fml} {P : Finset 𝔸} (h : BigJoin f s w)
    (slots : ∀ i ∈ s, Disjoint (tkn (f i)) P) : Disjoint (tkn w) P := by
  induction h with
  | empty => rw [tkn_emp]; exact Finset.disjoint_empty_left _
  | insert _ _ join ih =>
    rw [tkn_join join, Finset.disjoint_union_left]
    exact ⟨slots _ (Finset.mem_insert_self ..), ih fun i hi => slots i (Finset.mem_insert_of_mem hi)⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
-- Lock and thread entries keep their parts. The returned part is installed
-- as a running part. The only new visible token can be at the collected ID.
private theorem resumed_tokens {P : Finset 𝔸} {z : Z} {whole publicPart w : Part 𝔸 W Fml}
    {v : Tree (thrSigF 𝔸 Fml S).R Y}
    (fit : FitsAt sem σ g whole) (old : Disjoint (tkn whole) P) (out : σ.out.val t = some (z, p))
    (id : t ∉ P) (shown : Disjoint (tkn publicPart) P)
    (h : FitsAt sem (Cfg.one σ.toTbl t v p tk) publicPart w) : Disjoint (tkn w) P := by
  have slot : ∀ i ∈ σ.slots, Disjoint (tkn (σ.part g i)) P :=
    fun _ hi => old.mono_left (tkn_mono (sub_of_slot fit.prod hi))
  let τ := Cfg.one σ.toTbl t v p tk
  apply product_tokens h.prod
  intro i hi
  change i ∈ τ.slots at hi
  change Disjoint (tkn (τ.part publicPart i)) P
  cases i with
  | thr b =>
    have hb : b = t := Finset.mem_singleton.mp (Cfg.thr_mem_slots.mp hi)
    subst b
    have hout := slot (.out t) (Cfg.out_mem_slots.mpr (FMap.mem_dom_iff.mpr ⟨_, out⟩))
    rw [Cfg.part_out_of out] at hout
    have hval : τ.pool.val t = some (v, p) := FMap.val_single_self _ _
    rw [Cfg.part_thr_of hval]
    exact hout
  | tok b =>
    obtain ⟨φ, hb⟩ := FMap.mem_dom_iff.mp (Cfg.tok_mem_slots.mp hi)
    have eq : b = t := by
      by_contra ne
      change (tokOne t tk).val b = some φ at hb
      rw [tokOne_val_of_ne ne] at hb
      cases hb
    rw [Cfg.part_tok_of hb, eq]
    exact (Finset.disjoint_singleton_left.mpr id).mono_left (tkn_runTok _ _)
  | lock b => exact slot (.lock b) ((Cfg.lock_mem_slots (σ := σ)).mpr ((Cfg.lock_mem_slots (σ := τ)).mp hi))
  | ent b => exact slot (.ent b) ((Cfg.ent_mem_slots (σ := σ)).mpr ((Cfg.ent_mem_slots (σ := τ)).mp hi))
  | out b => exact (Finset.notMem_empty _ (Cfg.out_mem_slots.mp hi)).elim
  | rest =>
    change Disjoint (tkn (emp : Part 𝔸 W Fml)) P
    rw [tkn_emp]
    exact Finset.disjoint_empty_left _
  | env => exact shown

theorem collected_of_ids {Z₁ : Type u} {η : Cfg 𝔸 S W Fml Z₁}
    {K D₁ B N : Finset 𝔸} {bs : List (𝔸 × 𝔸)} {fz : Z₁ → Y} {z : Z}
    {u : Tree (thrSigF 𝔸 Fml S).R Y} {σ' : Cfg 𝔸 S W Fml Z} {whole : Part 𝔸 W Fml}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {o' : LibSt 𝔸 S W Fml Y E.Q}
    (named : E.Named G) (ok : LibOk E G o')
    (pre : PreStart M sem E G R F D σ g o sn) (apart : Apart σ o) (fit : FitsAt sem σ g whole)
    (cont : LzThr M sem (SSA.SC.Pool.Env.liberal M sem E F) G R
      (LzSt.start S Y g o sn) B N (.cont t z p tk) x)
    (mv : Move sem σ g (.cont t z p tk) σ' (LzSt.shown x))
    (ids : η.pool.dom ⊆ σ'.pool.dom)
    (rel : LzBackT M sem E F fz bs ⟨∅⟩ D₁ η (LzSt.shown x) x K (Cfg.one σ'.toTbl t u p tk) o')
    (known : Known (SSA.SC.Pool.Env.liberal M sem E F) K (Cfg.one σ'.toTbl t u p tk) o') :
    let L := SSA.SC.Pool.Env.liberal M sem E F
    Start L K σ'.toTbl t p tk o' ∧ o'.free ⊆ K ∧
    t ∉ o'.pool.pool.dom ∪ o'.pool.out.dom ∪ o'.priv ∧ Disjoint (tkn (L.part o')) o'.free ∧
    ∀ v : Tree (thrSigF 𝔸 Fml S).R Y, Fits sem (Cfg.one σ'.toTbl t v p tk) (L.part o') ∧
      ∀ w, FitsAt sem (Cfg.one σ'.toTbl t v p tk) (L.part o') w → Disjoint (tkn w) o'.priv := by
  intro L
  obtain ⟨-, _, _, _, env, _⟩ := LzThr.cont_start cont
  obtain ⟨_, -, -, -, -, lib, -, -, fits⟩ := rel
  rw [env] at lib
  have priv : o'.priv = o.priv := lib.priv.trans (Finset.union_empty _)
  have pending : σ.out.val t = some (z, p) ∧ σ'.toTbl = σ.toTbl := by
    cases mv with
    | cont out _ _ => exact ⟨out, rfl⟩
  have out := FMap.mem_dom_iff.mpr ⟨_, pending.1⟩
  have clear := Finset.disjoint_left.mp apart (Finset.mem_union_right _ out)
  simp only [Finset.mem_union, not_or] at clear
  have notPool : t ∉ o'.pool.pool.dom := by
    apply FMap.not_mem_dom_iff.mpr
    have off : t ∉ η.pool.dom := by
      rw [mv.pool_eq] at ids
      exact fun ht => Finset.disjoint_left.mp pre.outThr out (ids ht)
    rw [lib.pool, FMap.val_eq_none clear.1.1, FMap.val_eq_none off]
    rfl
  refine ⟨known.start, (LibSt.supports_iff.mp known.state).2.2.2.1, ?_, shown_tokens named ok, ?_⟩
  · rw [lib.out, priv]
    exact fun h => (Finset.mem_union.mp h).elim
      (fun ho => (Finset.mem_union.mp ho).elim notPool clear.1.2) clear.2
  intro v
  refine ⟨fits_one_iff.mp fits, fun w h => ?_⟩
  rw [pending.2] at h
  exact resumed_tokens fit (priv.symm ▸ pre.oldTok whole fit) pending.1
    (priv.symm ▸ clear.2) (fee_tkn_strip _ _).2 h

theorem collected {K D₁ B N : Finset 𝔸} {bs : List (𝔸 × 𝔸)} {fz : Z → Y} {z : Z}
    {u : Tree (thrSigF 𝔸 Fml S).R Y} {σ' : Cfg 𝔸 S W Fml Z} {whole : Part 𝔸 W Fml}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {o' : LibSt 𝔸 S W Fml Y E.Q}
    (named : E.Named G) (ok : LibOk E G o')
    (pre : PreStart M sem E G R F D σ g o sn) (apart : Apart σ o) (fit : FitsAt sem σ g whole)
    (cont : LzThr M sem (SSA.SC.Pool.Env.liberal M sem E F) G R
      (LzSt.start S Y g o sn) B N (.cont t z p tk) x)
    (mv : Move sem σ g (.cont t z p tk) σ' (LzSt.shown x))
    (rel : LzBackT M sem E F fz bs ⟨∅⟩ D₁ σ' (LzSt.shown x) x K (Cfg.one σ'.toTbl t u p tk) o')
    (known : Known (SSA.SC.Pool.Env.liberal M sem E F) K (Cfg.one σ'.toTbl t u p tk) o') :
    let L := SSA.SC.Pool.Env.liberal M sem E F
    Start L K σ'.toTbl t p tk o' ∧ o'.free ⊆ K ∧
    t ∉ o'.pool.pool.dom ∪ o'.pool.out.dom ∪ o'.priv ∧ Disjoint (tkn (L.part o')) o'.free ∧
    ∀ v : Tree (thrSigF 𝔸 Fml S).R Y, Fits sem (Cfg.one σ'.toTbl t v p tk) (L.part o') ∧
      ∀ w, FitsAt sem (Cfg.one σ'.toTbl t v p tk) (L.part o') w → Disjoint (tkn w) o'.priv :=
  collected_of_ids named ok pre apart fit cont mv subset_rfl rel known

end Proofs
end SSA.Pool.StageLink
