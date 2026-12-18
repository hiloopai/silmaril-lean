module

public import Silmaril.SSA.StageReader.Stage.Thms

/-! Independent proofs for Neel Krishnaswami's loop stage. -/

public section

universe u

namespace SSA.Pool.StageReader

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.SC.Pool (LibSt)
open SSA.Ve4af7af9.SC.Pool (LibJoinF)
open StageLink (Rs)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml A A' Y : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {o : LibSt 𝔸 S W Fml Y E.Q} {D G sn : Finset 𝔸} {g p : Part 𝔸 W Fml} {t : 𝔸} {tk : Option Fml}
  {a' : A'} {T : Tbl 𝔸 W Fml} {π : FinPerm 𝔸} {m : Cfg 𝔸 S W Fml Y}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {b : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
  {J₀ : Set (A × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {own : W → Finset 𝔸}
  {s : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}

namespace Proofs

private theorem supported_batch {U : Finset 𝔸}
    (h : Supports (↑U : Set 𝔸) (Cfg.one T t (b a') p tk))
    (hb : FunSupports (↑U : Set 𝔸) b) (n : ℕ) :
    Supports (↑U : Set 𝔸) (Cfg.one T t (Tree.rounds b (n + 1) a') p tk) := by
  obtain ⟨tbl, pool, out, rest, tok⟩ := Cfg.supports_iff.mp h
  have mem : t ∈ U := FMap.dom_subset_of_supports pool (Finset.mem_singleton_self t)
  have pair := FMap.supports_val pool (FMap.val_single_self t (b a', p))
  have first : Supports (↑U : Set 𝔸) (b a') := fun π hπ => congrArg Prod.fst (pair π hπ)
  have run : Supports (↑U : Set 𝔸) (Tree.rounds b (n + 1) a') :=
    (Tree.supports_bind first (funSupports_round (funSupports_rounds hb n))).mono
      (Set.union_subset subset_rfl subset_rfl)
  refine Cfg.supports_iff.mpr ⟨tbl, ?_, out, rest, tok⟩
  intro π hπ
  have part : π • p = p := congrArg Prod.snd (pair π hπ)
  change π • FMap.single t _ = FMap.single t _
  rw [FMap.smul_single, hπ t mem, Prod.smul_mk, run π hπ, part]

theorem pre_rounds {R : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {n : ℕ} (pos : 0 < n)
    (pre : PreStart M sem E G R F D (Cfg.one T t (b a') p tk) g o sn)
    (hb : FunSupports (↑G : Set 𝔸) b) :
    PreStart M sem E G R F D (Cfg.one T t (Tree.rounds b n a') p tk) g o sn := by
  cases n with
  | zero => exact (Nat.lt_irrefl 0 pos).elim
  | succ n =>
    have gd := pre.seen.2.1.trans pre.seen.1
    have known := supported_batch pre.known.pool (hb.mono (Finset.coe_subset.mpr gd)) n
    obtain ⟨U, hs, off⟩ := pre.conf
    have confined := supported_batch (U := U ∪ G) (hs.mono (Finset.coe_subset.mpr Finset.subset_union_left))
      (hb.mono (Finset.coe_subset.mpr Finset.subset_union_right)) n
    exact { pre with
      known := ⟨pre.known.env, known, pre.known.state⟩
      conf := ⟨U ∪ G, confined, Finset.disjoint_union_left.mpr ⟨off, pre.gFree⟩⟩
      oldTok := fun _ h => pre.oldTok _ (fitsAt_one_cast h) }

theorem resumed_one {Z : Type u} {body : Tree (thrSigF 𝔸 Fml S).R Z}
    {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {loop : Tree (thrSigF 𝔸 Fml S).R Y}
    (eq : Tree.bind body d = loop)
    (join : LibJoinF M sem E G π (D, Cfg.one T t loop p tk, o) s m) (sn : Finset 𝔸) :
    let g := (SSA.SC.Pool.Env.liberal M sem E (fun _ => False)).part o
    Resumed M sem E G d (D, Cfg.one T t body p tk, ((LzSt.start S Y g o sn).pool, g, o)) s := by
  intro g
  let v := Cfg.one T t loop p tk
  let idle := (LzSt.start S Y g o sn).pool
  have read : PRel (Cont d) NoRes (Cfg.one T t body p tk) v :=
    ⟨rfl, rfl, MRel.single t ⟨eq.symm, rfl⟩, MRel.empty, rfl⟩
  have sp : Split v v idle :=
    ⟨rfl, rfl, Mix.empty_right _, Mix.empty_right _, (fun _ h => by
      change _ ∈ (∅ : Finset 𝔸) ∪ ∅ at h
      simp only [Finset.union_empty, Finset.notMem_empty] at h), fun _ _ => rfl,
      Mix.empty_right _, join_emp _⟩
  have prod : BigJoin (idle.part g) idle.slots g := by
    have slots : idle.slots = {Slot.rest, Slot.env} := by
      dsimp only [idle, LzSt.start, Cfg.slots, Tbl.nil]
      simp only [FMap.dom_empty, Finset.image_empty, Finset.union_empty, Finset.insert_empty]
    rw [slots]
    exact .insert (by simp) (BigJoin.singleton _ _) (join_comm (join_emp _))
  have ids := Cfg.ids_subset join.base.base.knownS.pool
  refine ⟨π, _, m, ?_, join⟩
  exact BRel.of_cont read (JRel.mk sp prod join.base.base.fitS subset_rfl
    (Finset.union_subset (Finset.empty_subset _) (Finset.empty_subset _))) ids

theorem stage_rounds
    (unif : UnifHypR M sem (Machine.namesPost J₀) J' sd c b τ)
    (sdG : sd ⊆ G) (hJ : Supports (↑G : Set 𝔸) J₀)
    (back : BackHyp M sem E (id : Y → Y) own G)
    (ha : Supports (↑D : Set 𝔸) a') (mem : (a', p) ∈ J' D)
    (join : LibJoinF M sem E G π (D, Cfg.one T t (Tree.dagger b a') p tk, o) s m)
    {n : ℕ} (pos : 0 < n) :
    let R := Rs G (Machine.namesPost J₀) c τ
    let g := (SSA.SC.Pool.Env.liberal M sem E (fun _ => False)).part o
    let H := Env.lazyOf M sem E G R (fun _ => False)
    PreStart M sem E G R (fun _ => False) D (Cfg.one T t (b a') p tk) g o sn →
    Infs M sem (H.gate fun _ => False) D (Cfg.one T t (Tree.rounds b n a') p tk)
      (.inl (LzSt.start S Y g o sn), false) →
    (sys M sem E).Inf s ∨ AfterMark M sem E own J₀ J' sd G c b τ D t s := by
  intro R g H pre inf
  have ready := pre_rounds pos pre (unif.hcs'.mono (Finset.coe_subset.mpr sdG))
  have free := PreStart.free_of_part back.named ready rfl
  have sub := sdG.trans (pre.seen.2.1.trans pre.seen.1)
  have typed := ValidRuns.rounds unif.hW unif.hM unif.hE unif.hI unif.hsem
    unif.hJ' unif.hcs' unif.hc' n sub (Tree.supports_ret_iff.mpr ha) mem
  have shown : H.part (.inl (LzSt.start S Y g o sn)) = g := LzSt.shown_start _ _ _
  obtain ⟨_, fit⟩ := join.base.base.fitS
  have fits : Fits sem (Cfg.one T t (Tree.rounds b n a') p tk) (H.part (.inl (LzSt.start S Y g o sn))) := by
    rw [shown]
    exact ⟨_, fitsAt_one_cast fit⟩
  exact stage unif sdG hJ back ready free (resumed_one (Tree.rounds_go b n a') join sn)
    (typed.valid back.w1 subset_rfl ready.known.start (stopOk_empty tk) fits) inf

end Proofs
end SSA.Pool.StageReader
