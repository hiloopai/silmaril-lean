module

public import Silmaril.SSA.StageSelfLock.Defs
public import Silmaril.SSA.Krishnaswami76b54c82.Std.StageHyp.Thms
public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolStuckLaw.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolUnbridgeNode.Thms
public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyFwdContLem.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolValidNode.Thms

/-! Fractions, body validity, machine hypotheses and name support.

Independent proof work on Neel Krishnaswami’s SSA-v2.
See `docs/ssa/ssa-v2/comparisons/stage-self-lock.md` and `NOTICES/KrishnaswamiSSA`. -/

public section
noncomputable section

namespace SSA.StageSelfLock.Proofs
open Nom Pool SepAlg V76b54c82.SC.Pool
open scoped Pointwise ProdAlg
open V2a3fbcd1.SC.Pool (LzSt)
open Ve2a996fe.SC.Pool.LzSt (shown)
open V35c1ddb8.SC.Pool (Proph)
open Vc314fd3e.SC.Pool (RoundPool)
open SC.Pool (LibSt)

attribute [local instance] partSA

theorem pr (n : ℕ) : Precise sem n :=
  fun _ _ _ ha hb _ _ => ha.trans hb.symm

theorem eqv (π : FinPerm ℕ) (n : ℕ) (p : P) (hp : p ∈ sem n) : π • p ∈ sem (π • n) := by
  change p = _ at hp
  change π • p = _
  rw [hp, smul_cell]
  rfl

theorem named : TokNamed sem := by
  intro n p hp
  apply supp_subset
  intro π hπ
  have hn : π • n = n := supp_supports (𝔸 := ℕ) n π hπ
  have he := eqv π n p hp
  rw [hn] at he
  exact congrArg Prod.snd (he.trans hp.symm)

theorem same : SC.Pool.TokSame sem := fun _ _ _ ha hb => congrArg _ (ha.trans hb.symm)

theorem qq (b : Bool) : Join (qr false) (qr b) (half b) := by
  apply join_cell
  exact ⟨rfl, rfl, by show (1 / 2 : ℚ) = 1 / 4 + 1 / 4; norm_num,
    fun h => Bool.noConfusion h.1, by cases b <;> rfl⟩

theorem hh : Join (half true) (half false) (allC true) := join_cell (cjoin_half 0)

theorem qh : Join (qr false) (half false) after := by
  apply join_cell
  exact ⟨rfl, rfl, by show (3 / 4 : ℚ) = 1 / 4 + 1 / 2; norm_num,
    fun h => Bool.noConfusion h.1, rfl⟩

theorem qa (b : Bool) : Join after (qr b) (allC b) := by
  apply join_cell
  exact ⟨rfl, rfl, by show (1 : ℚ) = 3 / 4 + 1 / 4; norm_num,
    fun h => Bool.noConfusion h.1, by cases b <;> rfl⟩

theorem go_next : Tree.go body nextZ = releasing := by
  change Tree.dagger body (.inr ()) = _
  rw [Tree.dagger_fix]
  simp [body, releaseN, releasing, Tree.bind_node, Tree.ret_bind]

theorem retZ (z : Z) : Supports (↑D : Set ℕ) (Tree.ret z : T Z) := by
  intro π _
  rw [Tree.smul_ret]
  rcases z with _ | (_ | _) <;> rfl

theorem sb (a : A) : Supports (↑D : Set ℕ) (body a) := by
  cases a
  · exact retZ _
  · exact supports_releaseN (by simp [D]) (retZ _)

theorem su : Supports (↑D : Set ℕ) releasing :=
  supports_releaseN (by simp [D]) (by intro π _; rw [Tree.smul_ret])

theorem fs : FunSupports (↑D : Set ℕ) body := by
  intro π hπ a
  have : π • a = a := by cases a <;> rfl
  rw [this, sb a π hπ]

theorem se (n : ℕ) (h : n ∈ D) : supp (𝔸 := ℕ) n ⊆ D :=
  supp_subset (fun _ hπ => hπ n h)

theorem sh (b : Bool) : Supports (↑D : Set ℕ) (half b) :=
  supports_cell (by simp [D]) (se 0 (by simp [D]))

theorem pe : Vc314fd3e.SC.Pool.PEHyp M sem Heap.dom := by
  have h := V76b54c82.SC.Std.pEHyp_std (𝔸 := ℕ)
  exact ⟨h.w1, h.loc, h.pers, h.equiv, h.noInv, eqv, h.valSwap, h.ownApart, h.ownSupp⟩

theorem go_first : Tree.go body (.inr startA) = releasing := by
  change Tree.dagger body startA = _
  rw [Tree.dagger_fix]
  exact (Tree.ret_bind nextZ (Tree.go body)).trans go_next

theorem fgo : FunSupports (↑D : Set ℕ) (Tree.go body) := by
  intro π hπ z
  symm
  rcases z with ⟨⟩ | (⟨⟩ | ⟨⟩)
  · change (Tree.ret () : T Unit) = π • Tree.ret ()
    rw [Tree.smul_ret]
  · change Tree.go body (.inr startA) = π • Tree.go body (.inr startA)
    rw [go_first, su π hπ]
  · change Tree.go body nextZ = π • Tree.go body nextZ
    rw [go_next, su π hπ]

theorem en : E.Named D := Pool.Env.still_named (supp_subset (sh false))

theorem fh : FwdHyp M sem E Heap.dom D Rs F τ (Tree.go body) Jr where
  back := ⟨pe.w1, pe.pers, pe.loc, pe.noInv, pe.equiv, eqv, pe.valSwap,
    V76b54c82.SC.Std.dom_ownEq, pe.ownSupp,
    fun _ _ _ => V76b54c82.SC.Std.dom_ownSub, fun _ _ _ => V76b54c82.SC.Std.dom_ownJoin,
    V76b54c82.SC.Std.mt_ownAct, named, same, en⟩
  tight := fun _ _ _ _ _ _ h => h.elim
  fEq := fun _ _ _ h => h
  tEq := by intro π _ z; cases z <;> rfl
  dEq := fun π hπ z => (fgo π hπ z).symm
  jEq := by
    intro π hπ z p hj
    rcases z with _ | a
    · exact trivial
    · change p = half true at hj
      change π • p = half true
      rw [hj, sh true π hπ]
  res := by
    intro z p π _ hπ
    have hd : ∀ a ∈ D, π a = a :=
      fun a ha => hπ a (Finset.mem_union_left _ (Finset.mem_union_left _ ha))
    change π • Tree.go body z = Tree.go body (τ z)
    rw [fgo π hd z]
    rcases z with _ | (_ | _) <;> rfl

theorem vn (a : A) :
    ValidRuns M sem (fun K => sumPost Set.univ (J K)) (fun _ => ∅) D (body a) (half true) := by
  cases a with
  | inl _ => exact ValidRuns.ret (retZ _) (fun _ _ => rfl)
  | inr u =>
    exact ValidRuns.release pe.w1 pe.pers pe.equiv pe.noInv eqv
      (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (sb (.inr u))
      (cl := quarter true 0) rfl (pr 0) (qq true) (pR := qr false) rfl (join_emp _)
      (fun _ _ => ValidRuns.ret (retZ _) (fun _ _ => trivial))

theorem uh : UnifHypR M sem J J D body body id := by
  have h : ∀ K a p, D ⊆ K → Supports (↑K : Set ℕ) (Tree.ret a : T A) →
      (a, p) ∈ J K → ValidRuns M sem (fun k => sumPost Set.univ (J k)) (fun _ => ∅) K (body a) p := by
    intro K a p hd _ hp
    change p = half true at hp
    rw [hp]
    exact (vn a).mono hd
  exact ⟨pe.w1, pe.pers, pe.equiv, pe.noInv, eqv, fun _ _ _ _ h => h, fun _ _ _ _ h => h,
    fs, fs, fun _ _ _ => rfl, h, h, fun _ _ _ h => h⟩

theorem refineBody (K : Finset ℕ) (a : A) (p : P) (hs : D ⊆ K)
    (ha : Supports (↑K : Set ℕ) (Tree.ret a : T A)) (hp : (a, p) ∈ J K) :
    LeRet M sem K ((body a).bind (Tree.rmap id)) (body (id a)) p := by
  have hm : (Tree.rmap id : Z → T Z) = Tree.ret := by funext z; cases z <;> rfl
  rw [hm, Tree.bind_ret]
  exact LeR.refl ((uh.hc K a p hs ha hp).conseq (fun _ _ _ => trivial) (fun _ _ h => h))

theorem libN : Lib.Named D :=
  SC.Pool.Env.Named.liberal pe.w1 pe.pers pe.equiv pe.noInv eqv en fh.fEq

theorem lN : L.Named D :=
  Ve2a996fe.SC.Pool.Env.Named.lazy pe.w1 pe.pers pe.equiv pe.noInv eqv
    (fun π hd z _ _ eq => (congrArg (π • ·) eq).trans (fgo π hd z)) libN (fun _ _ _ h => h) (fun _ _ _ => rfl)

theorem rN : R.Named D :=
  Pool.Env.Named.resume pe.w1 pe.pers pe.equiv pe.noInv eqv fgo (fun _ h => h) libN (fun _ _ _ h => h)

theorem a0 : 0 ∈ D := by simp [D]

theorem a1 : 1 ∈ D := by simp [D]

theorem sq (b : Bool) : Supports (↑D : Set ℕ) (qr b) := supports_cell a0 (se 0 a0)

theorem sa : Supports (↑D : Set ℕ) after := supports_cell a0 (se 0 a0)

theorem sc (b : Bool) : Supports (↑D : Set ℕ) (allC b) := supports_cell a0 (se 0 a0)

theorem hp0 : Supports (↑D : Set ℕ) (emp : P) := fun π _ => NomSepAlg.smul_emp π

theorem sHeld {B : Finset ℕ} (h : 0 ∈ B) : Supports (↑B : Set ℕ) held :=
  Tbl.supports_iff.mpr ⟨FMap.supports_single h (supports_pair (fun _ hπ => hπ 0 h)
    (fun _ _ => rfl)), FMap.supports_empty⟩

theorem sFree : Supports (↑D : Set ℕ) freed :=
  Tbl.supports_iff.mpr ⟨FMap.supports_single a0 (supports_pair (fun _ hπ => hπ 0 a0)
    (fun π hπ => congrArg LockE.free (sq false π hπ))), FMap.supports_empty⟩

theorem sNil : Supports (↑D : Set ℕ) (Tbl.nil : Tb) :=
  Tbl.supports_iff.mpr ⟨FMap.supports_empty, FMap.supports_empty⟩

theorem sNone {Y : Type} [Nominal ℕ Y] {tb : Tb} (ht : Supports (↑D : Set ℕ) tb) :
    Supports (↑D : Set ℕ) (noneC tb : C Y) :=
  Cfg.supports_iff.mpr ⟨ht, FMap.supports_empty, FMap.supports_empty, hp0, FMap.supports_empty⟩

theorem sOne {Y : Type} [Nominal ℕ Y] {tb : Tb} (ht : Supports (↑D : Set ℕ) tb)
    {c : T Y} (hc : Supports (↑D : Set ℕ) c) {p : P} (hp : Supports (↑D : Set ℕ) p) :
    Supports (↑D : Set ℕ) (Cfg.one tb 1 c p none) :=
  Cfg.supports_iff.mpr ⟨ht, FMap.supports_single a1 (supports_pair hc hp),
    FMap.supports_empty, hp0, FMap.supports_empty⟩

theorem s0 : Supports (↑D : Set ℕ) σ0 := sOne (sHeld a0) (sb _) (sh true)

theorem s1 : Supports (↑D : Set ℕ) σ1 :=
  Cfg.supports_iff.mpr ⟨sHeld a0, FMap.supports_empty,
    FMap.supports_single a1 (supports_pair (fun _ _ => rfl) (sh true)), hp0, FMap.supports_empty⟩

theorem s2 : Supports (↑D : Set ℕ) σ2 := sNone (sHeld a0)

theorem slive : Supports (↑D : Set ℕ) live := sOne sNil su (sh true)

theorem sdone : Supports (↑D : Set ℕ) (done Tbl.nil) :=
  sOne sNil (by intro π _; rw [Tree.smul_ret]) (sq false)

theorem slib : Supports (↑D : Set ℕ) lib :=
  LibSt.supports_iff.mpr ⟨sNone sNil, sh false, fun _ _ => rfl, Finset.empty_subset _, Finset.empty_subset _⟩

theorem sx {p : C Unit} {g : P} (h : Supports (↑D : Set ℕ) p) (hg : Supports (↑D : Set ℕ) g) :
    Supports (↑D : Set ℕ) (clean p g) :=
  LzSt.supports_iff.mpr ⟨h, hg, slib, Finset.empty_subset _, Finset.empty_subset _,
    fun _ h' => (List.not_mem_nil h').elim, fun _ h' => h', hp0⟩

theorem sx0 : Supports (↑D : Set ℕ) x0 := sx (sNone sNil) (sh false)

theorem sx1 : Supports (↑D : Set ℕ) x1 := sx slive (sc true)

theorem sq0 : Supports (↑D : Set ℕ) q0 := supports_pair (sNone sNil) (supports_pair (sh false) slib)

theorem sq1 : Supports (↑D : Set ℕ) q1 := supports_pair slive (supports_pair (sc true) slib)

theorem sq2 : Supports (↑D : Set ℕ) q2 := supports_pair sdone (supports_pair sa slib)

theorem lazyKnown {σ : C Z} {x : X} (hσ : Supports (↑D : Set ℕ) σ) (hx : Supports (↑D : Set ℕ) x) :
    Known L D σ (Sum.inl x) :=
  ⟨lN, hσ, fun π hπ => congrArg Sum.inl (hx π hπ)⟩

theorem shown0 : shown x0 = half false := Ve2a996fe.SC.Pool.LzSt.shown_of_empty rfl rfl

theorem shown1 : shown x1 = allC true := Ve2a996fe.SC.Pool.LzSt.shown_of_empty rfl rfl

theorem seenFull (b : Bool) : D ∪ ∅ ∪ supp (𝔸 := ℕ) (allC b).1 = D := by
  change D ∪ ∅ ∪ supp (𝔸 := ℕ) (emp : W) = _
  rw [NomSepAlg.supp_emp, Finset.union_empty, Finset.union_empty]

theorem idZ : τ = id := by funext z; cases z <;> rfl

theorem roundId (σ : C Z) : RoundPool τ σ σ := by
  rw [idZ]
  refine ⟨?_, ?_, rfl, rfl⟩
  · intro t
    cases σ.pool.val t with
    | none => rfl
    | some e =>
      change some e = some (Tree.bind e.1 Tree.ret, e.2)
      rw [Tree.bind_ret]
  · intro t
    cases σ.out.val t <;> rfl

theorem proph (p : C Unit) (g : P) : Proph [] (clean p g) := by
  constructor <;> simp

end SSA.StageSelfLock.Proofs
