module

public import Silmaril.SSA.StageOccupied.Defs
import Silmaril.SSA.StageOccupied.Table.Thms
import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdThrAcqB.Thms
import Silmaril.SSA.StageOccupied.Quiet.Thms
import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdThrBase.Thms
import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdThrFork.Thms
import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdThrNew.Thms
import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdThrStop.Thms
import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdThrDetach.Thms
import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdThrDesA.Thms
import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdThrRelB.Thms
import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdThrJoinB.Thms

/-! Independent extension of Neel Krishnaswami’s split move cases. -/

public section

universe u

namespace SSA.Pool.StageOccupied.Proofs

open Nom SepAlg
open SSA.Vf590ad4c.SC.Pool (FwdAtW FwdAt FwdMoveTo)
open SSA.Vc314fd3e.SC.Pool (FwdHyp)
open SSA.SC.Pool (LibSt)
open SSA.Ve2a996fe.SC.Pool hiding FwdAt FwdMoveTo
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {fz : Z → Y} {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
  {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
  {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
  {D B N : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml Zr} {q q' : (Env.goOn M sem E F d).Q}
  {lb : MvLbl 𝔸 W Fml Zr} {z : Part 𝔸 W Fml}
  {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q} {acc : Bool}

open SSA.Vf590ad4c.SC.Pool (FwdThrAtOk fwdThrBaseOk fwdThrForkOk fwdThrNewlockOk fwdThrStopOk
  fwdThrDetachOk fta_priv_ok fty_priv ftr_own_ok ftj_priv)
open SSA.Ve4af7af9.SC.Pool (TakesOut)

/-- At a local target, the split payload guard for the rest is
automatic even in the presence of unmade liberal names. -/
theorem not_outside (h : FwdAtW M sem E own G Rs F τz d θ pre gh x (D, σ, q) l)
    (occ : q.1.pool ≠ FMap.empty) (scope : LocalTarget θ l.2.1 lb)
    (mv : Move sem σ q.2.1 lb σ' q'.2.1) : ¬ TakesOut pre x (θ • lb) := by
  have locked {k v} (entry : σ.lk.val k = some v) (off : l.2.1.lk.val (θ k) = none) :
      ∃ e, (bdPerm pre • x.pool).lk.val (θ k) = some e ∧ θ k ∈ x.priv := by
    obtain ⟨live, priv, fix⟩ := lock h occ entry off
    obtain ⟨a, ha⟩ := FMap.mem_dom_iff.mp live
    refine ⟨bdPerm pre • a, ?_, priv⟩
    change (bdPerm pre • x.pool.lk).val _ = _
    rw [FMap.smul_val, fix, ha]; rfl
  intro take
  cases mv with
  | quiet => exact take
  | cont e _ _ =>
    have no : σ.out = FMap.empty := h.phase.elim (fun idle => (occ idle.1).elim) (·.2.1)
    rw [no] at e
    cases e
  | node act _ =>
    cases act with
    | fork | stop | gone => exact take
    | node _ t =>
      cases t with
      | fork | stop | detach | newlock | release => exact take
      | join a _ r _ entry _ =>
        obtain ⟨live, _, fix⟩ := thread h occ entry (scope.2 a r rfl)
        obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp live
        apply take
        change θ a ∈ (bdPerm pre • x.pool.th).dom
        apply FMap.mem_dom_of_eq_some (b := bdPerm pre • v)
        rw [FMap.smul_val, fix, hv]; rfl
      | acquire k _ r _ _ entry _ _ =>
        obtain ⟨e, has, priv⟩ := locked entry (scope.1 k r (.inl rfl))
        exact (take _ has).1 priv
      | destroy k _ r _ entry _ =>
        obtain ⟨e, has, priv⟩ := locked entry (scope.1 k r (.inr (.inr rfl)))
        exact (take _ has).1 priv

/-- Match any of the nine rest-thread move kinds at a local target. -/
theorem restMove (H : FwdHyp M sem E fz own G Rs F τz d Jr)
    (h : FwdAt M sem E own G Rs F τz d θ pre gh x (D, σ, q) l)
    (occ : q.1.pool ≠ FMap.empty) (scope : LocalTarget θ l.2.1 lb)
    {l₀ : MvLbl 𝔸 W Fml Y} (rel : LRel NoRes lb l₀)
    (work : BsThr M sem (SSA.SC.Pool.Env.liberal M sem E F) q B N l₀ q')
    (mark : acc = true → F q.2.2.env)
    (hf : FitsAt sem σ q.2.1 z) (mv : Move sem σ q.2.1 lb σ' q'.2.1)
    (fit : Fits sem σ' q'.2.1) (fresh : Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1))
    (stop : ∀ a p, lb = .node (.stop a p) → θ a ∈ x.priv)
    (out : q'.1.out = FMap.empty) (stay : q'.1.pool ≠ FMap.empty) :
    FwdMoveTo M sem E own G Rs F τz d θ D acc (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ', q') l := by
  have give : ∀ lz : MvLbl 𝔸 W Fml Z, TakesOut pre x (θ • lb) →
      LRel (fun z z' => z' = τz z) (θ • lb) lz → Disjoint lz.given x.env.free :=
    fun _ ht _ => (not_outside h.toFwdAtW occ scope mv ht).elim
  have no : σ.out = FMap.empty := h.phase.elim (fun idle => (occ idle.1).elim) (·.2.1)
  have good : ∀ s y p, σ.out.val s = some (y, p) → Jr y p := by
    intro s y p e
    rw [no] at e
    cases e
  have after : q'.1.pool ≠ FMap.empty → σ'.out = FMap.empty := by
    intro _
    cases mv with
    | quiet | node => exact no
    | cont e _ _ => rw [no] at e; cases e
  have keep : q.1.pool ≠ FMap.empty → q'.1.pool ≠ FMap.empty := fun _ => stay
  have applyKind : ∀ P, FwdThrAtOk M sem E fz own G Rs F τz d Jr P → P lb →
      FwdMoveTo M sem E own G Rs F τz d θ D acc (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ', q') l :=
    fun _ kind ok => kind H θ pre gh x D σ σ' q q' B N lb l₀ z l acc ok h hf rel work mark
      mv fit fresh give stop good out keep after
  cases rel with
  | cont _ _ _ impossible => exact impossible.elim
  | quiet => exact applyKind _ (fwdThrBaseOk E fz own G Rs F τz d Jr) rfl
  | node lab =>
    cases lab with
    | fork a Q => exact applyKind _ (fwdThrForkOk E fz own G Rs F τz d Jr) ⟨a, Q, rfl⟩
    | newlock k Q r => exact applyKind _ (fwdThrNewlockOk E fz own G Rs F τz d Jr) ⟨k, Q, r, rfl⟩
    | stop a p => exact applyKind _ (fwdThrStopOk E fz own G Rs F τz d Jr) ⟨a, p, rfl⟩
    | detach a => exact applyKind _ (fwdThrDetachOk E fz own G Rs F τz d Jr) ⟨a, rfl⟩
    | join a p =>
      refine ftj_priv E fz own G Rs F τz d Jr H θ pre gh x D σ σ' q q' B N a p z l acc
        ?_ h hf work mark mv fit fresh give stop good out keep after
      cases mv with | node act _ =>
      cases act with | node _ t =>
      cases t with | join _ _ _ _ entry _ =>
      obtain ⟨live, priv, fix⟩ := thread h.toFwdAtW occ entry (scope.2 a p rfl)
      rw [fix]; exact ⟨live, priv⟩
    | acquire k r =>
      refine fta_priv_ok E fz own G Rs F τz d Jr H θ pre gh x D σ σ' q q' B N k r _ z l acc
        ?_ h hf (.node _) work mark mv fit fresh give stop good out keep after
      cases mv with | node act _ =>
      cases act with | node _ t =>
      cases t with | acquire _ _ _ _ _ entry _ _ =>
      obtain ⟨live, priv, _⟩ := lock h.toFwdAtW occ entry (scope.1 k r (.inl rfl))
      exact ⟨live, priv⟩
    | destroy k r =>
      refine fty_priv E fz own G Rs F τz d Jr H θ pre gh x D σ σ' q q' B N k r _ z l acc
        ?_ h hf (.node _) work mark mv fit fresh give stop good out keep after
      cases mv with | node act _ =>
      cases act with | node _ t =>
      cases t with | destroy _ _ _ _ entry _ =>
      exact (lock h.toFwdAtW occ entry (scope.1 k r (.inr (.inr rfl)))).2.1
    | release k r =>
      refine ftr_own_ok E fz own G Rs F τz d Jr H θ pre gh x D σ σ' q q' B N k r _ z l acc
        ?_ h hf (.node _) work mark mv fit fresh stop good out keep after
      cases mv with | node act _ =>
      cases act with | node _ t =>
      cases t with | release _ _ _ _ _ entry _ _ _ =>
      obtain ⟨_, priv, fix⟩ := lock h.toFwdAtW occ entry (scope.1 k r (.inr (.inl rfl)))
      left
      change (bdPerm pre)⁻¹ (θ k) ∈ x.priv
      rwa [fix]

end SSA.Pool.StageOccupied.Proofs
