module

import Silmaril.SSA.LazyProphecy.Thms
import Silmaril.SSA.RoundNames.CachedName.Thms
import Silmaril.SSA.RoundNames.PayloadSwap.Thms

/-! Independent sequence using Neel Krishnaswami's SC semantics at 2a3fbcd1 and 35c1ddb8
and Silmaril's cached-name example. See NOTICES/KrishnaswamiSSA. -/

namespace SSA.V2a3fbcd1.SC.Pool.Example

open _root_.SSA.Pool Nom SepAlg _root_.SSA.Pool.RoundNames
open _root_.SSA.Pool.RoundNames.Receipt.Cache
open scoped Pointwise ProdAlg
noncomputable section

local instance : SepAlg Resource := NomSepAlg.toSepAlg Nat

abbrev observer : SSA.Pool.Env Nat (Heap Nat) Formula PUnit where
  Q := Resource
  part q := q
  move _ B N _ acc _ := B = ∅ ∧ N = ∅ ∧ acc = true

abbrev E := SSA.SC.Pool.Env.liberal machine Std.Fml.sem observer (fun _ => False)
abbrev liberal (p : Resource) : E.Q := SSA.SC.Pool.LibSt.start sig PUnit p p
abbrev L := Env.lazyOf machine Std.Fml.sem observer ∅ (fun (_ : PUnit) _ _ => False)
abbrev State := LzSt Nat sig (Heap Nat) Formula PUnit E.Q
abbrev GhostState := (Finset Nat × Cfg Nat sig (Heap Nat) Formula PUnit × L.Q) × BkGh Nat
abbrev S := bkSys machine Std.Fml.sem L
abbrev v : Val Nat := .name 4
abbrev label : MvLbl Nat (Heap Nat) Formula PUnit := .node (.join 0 (output v))
abbrev before := stopped v
abbrev after := before.withTbl (before.toTbl.thDel 0)
abbrev names : Finset Nat := {0, 1, 2, 3}
abbrev base : State := LzSt.start sig PUnit frame (liberal frame) names
/-- With overlap, the old list has a pair starting at the very name that is waiting. -/
abbrev pending (overlap : Bool) : State :=
  { base with wait := {5}, seen := insert 5 names, bound := if overlap then [(5, 2)] else [] }
abbrev renamed (overlap : Bool) := (pending overlap).bind 5 4
abbrev saved (overlap : Bool) : State :=
  { renamed overlap with prod := output v, env := liberal (output v), seen := (renamed overlap).seen ∪ label.names }

section

variable (o : Bool)

private theorem baseSupport : Supports (↑names : Set Nat) base := by
  have hf : Supports (↑names : Set Nat) frame := by
    apply supports_iff_supp.mpr
    rw [frame, supp_hdl, PayloadSwap.formula_names]
    decide
  have hp : Supports (↑names : Set Nat) base.pool := Cfg.supports_iff.mpr
    ⟨Tbl.supports_iff.mpr ⟨FMap.supports_empty, FMap.supports_empty⟩, FMap.supports_empty,
      FMap.supports_empty, fun π _ => NomSepAlg.smul_emp π, FMap.supports_empty⟩
  have hq : Supports (↑names : Set Nat) (liberal frame) :=
    SSA.SC.Pool.LibSt.supports_iff.mpr ⟨hp, hf, hf, Finset.empty_subset _, Finset.empty_subset _⟩
  exact LzSt.supports_iff.mpr ⟨hp, hf, hq, Finset.empty_subset _, Finset.empty_subset _,
    by simp [base, LzSt.start], subset_rfl, fun π _ => NomSepAlg.smul_emp π⟩

private theorem binding : LzBd (pending o) label (renamed o) := by
  obtain ⟨_, _, _, _, fit⟩ := publication v
  have stored : PayloadSwap.Holds before.toTbl (.ent 0) result (output v) := rfl
  have hs : supp (output v) = {1, 2, 3, 4} := by
    rw [PayloadSwap.payload_support (PayloadSwap.holds_good fit.good stored), PayloadSwap.formula_names]
    decide
  have h : Supports (↑(insert 5 names) : Set Nat) (pending o) := by
    obtain ⟨a, b, c, _, d, _, _, k⟩ := LzSt.supports_iff.mp
      (baseSupport.mono (Finset.coe_subset.mpr (Finset.subset_insert 5 _)))
    refine LzSt.supports_iff.mpr ⟨a, b, c, by simp, d, ?_, subset_rfl, k⟩
    cases o <;> simp [names]
  apply LzBd.one (by simp) _ ⟨_, h, by decide⟩
  · change Disjoint ({0} ∪ supp (output v)) {5}
    rw [hs]
    decide
  · change 4 ∈ supp (output v)
    rw [hs]
    decide

private theorem rename : (renamed o).pool = base.pool ∧ (renamed o).env = liberal frame ∧
    (renamed o).wait = ∅ ∧ (renamed o).priv = ∅ := by
  have e : FinPerm.swap 5 4 • base = base := baseSupport _ fun a ha =>
    FinPerm.swap_apply_of_ne_of_ne (fun h => by subst a; simp [names] at ha)
      (fun h => by subst a; simp [names] at ha)
  have h₁ := congrArg LzSt.pool e
  have h₂ := congrArg LzSt.env e
  refine ⟨h₁, h₂, ?_, Finset.map_empty _⟩
  rw [show (renamed o) = (pending o).bind 5 4 from rfl, LzSt.bind_wait (E := E) (by simp) (by simp)]
  simp

private theorem product (p : Resource) :
    BigJoin (base.pool.part p) base.pool.slots p := by
  have e : base.pool.slots = {.rest, .env} := by
    simp [base, LzSt.start, Cfg.slots, Tbl.nil]
  rw [e]
  exact BigJoin.insert (by simp) (BigJoin.singleton (base.pool.part p) .env) (join_comm (join_emp p))

private theorem shownStart : (pending o).shown = frame := by
  change SSA.SC.Pool.markHeld (∅ \ ∅) (SSA.SC.Pool.stripTok ∅ frame) = frame
  rw [Finset.sdiff_empty, SSA.SC.Pool.markHeld_empty, SSA.SC.Pool.stripTok_empty]

private theorem shownEnd : (saved o).shown = output v := by
  unfold LzSt.shown
  change SSA.SC.Pool.markHeld ((renamed o).pool.lk.dom \ (renamed o).priv)
    (SSA.SC.Pool.stripTok (renamed o).priv (output v)) = _
  rw [(rename o).1, (rename o).2.2.2, SSA.SC.Pool.stripTok_empty, Finset.sdiff_empty]
  exact SSA.SC.Pool.markHeld_empty _

private theorem take : TAct Std.Fml.sem before.toTbl frame (.join 0 (output v))
    (before.toTbl.thDel 0) (output v) :=
  .join 0 result _ (join_comm (join_emp _)) rfl (join_comm (join_emp _))

private theorem act : Move Std.Fml.sem before frame label after (output v) :=
  .node (.node trivial take) (Finset.disjoint_empty_left _)

private theorem inherit (p q g : Resource) (l : MvLbl Nat (Heap Nat) Formula PUnit)
    (h : MvOk Std.Fml.sem p l q) :
    BsEnv Std.Fml.sem E (base.pool, g, liberal p) ∅ ∅ l true
      (base.pool, q, liberal q) := by
  have free : ∀ k, l = .node k → Disjoint k.new (base.pool.pool.dom ∪ base.pool.out.dom) := by
    intro k _
    change Disjoint k.new (∅ ∪ ∅)
    simp
  have sub : E.move (liberal p) ∅ ∅ l true (liberal q) :=
    .inr ⟨BsEnv.env ⟨rfl, rfl, rfl⟩ free h (product q), rfl, rfl⟩
  have part : ∀ r, E.part (liberal r) = r := fun r => SSA.SC.Pool.stripTok_empty r
  exact BsEnv.env sub free (by rw [part, part]; exact h) (by rw [part]; exact product q)

private theorem permission : L.move (.inl (pending o)) ∅ ∅ label true (.inr (saved o, output v)) := by
  have ok := act.ok
  refine ⟨renamed o, binding o, ?_, ?_⟩
  · have h : BsEnv Std.Fml.sem E ((renamed o).pool, (renamed o).prod, (renamed o).env) ∅ ∅ label true
        ((saved o).pool, (saved o).prod, (saved o).env) := by
      change BsEnv _ E ((renamed o).pool, _, (renamed o).env) ∅ ∅ _ true ((renamed o).pool, _, liberal _)
      rw [(rename o).1, (rename o).2.1]
      exact inherit _ _ _ _ ok
    have hd : Disjoint label.names (renamed o).wait := by
      rw [(rename o).2.2.1]
      exact Finset.disjoint_empty_right _
    refine ⟨.inr (.inr ⟨label, .node _, h, rfl, rfl, rfl, rfl, ?_, rfl⟩), hd, hd⟩
    rw [Finset.union_empty]
  · change MvOk Std.Fml.sem (pending o).shown label (output v)
    rwa [shownStart o]

private theorem quiet : L.move (.inl (saved o)) ∅ ∅ .quiet true (.inl (saved o)) := by
  have ok : MvOk Std.Fml.sem (output v) (.quiet : MvLbl _ _ _ PUnit) (output v) :=
    (Move.quiet (σ := after) rfl).ok
  have h : BsEnv Std.Fml.sem E ((saved o).pool, (saved o).prod, (saved o).env) ∅ ∅ .quiet true
      ((saved o).pool, (saved o).prod, (saved o).env) := by
    change BsEnv _ E ((renamed o).pool, _, liberal _) ∅ ∅ _ true ((renamed o).pool, _, liberal _)
    rw [(rename o).1]
    exact inherit _ _ _ _ ok
  exact ⟨.inr (.inr ⟨.quiet, .quiet, h, rfl, rfl, rfl, rfl,
    by simp [MvLbl.names], rfl⟩), Finset.disjoint_empty_left _, Finset.disjoint_empty_left _⟩

abbrev gh : BkGh Nat := ⟨∅, id⟩

/-- The first move joins thread 0 while binding 5 to 4. The second leaves
the middle state. All subsequent moves are marked and quiet. -/
def path (D : Finset Nat) : Nat → GhostState
  | 0 => ((D, before, .inl (pending o)), gh)
  | 1 => ((D, after, .inr (saved o, output v)), gh)
  | _ + 2 => ((D, after, .inl (saved o)), gh)

/-- In both runs every source outbox is empty. Action safety holds because
the thread has stopped and the external join adds no runnable thread. -/
theorem poolGuards (D : Finset Nat) (i : ℕ) :
    (path o D i).1.2.1.out = FMap.empty ∧ SafeActs machine (path o D i).1.2.1 := by
  have noThread : ∀ t, before.pool.val t = none := by
    intro t
    change ((FMap.single 0 _).erase 0).val t = none
    by_cases eq : t = 0 <;> simp [FMap.erase, FMap.single, eq]
  have safe : SafeActs machine before := by
    intro t _ _ _ _ ht
    rw [noThread] at ht
    cases ht
  rcases i with _ | _ | _ <;> exact ⟨rfl, safe⟩

private theorem execute : ∃ D, ∀ i, S.move (path o D i) (i != 1) (path o D (i + 1)) := by
  obtain ⟨_, _, _, a, ha⟩ := publication v
  obtain ⟨b, hb⟩ := take.fitsAt_env trivial ha
  let D := reserve ∪ supp a.1 ∪ supp b.1
  have start : L.part (.inl (pending o)) = frame := shownStart o
  have stop : L.part (.inl (saved o)) = output v := shownEnd o
  have mid : L.part (.inr (saved o, output v)) = output v := rfl
  have step : ∀ (σ σ' : Cfg Nat sig (Heap Nat) Formula PUnit) (q q' : L.Q)
      (r : Resource) (l : MvLbl Nat (Heap Nat) Formula PUnit) (acc : Bool),
      supp r.1 ⊆ D → FitsAt Std.Fml.sem σ (L.part q) r → L.move q ∅ ∅ l acc q' →
      Move Std.Fml.sem σ (L.part q) l σ' (L.part q') → Fits Std.Fml.sem σ' (L.part q') →
      S.move ((D, σ, q), gh) acc ((D, σ', q'), gh) := by
    intro σ σ' q q' r l acc hr hfit hperm hm hfinal
    have h : (sys machine Std.Fml.sem L).move (D, σ, q) acc (D ∪ ∅ ∪ supp r.1, σ', q') :=
      EMove.mk hfit hperm hm hfinal (Finset.disjoint_empty_left _)
    rw [Finset.union_empty, Finset.union_eq_left.mpr hr] at h
    exact ⟨h, rfl⟩
  refine ⟨D, ?_⟩
  intro i
  match i with
  | 0 =>
    apply step _ _ _ _ a label true (Finset.subset_union_right.trans Finset.subset_union_left)
      (by rw [start]; exact ha) (permission o)
    · rw [start, mid]; exact act
    · exact ⟨_, hb⟩
  | 1 =>
    apply step after after (.inr (saved o, output v)) (.inl (saved o)) b .quiet false
      Finset.subset_union_right hb ⟨rfl, rfl, rfl, rfl, rfl⟩
    · rw [mid, stop]; exact .quiet rfl
    · rw [stop]; exact ⟨_, hb⟩
  | i + 2 =>
    change S.move ((D, after, .inl (saved o)), gh) true ((D, after, .inl (saved o)), gh)
    exact step _ _ _ _ b .quiet true Finset.subset_union_right (by rw [stop]; exact hb) (quiet o)
      (.quiet rfl) (by rw [stop]; exact ⟨_, hb⟩)

end

/-- An infinitely marked sequence with a nonempty stabilized list, including
prophecy before the first binding. The pending state is supplied. -/
theorem predictedJoin :
    ∃ D, (∀ i, S.move (path false D i) (i != 1) (path false D (i + 1))) ∧
      ∀ i, PrAt [(5, 4)] (lzOf (path false D i).1.2.2) := by
  obtain ⟨D, run⟩ := execute false
  have tr : ∀ i, S.tr (path false D i) (path false D (i + 1)) := fun i => .inr ⟨_, run i⟩
  have ha : (lzOf (path false D 0).1.2.2).boundApart := by
    change ∀ b ∈ ([] : List (Nat × Nat)), _
    simp
  obtain ⟨bs, ⟨n, hn⟩, _, hpr⟩ := PrAt.of_sequence tr (fun i => (poolGuards false D i).1) ha
  have e : [(5, 4)] = bs := hn (n + 2) (by omega)
  exact ⟨D, run, e.symm ▸ hpr⟩

/-- Test the strengthened prediction on the same nonempty join. -/
theorem revisedJoin :
    ∃ D, (∀ i, S.move (path false D i) (i != 1) (path false D (i + 1))) ∧
      ∀ i, SSA.V35c1ddb8.SC.Pool.PrAt [(5, 4)] (lzOf (path false D i).1.2.2) := by
  obtain ⟨D, run⟩ := execute false
  have tr : ∀ i, S.tr (path false D i) (path false D (i + 1)) := fun i => .inr ⟨_, run i⟩
  let q := fun i => (path false D i).1.2.2
  have moves := fun i => SSA.V35c1ddb8.SC.Pool.bk_tr_cases (tr i) (poolGuards false D i).1
  have ha : (lzOf (q 0)).boundApart := by
    change ∀ b ∈ ([] : List (Nat × Nat)), _
    simp
  obtain ⟨_, bs, ⟨n, hn⟩, _, hpr⟩ := SSA.V35c1ddb8.SC.Pool.PrAt.of_moves (q := q) moves ha
  have e : [(5, 4)] = bs := hn (n + 2) (by omega)
  exact ⟨D, run, e.symm ▸ hpr⟩

/-- On a constant observer sequence the historical prediction can hold with
overlap. The revised one excludes that history at the first state. -/
theorem constantOverlap :
    PrAt [(5, 2)] (pending true) ∧
      ¬ ∃ bs, SSA.V35c1ddb8.SC.Pool.PrAt bs (pending true) := by
  refine ⟨⟨[], rfl, by simp, by simp, by simp⟩, ?_⟩
  rintro ⟨_, _, _, h⟩
  exact (h.made (5, 2) (by decide)).1 (by decide)

/-- Without initial separation the very same join renames a past pair.
No list has both histories as suffixes, despite fit and empty outboxes. -/
theorem overlappingHistory :
    ∃ D, (∀ i, S.move (path true D i) (i != 1) (path true D (i + 1))) ∧
      (∀ i, (path true D i).1.2.1.out = FMap.empty) ∧
      ¬ ∃ bs, ∀ i, PrAt bs (lzOf (path true D i).1.2.2) := by
  obtain ⟨D, run⟩ := execute true
  refine ⟨D, run, fun i => (poolGuards true D i).1, ?_⟩
  rintro ⟨bs, hp⟩
  obtain ⟨a, ha, _⟩ := hp 0
  obtain ⟨b, hb, _⟩ := hp 1
  change bs = a ++ [(5, 2)] at ha
  change bs = b ++ [(5, 4), (4, 2)] at hb
  have e := congrArg List.reverse (ha.symm.trans hb)
  simp at e

end
end SSA.V2a3fbcd1.SC.Pool.Example
