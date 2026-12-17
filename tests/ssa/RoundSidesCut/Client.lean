module

public import Silmaril.SSA.RoundSidesCut.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolBridge.Thms
import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolValidSeq.Thms

/-! Exercise both independent cut theorems in Neel Krishnaswami's standard
SC model. Root 0 is ready to return throughout the observer's first two
moves. The start has a separate run token and no thread table entry. -/

@[expose] public section

namespace SSA.Pool.RoundSides.Cut.Client

open Nom SepAlg Transfer
open scoped Pointwise ProdAlg

local instance : SepAlg Resource := NomSepAlg.toSepAlg Nat
local instance : SepAlg (Tok Nat Formula) := NomSepAlg.toSepAlg Nat
local instance : SepAlg (FMap Nat (LCell Formula) × FMap Nat (Excl Formula)) := NomSepAlg.toSepAlg Nat

abbrev unitPart := @emp Resource (NomSepAlg.toSepAlg Nat)
abbrev old := ({0} : Finset Nat)
abbrev learnt := old ∪ {2}
abbrev token := runTok (Heap Nat) 0 emptyPost
abbrev both := Transfer.frame emp 0 emptyPost

def word : PoolScripts.Script Nat (Heap Nat) Formula PUnit where
  frame
    | 0 | 1 => unitPart
    | 2 => keyPart
    | _ => both
  line
    | 0 => ⟨∅, ∅, .quiet, some true⟩
    | 1 => ⟨{2}, {2}, .node (.newlock 2 emptyPost unitPart), some true⟩
    | _ => ⟨∅, ∅, .cont 0 .unit unitPart (some emptyPost), some true⟩
  active i := i < 3

abbrev env := word.test old
abbrev locks := (Tbl.nil : Tbl Nat (Heap Nat) Formula).lkIns 2 (emptyPost, .free unitPart)
noncomputable abbrev root (T : Tbl Nat (Heap Nat) Formula) :=
  Cfg.one T 0 (Tree.ret .unit : Code) unitPart (some emptyPost)
noncomputable abbrev out := ((root locks).dropThr 0).putOut 0 .unit unitPart
noncomputable abbrev received := (out.dropOut 0).dropTok 0

noncomputable abbrev pos (D : Finset Nat) (σ : Cfg Nat sig (Heap Nat) Formula PUnit) (i : Nat) :
    State sig env := (D, σ, word.atPos old i)

noncomputable abbrev origin := pos old (root Tbl.nil) 0
noncomputable abbrev here := pos old (root Tbl.nil) 1
noncomputable abbrev locked := pos learnt (root locks) 2
noncomputable abbrev result := pos learnt out 2
noncomputable abbrev finish := pos learnt received 3

private theorem joined : Join keyPart token both :=
  ⟨join_emp _, join_emp _, join_emp _, join_comm (join_emp _)⟩

private theorem no_names : supp (𝔸 := Nat) emptyPost = ∅ := by
  apply Finset.subset_empty.mp
  exact supp_subset fun π _ => Std.Fml.ext (by rfl) rfl

private theorem visible : PoolScripts.Visible word old := by
  have key : supp keyPart = {2} := by
    rw [keyPart, supp_cell, show (LCell.full false emptyPost).fml = emptyPost from rfl, no_names]
    rfl
  have all : supp both = {2} ∪ {0} := by
    rw [part_W1 Heap.w1 _ _ _ joined, key, supp_runTok, no_names]
    rfl
  refine ⟨supports_iff_supp.mpr (by simp [word, unitPart, NomSepAlg.supp_emp]), ?_, ?_, ?_, ?_⟩
  all_goals
    intro i h
    change i < 3 at h
    obtain rfl | rfl | rfl := (show i = 0 ∨ i = 1 ∨ i = 2 by omega)
  all_goals first | exact subset_rfl | apply MvLbl.supports_iff.mpr | apply supports_iff_supp.mpr
  all_goals simp [word, old, PoolScripts.Script.seen, MvLbl.given, Lbl.given, MvLbl.names, Lbl.names,
    key, all, no_names, unitPart, NomSepAlg.supp_emp, Finset.subset_iff]
  tauto

private theorem st : Start env old Tbl.nil 0 unitPart (some emptyPost) (word.atPos old 0) :=
  ⟨visible.named, by decide, Tbl.supports_nil, by simp [unitPart, NomSepAlg.supp_emp],
    by simp [no_names], PoolScripts.supports_at (i := 0) visible.initial⟩

private theorem valid :
    ValidRuns machine Std.Fml.sem (fun _ => {(.unit, unitPart)}) (fun _ => ∅) old
      (Tree.ret .unit : Code) unitPart :=
  ValidRuns.ret (fun π _ => by erw [Tree.smul_ret]) fun _ _ => rfl

private theorem nil_good : (Tbl.nil : Tbl Nat (Heap Nat) Formula).Good Std.Fml.sem := by
  constructor <;> simp [Tbl.nil]

private theorem fit0 : FitsAt Std.Fml.sem (root Tbl.nil) unitPart token := by
  refine ⟨?_, ?_, nil_good, Finset.disjoint_empty_right _⟩
  · have slots : (root Tbl.nil).slots = {.env, .rest, .thr 0, .tok 0} := by
      simp [Cfg.slots, root, Cfg.one, tokOne, Tbl.nil]
      decide
    rw [slots]
    refine .insert (by decide) ?_ (join_comm (join_emp _))
    refine .insert (by decide) ?_ (join_comm (join_emp _))
    refine .insert (by decide) ?_ (join_comm (join_emp _))
    exact .insert (by decide) .empty (join_emp _)
  · constructor <;> simp [root, Cfg.one, Tbl.nil, token, runTok]

private theorem fit1 : FitsAt Std.Fml.sem (root locks) keyPart both := by
  refine ⟨?_, ?_, nil_good.lkIns _ _ (Std.precise _) (fun _ eq => by cases eq; rfl),
    Finset.disjoint_empty_right _⟩
  · have slots : (root locks).slots = {.rest, .lock 2, .thr 0, .env, .tok 0} := by
      simp [Cfg.slots, root, Cfg.one, tokOne, locks, Tbl.nil, Tbl.lkIns]
      decide
    rw [slots]
    refine .insert (by decide) ?_ (join_comm (join_emp _))
    refine .insert (by decide) ?_ (join_comm (join_emp _))
    refine .insert (by decide) ?_ (join_comm (join_emp _))
    refine .insert (by decide) ?_ joined
    exact .insert (by decide) .empty (join_emp _)
  · constructor <;> simp [root, Cfg.one, locks, Tbl.nil, Tbl.lkIns, both, Transfer.frame]
    intro b
    by_cases h : b = 2 <;> simp [keyPart, cell, LockE.isHeld, h]

private theorem fit2 : FitsAt Std.Fml.sem received both both := by
  have slots : received.slots = {.rest, .lock 2, .env} := by
    simp [received, out, Cfg.dropTok, Cfg.dropOut, Cfg.putOut, Cfg.dropThr, Cfg.slots,
      root, Cfg.one, tokOne, locks, Tbl.nil, Tbl.lkIns]
    decide
  refine ⟨?_, fit1.agree, fit1.good,
    by simp [received, Cfg.dropTok, Cfg.dropOut, out, Cfg.putOut, Cfg.dropThr, root, Cfg.one]⟩
  rw [slots]
  refine .insert (by decide) ?_ (join_comm (join_emp _))
  refine .insert (by decide) ?_ (join_comm (join_emp _))
  exact .insert (by decide) .empty (join_emp _)

private theorem literal (i : Nat) (h : i < 3) :
    env.move (word.atPos old i) (word.line i).made (word.line i).learnt (word.line i).label
      true (word.atPos old (i+1)) :=
  PoolScripts.Read.literal (fun _ _ => rfl) h

private theorem cut_reached : (sys machine Std.Fml.sem env).Reach origin here := by
  have k := Tick.observer (E := env) (M := machine) (D := old) fit0 (literal 0 (by decide))
    (.quiet rfl) ⟨_, fit0⟩ (Finset.disjoint_empty_left _)
  have h : supp (𝔸 := Nat) token.1 = ∅ := NomSepAlg.supp_emp
  erw [h, Finset.union_empty, Finset.union_empty] at k
  exact RoundSides.reach_iff.mpr ⟨_, .cons k (.nil _)⟩

noncomputable abbrev allocation : Event Nat (Heap Nat) Formula PUnit := .observer (word.line 1).label

private theorem allocate : Tick machine Std.Fml.sem env here allocation locked := by
  have a : TAct Std.Fml.sem Tbl.nil unitPart (.newlock 2 emptyPost unitPart) locks keyPart :=
    .newlock _ _ _ (Std.precise _) rfl rfl (join_emp _) (join_comm (join_emp _))
  have mv : Move Std.Fml.sem (root Tbl.nil) unitPart (word.line 1).label (root locks) keyPart :=
    .node (.node trivial a) (by simp [Lbl.new])
  have h : supp (𝔸 := Nat) token.1 = ∅ := NomSepAlg.supp_emp
  have k := Tick.observer (E := env) (M := machine) (D := old) fit0 (literal 1 (by decide))
    mv ⟨_, fit1⟩ (by rw [h, Finset.union_empty]; decide)
  erw [h, Finset.union_empty] at k
  exact k

private theorem deposit : Step machine Std.Fml.sem (root locks) keyPart 0 ∅ ∅ out :=
  .ret (FMap.val_single_self _ _)

private theorem returned : Tick machine Std.Fml.sem env locked (.thread 0 ∅) result := by
  have k := Tick.thread (E := env) (q := word.atPos old 2) (D := learnt) fit1 deposit
    (Finset.disjoint_empty_left _)
  have h : supp (𝔸 := Nat) both.1 = ∅ := NomSepAlg.supp_emp
  erw [h, Finset.union_empty, Finset.union_empty] at k
  exact k

private theorem take : Tick machine Std.Fml.sem env result (.observer (word.line 2).label) finish := by
  have run : (sys machine Std.Fml.sem env).Reach here result :=
    RoundSides.reach_iff.mpr ⟨_, .cons allocate (.cons returned (.nil _))⟩
  have kn := Known.reach Heap.w1 (cut_reached.trans run) (st.known valid.sup)
  obtain ⟨z, fit⟩ := deposit.fits ⟨_, fit1⟩
  have bound : supp z.1 ⊆ learnt := Known.supp_whole kn fit
  have mv : Move Std.Fml.sem out keyPart (word.line 2).label received both :=
    .cont (FMap.val_insert_self _ _ _) (join_comm (join_emp token)) joined
  have k := Tick.observer (E := env) (M := machine) (D := learnt) fit (literal 2 (by decide))
    mv ⟨_, fit2⟩ (Finset.disjoint_empty_left _)
  erw [Finset.union_empty, Finset.union_eq_left.mpr bound] at k
  exact k

private theorem allocated : track (Sides.start {0}) [(allocation, locked)] = ⟨{0}, ∅, {2}⟩ := by
  simp only [track, advance]
  unfold MvLbl.made
  simp [word, Lbl.made, Sides.start, Sides.add]

/-- Exact author invariant after a fresh allocation, although the selected
thread was already at a return tree at the cut and still holds key 0. -/
theorem poised :
    here.2.1.pool.val 0 = some (.ret .unit, unitPart) ∧
    0 ∈ SC.Pool.tk (locked.2.1.tokPart 0) ∧
    SC.Pool.Sides env old {0} ∅ {2} locked := by
  have kn := Known.reach Heap.w1 cut_reached (st.known valid.sup)
  have path := Path.cons allocate (.nil _)
  have h := SC.Pool.RoundSides.Cut.symmetric_cut Heap.w1 (SC.Std.tokNamed Nat)
    kn (ids := {0}) subset_rfl path (by simp [Admissible, Guard])
  rw [allocated] at h
  exact ⟨FMap.val_single_self _ _, by change 0 ∈ SC.Pool.tk token; simp [token], h.2.2.2⟩

noncomputable abbrev events : List (Event Nat (Heap Nat) Formula PUnit × State sig env) :=
  [(allocation, locked), (.thread 0 ∅, result), (.observer (word.line 2).label, finish)]

/-- The cut differs from the origin. The suffix includes a selected return,
followed by actual receipt of the root's separate run token. -/
theorem across_return :
    origin ≠ here ∧ (sys machine Std.Fml.sem env).Reach origin here ∧
    Path machine Std.Fml.sem env here events finish ∧
    result.2.1.out.val 0 = some (.unit, unitPart) ∧
    SC.Pool.tk (env.part finish.2.2) = {2, 0} ∧
    Maintained Std.Fml.sem env old false ⟨{0}, ∅, {2}⟩ finish := by
  have path : Path machine Std.Fml.sem env here events finish :=
    .cons allocate (.cons returned (.cons take (.nil _)))
  have h := standard_cut valid subset_rfl st (fun _ => Set.empty_subset _) ⟨_, fit0⟩
    cut_reached (ids := {0}) subset_rfl path
  have n : track (Sides.start {0}) events = ⟨{0}, ∅, {2}⟩ := by
    simp only [track, advance]
    unfold MvLbl.made
    simp [word, Lbl.made, Sides.start, Sides.after, Sides.selected, Sides.add]
  rw [n] at h
  refine ⟨?_, cut_reached, path, FMap.val_insert_self _ _ _, ?_, h⟩
  · intro eq
    exact Nat.zero_ne_one (congrArg (fun s : State sig env => s.2.2.pos) eq)
  · change SC.Pool.tk both = _
    rw [SC.Pool.tk_join joined]
    simp [keyPart, token]

/-- At the live endpoint both sides of the one-way exclusion are nonempty. -/
theorem live_keys :
    0 ∈ keys (locked.2.1.tokPart 0) ∧ Disjoint (keys (locked.2.1.tokPart 0)) {2} := by
  have path := Path.cons allocate (.nil _)
  have h := standard_cut valid subset_rfl st (fun _ => Set.empty_subset _) ⟨_, fit0⟩
    cut_reached (ids := {0}) subset_rfl path
  rw [allocated] at h
  have hit : locked.2.1.pool.val 0 = some (.ret .unit, unitPart) := FMap.val_single_self _ _
  exact ⟨poised.2.1, (selected_keys h.separated (by decide) hit).mono_left Finset.subset_union_right⟩

/-- The longer path really fails the symmetric path condition. -/
theorem selected_return : ¬ Admissible Std.Fml.sem true (Sides.start {0}) here events := by
  intro h
  have no := h.2.1 rfl (by decide)
  exact no (FMap.mem_dom_of_eq_some across_return.2.2.2.1)

end SSA.Pool.RoundSides.Cut.Client
