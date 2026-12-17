module

import Silmaril.SSA.LazyTarget.Thms
import Silmaril.SSA.KrishnaswamiPoolLazyInv.Thread.PoolLazyBackLem.Thms
import Silmaril.SSA.RoundNames.CachedName.Thms
import Silmaril.SSA.RoundNames.PayloadSwap.Thms

/-! Independent test of the initial target of (S6) in Neel Krishnaswami's
standard SC model at 4648594c. See NOTICES/KrishnaswamiSSA. -/

namespace SSA.V4648594c.SC.Pool.Entry.Example

open _root_.SSA.Pool Nom SepAlg _root_.SSA.Pool.RoundNames
open _root_.SSA.Pool.RoundNames.Receipt.Cache
open _root_.SSA.SC.Pool (LibSt stripTok_empty markHeld_empty)
open scoped Pointwise ProdAlg
noncomputable section

local instance : SepAlg Resource := NomSepAlg.toSepAlg Nat

abbrev observer : SSA.Pool.Env Nat (Heap Nat) Formula (Val Nat) where
  Q := Resource
  part q := q
  move _ B N _ acc _ := B = ∅ ∧ N = ∅ ∧ acc = true

abbrev E := SSA.SC.Pool.Env.liberal machine Std.Fml.sem observer (fun _ => False)
abbrev L := Env.lazyOf machine Std.Fml.sem observer ∅ (fun (_ : PUnit) _ _ => True)
abbrev PoolY := Cfg Nat sig (Heap Nat) Formula (Val Nat)
abbrev PoolZ := Cfg Nat sig (Heap Nat) Formula PUnit
abbrev State := LzSt Nat sig (Heap Nat) Formula (Val Nat) E.Q
abbrev GhostState := (Finset Nat × PoolZ × L.Q) × BkGh Nat
abbrev S := bkSys machine Std.Fml.sem L
abbrev blank : PoolY := ⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩
abbrev solo (a w : Nat) : PoolY := (blank.setThr a (.ret (.name w)) emp).putTok a none
abbrev old (p : Resource) : E.Q := ⟨solo 5 5, p, p, ∅, ∅⟩
abbrev v : Val Nat := .name 4
abbrev label : MvLbl Nat (Heap Nat) Formula PUnit := .node (.join 0 (output v))
abbrev reply : MvLbl Nat (Heap Nat) Formula PUnit := .cont 6 PUnit.unit emp none
abbrev names : Finset Nat := {0, 1, 2, 3, 5, 6, 7}
abbrev start : State := SSA.V2a3fbcd1.SC.Pool.LzSt.start sig (Val Nat) frame (old frame) names
abbrev pending (w : Nat) : State :=
  ⟨solo 6 w, frame, old frame, ∅ ∪ {w}, ∅, [], names ∪ {w} ∪ reply.names, emp⟩
abbrev renamed (w : Nat) := (pending w).bind w 4
abbrev saved (w : Nat) : State :=
  { renamed w with prod := output v, env := old (output v), seen := (renamed w).seen ∪ label.names }

/-- Thread 7 is a source peer. Thread 6 has a result, and the finished
thread 0 has left a heap cell in the table. -/
abbrev before := (stopped v).setThr 7 (Tree.ret PUnit.unit) emp
abbrev returned := before.putOut 6 PUnit.unit emp
abbrev after := before.withTbl (before.toTbl.thDel 0)
abbrev fz (_ : PUnit) : Val Nat := .num 7

private theorem product (p : Resource) (a w : Nat) :
    BigJoin ((solo a w).part p) (solo a w).slots p := by
  have slots : blank.slots = {.rest, .env} := by simp [Cfg.slots, Tbl.nil]
  have h : BigJoin (blank.part p) blank.slots p := by
    rw [slots]
    exact BigJoin.insert (by simp) (BigJoin.singleton (blank.part p) .env) (join_comm (join_emp p))
  exact Cfg.bigJoin_resume (o := none) h (by simp) rfl (join_emp _) (join_emp _)

private theorem frameSupport : Supports (↑names : Set Nat) frame := by
  apply supports_iff_supp.mpr
  rw [frame, supp_hdl, PayloadSwap.formula_names]
  decide

private theorem blankSupport : Supports (∅ : Set Nat) blank := Cfg.supports_iff.mpr
  ⟨Tbl.supports_nil, FMap.supports_empty, FMap.supports_empty,
    fun π _ => NomSepAlg.smul_emp π, FMap.supports_empty⟩

private theorem permute (π : FinPerm Nat) (t w : Nat) : π • solo t w = solo (π t) (π w) := by
  rw [solo, Cfg.smul_putTok, Cfg.smul_setThr, blankSupport π (by simp), Tree.smul_ret,
    Val.smul_name, NomSepAlg.smul_emp]
  rfl

private theorem support {A : Finset Nat} {a w : Nat} (ha : a ∈ A) (hw : w ∈ A) :
    Supports (↑A : Set Nat) (solo a w) := fun π e => by rw [permute, e a ha, e w hw]

private theorem oldSupport : Supports (↑names : Set Nat) (old frame) := LibSt.supports_iff.mpr
  ⟨support (by decide) (by decide), frameSupport, frameSupport, Finset.empty_subset _, Finset.empty_subset _⟩

private theorem replyNames : reply.names = {6} := by
  have hu : supp (𝔸 := Nat) PUnit.unit.{1} = ∅ :=
    Finset.subset_empty.mp (supp_subset fun _ _ => Subsingleton.elim _ _)
  simp [MvLbl.names, hu, supp_none, NomSepAlg.supp_emp]

private theorem display (x : State) (hp : x.priv = ∅) (ht : x.pool.toTbl = Tbl.nil) :
    x.shown = x.prod := by
  have he : x.pool.lk = FMap.empty := congrArg Tbl.lk ht
  simp [LzSt.shown, he, hp, markHeld_empty, stripTok_empty]

variable {w : Nat}

private theorem permit (hw : w ∉ names) :
    L.move (.inl start) {w} {w} reply false (.inl (pending w)) := by
  refine ⟨.inl ⟨?_, Bool.noConfusion, Finset.disjoint_empty_right _⟩,
    Finset.disjoint_empty_right _, ?_⟩
  · refine SSA.V2a3fbcd1.SC.Pool.LzThr.resume (u := Tree.ret (Val.name w)) (Finset.notMem_empty _) (Finset.notMem_empty _)
      trivial ?_ ?_
    · intro s _ _
      apply Tree.supports_ret_iff.mpr
      apply supports_iff_supp.mpr
      rw [Val.supp_name]
      simp
    · change BigJoin ((solo 6 w).part (SSA.SC.Pool.stripTok ∅ frame)) (solo 6 w).slots frame
      rw [stripTok_empty]
      exact product frame 6 w
  · change Disjoint reply.names (∅ ∪ {w})
    rw [replyNames]
    have e : 6 ≠ w := fun h => hw (h ▸ (by decide : 6 ∈ names))
    simp [e]

private theorem entry (hw : w ∉ names) : AtEntry (pending w) := by
  have hw' : Disjoint names {w} := by simpa using hw
  have per := permit hw
  have st : SSA.V2a3fbcd1.SC.Pool.LzSt.start sig (Val Nat) (SSA.SC.Pool.stripTok (old frame).priv (old frame).prod)
      (old frame) names = start := by rw [show (old frame).priv = ∅ from rfl, stripTok_empty]
  rw [← st] at per
  exact (Entry.resume per (lib_part_supports oldSupport) hw').2.2.2

private theorem binding (hw : w ∉ names) (he : w ≠ 4) : LzBd (pending w) label (renamed w) := by
  have hs : supp (output v) = {1, 2, 3, 4} := by
    obtain ⟨_, _, _, _, fit⟩ := publication v
    have stored : PayloadSwap.Holds before.toTbl (.ent 0) result (output v) := rfl
    rw [PayloadSwap.payload_support (PayloadSwap.holds_good fit.good stored), PayloadSwap.formula_names]
    decide
  have hd := Finset.coe_subset.mpr (Finset.subset_insert w names)
  have hx : Supports (↑(insert w names) : Set Nat) (pending w) := by
    refine LzSt.supports_iff.mpr ⟨support (by simp [names]) (by simp), frameSupport.mono hd,
      oldSupport.mono hd, by simp, Finset.empty_subset _, by simp, ?_, fun π _ => NomSepAlg.smul_emp π⟩
    change names ∪ {w} ∪ reply.names ⊆ insert w names
    rw [replyNames, Finset.union_singleton, Finset.union_singleton]
    simp [names]
  apply SSA.V2a3fbcd1.SC.Pool.LzBd.one (by simp) _ ⟨_, hx, by simp [he.symm, names]⟩
  · change Disjoint ({0} ∪ supp (output v)) (∅ ∪ {w})
    rw [hs]
    simp [names] at hw
    simp [hw, he]
  · change 4 ∈ supp (output v)
    rw [hs]
    decide

private theorem swapFixed (hw : w ∉ names) : ∀ a ∈ names, FinPerm.swap w 4 a = a := by
  intro a ha
  exact FinPerm.swap_apply_of_ne_of_ne (fun e => hw (e ▸ ha)) (by rintro rfl; simp [names] at ha)

private theorem renamedPool (hw : w ∉ names) : (renamed w).pool = solo 6 4 := by
  change FinPerm.swap w 4 • solo 6 w = _
  rw [permute, swapFixed hw 6 (by decide), FinPerm.swap_apply_left]

private theorem renamedEnv (hw : w ∉ names) : (renamed w).env = old frame :=
  oldSupport _ (swapFixed hw)

private theorem renamedWait (hw : w ≠ 4) : (renamed w).wait = ∅ := by
  rw [show renamed w = (pending w).bind w 4 from rfl,
    SSA.V2a3fbcd1.SC.Pool.LzSt.bind_wait (E := E) (by simp) (by simp [hw.symm])]
  simp

private theorem shownEnd (hw : w ∉ names) : (saved w).shown = output v := by
  apply display
  · exact Finset.map_empty _
  · change (renamed w).pool.toTbl = Tbl.nil
    rw [renamedPool hw]
    rfl

private theorem take : TAct Std.Fml.sem before.toTbl frame (.join 0 (output v))
    (before.toTbl.thDel 0) (output v) :=
  .join 0 result _ (join_comm (join_emp _)) rfl (join_comm (join_emp _))

private theorem act : Move Std.Fml.sem before frame label after (output v) :=
  .node (.node trivial take) (Finset.disjoint_empty_left _)

abbrev receipt : MvLbl Nat (Heap Nat) Formula (Val Nat) := .node (.join 0 (output v))

private theorem inherited (p q g : Resource) (l : MvLbl Nat (Heap Nat) Formula (Val Nat))
    (h : MvOk Std.Fml.sem p l q) (hf : ∀ k, l = .node k → k.new = ∅) :
    BsEnv Std.Fml.sem E (solo 6 4, g, old p) ∅ ∅ l true (solo 6 4, q, old q) := by
  have free : ∀ (c : PoolY) k, l = .node k → Disjoint k.new (c.pool.dom ∪ c.out.dom) := by
    intro c k e
    rw [hf k e]
    exact Finset.disjoint_empty_left _
  have sub : E.move (old p) ∅ ∅ l true (old q) :=
    .inr ⟨BsEnv.env ⟨rfl, rfl, rfl⟩ (free _) h (product q 5 5), rfl, rfl⟩
  have part : ∀ r, E.part (old r) = r := fun r => stripTok_empty r
  exact BsEnv.env sub (free _) (by rw [part, part]; exact h) (by rw [part]; exact product q 6 4)

private theorem permission (hw : w ∉ names) (he : w ≠ 4) :
    L.move (.inl (pending w)) ∅ ∅ label true (.inr (saved w, output v)) := by
  refine ⟨renamed w, binding hw he, ?_, ?_⟩
  · have h : BsEnv Std.Fml.sem E ((renamed w).pool, (renamed w).prod, (renamed w).env) ∅ ∅ receipt true
        ((saved w).pool, (saved w).prod, (saved w).env) := by
      change BsEnv _ E ((renamed w).pool, _, (renamed w).env) ∅ ∅ _ true ((renamed w).pool, _, old _)
      rw [renamedPool hw, renamedEnv hw]
      apply inherited
      · exact (Move.node (l := .join 0 (output v)) (σ := (solo 5 5).withTbl before.toTbl) (.node trivial take)
          (Finset.disjoint_empty_left _)).ok
      · intro k hk
        cases hk
        rfl
    have hd : Disjoint label.names (renamed w).wait := by
      rw [renamedWait he]
      exact Finset.disjoint_empty_right _
    refine ⟨.inr (.inr ⟨receipt, .node _, h, rfl, rfl, rfl, rfl, ?_, rfl⟩), hd, hd⟩
    rw [Finset.union_empty]
  · change MvOk Std.Fml.sem (pending w).shown label (output v)
    rw [display (pending w) rfl rfl]
    exact act.ok

private theorem quiet (hw : w ∉ names) : L.move (.inl (saved w)) ∅ ∅ .quiet true (.inl (saved w)) := by
  have h : BsEnv Std.Fml.sem E ((saved w).pool, (saved w).prod, (saved w).env) ∅ ∅ .quiet true
      ((saved w).pool, (saved w).prod, (saved w).env) := by
    change BsEnv _ E ((renamed w).pool, _, old _) ∅ ∅ _ true ((renamed w).pool, _, old _)
    rw [renamedPool hw]
    exact inherited _ _ _ _ (Move.quiet (σ := blank) rfl).ok (by simp)
  exact ⟨.inr (.inr ⟨.quiet, .quiet, h, rfl, rfl, rfl, rfl,
    by simp [MvLbl.names], rfl⟩), Finset.disjoint_empty_left _, Finset.disjoint_empty_left _⟩

private theorem peerFit : Fits Std.Fml.sem before frame := by
  obtain ⟨_, _, _, z, hz⟩ := publication v
  refine ⟨z, ?_, hz.agree, hz.good, Finset.disjoint_empty_right _⟩
  have hd : 7 ∉ (stopped v).pool.dom := by decide
  rw [before, Cfg.part_setThr, Cfg.slots_setThr]
  exact BigJoin.put (by rw [Cfg.thr_mem_slots]; exact hd) hz.prod (join_comm (join_emp _))

private theorem returnedFit {z : Resource} (h : FitsAt Std.Fml.sem before frame z) :
    FitsAt Std.Fml.sem returned frame z := by
  refine ⟨?_, h.agree, h.good, by decide⟩
  rw [returned, Cfg.part_putOut, Cfg.slots_putOut]
  exact BigJoin.put (by rw [Cfg.out_mem_slots]; decide) h.prod (join_comm (join_emp _))

private theorem resumeAct : Move Std.Fml.sem returned frame reply before frame := by
  have h : Move Std.Fml.sem returned frame reply ((returned.dropOut 6).dropTok 6) frame :=
    .cont (FMap.val_insert_self ..) (join_emp emp) (join_emp frame)
  have tok : (returned.dropOut 6).tok.val 6 = none := by rfl
  rw [Cfg.dropTok_of_none tok] at h
  have clear : returned.dropOut 6 = before := by
    unfold returned Cfg.dropOut Cfg.putOut
    congr 1
    apply FMap.ext_val
    funext a
    change (((FMap.empty.insert 6 _).erase 6).val a) = FMap.empty.val a
    by_cases h : a = 6 <;> simp [FMap.erase, FMap.insert, h]
  rwa [clear] at h

abbrev gh : BkGh Nat := ⟨∅⟩

/-- First the join binds w to 4. The quiet move out of the middle state
is unmarked. The subsequent quiet moves are marked by the observer. -/
def path (w : Nat) (D : Finset Nat) : Nat → GhostState
  | 0 => ((D, before, .inl (pending w)), gh)
  | 1 => ((D, after, .inr (saved w, output v)), gh)
  | _ + 2 => ((D, after, .inl (saved w)), gh)

private theorem run :
    ∃ D₀ D w, w ∉ names ∧ w ≠ 4 ∧ 4 ∈ D ∧
      (sys machine Std.Fml.sem L).move (D₀, returned, .inl start) false (path w D 0).1 ∧
      ∀ i, S.move (path w D i) (i != 1) (path w D (i + 1)) := by
  obtain ⟨a, ha⟩ := peerFit
  obtain ⟨b, hb⟩ := take.fitsAt_env trivial ha
  let D₀ := insert 4 names ∪ supp a.1 ∪ supp b.1
  obtain ⟨w, fresh⟩ := Finset.exists_notMem D₀
  have hw : w ∉ names := fun h => fresh
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem h)))
  have he : w ≠ 4 := fun h => fresh (by simp [D₀, h])
  let D := D₀ ∪ {w} ∪ supp a.1
  have aD : supp a.1 ⊆ D := Finset.subset_union_right
  have bD : supp b.1 ⊆ D :=
    Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have st : L.part (.inl start) = frame := display start rfl rfl
  have ent : L.part (.inl (pending w)) = frame := display (pending w) rfl rfl
  have stop : L.part (.inl (saved w)) = output v := shownEnd hw
  have mid : L.part (.inr (saved w, output v)) = output v := rfl
  refine ⟨D₀, D, w, hw, he, by simp [D, D₀], ?_, ?_⟩
  · refine EMove.mk (z := a) ?_ (permit hw) ?_ ?_ ?_
    · rw [st]; exact returnedFit ha
    · rw [st, ent]; exact resumeAct
    · rw [ent]; exact ⟨a, ha⟩
    · rw [Finset.union_eq_left.mpr (show supp a.1 ⊆ D₀ from
        Finset.subset_union_right.trans Finset.subset_union_left)]
      simpa using fresh
  have step : ∀ (σ σ' : PoolZ) (q q' : L.Q) (r : Resource)
      (l : MvLbl Nat (Heap Nat) Formula PUnit) (acc : Bool),
      supp r.1 ⊆ D → FitsAt Std.Fml.sem σ (L.part q) r → L.move q ∅ ∅ l acc q' →
      Move Std.Fml.sem σ (L.part q) l σ' (L.part q') → Fits Std.Fml.sem σ' (L.part q') →
      S.move ((D, σ, q), gh) acc ((D, σ', q'), gh) := by
    intro σ σ' q q' r l acc hr hfit hperm hm hfinal
    have h : (sys machine Std.Fml.sem L).move (D, σ, q) acc (D ∪ ∅ ∪ supp r.1, σ', q') :=
      EMove.mk hfit hperm hm hfinal (Finset.disjoint_empty_left _)
    rw [Finset.union_empty, Finset.union_eq_left.mpr hr] at h
    exact ⟨h, rfl⟩
  intro i
  match i with
  | 0 =>
    apply step _ _ _ _ a label true aD (by rw [ent]; exact ha) (permission hw he)
    · rw [ent, mid]; exact act
    · exact ⟨_, hb⟩
  | 1 =>
    apply step after after (.inr (saved w, output v)) (.inl (saved w)) b .quiet false
      bD hb ⟨rfl, rfl, rfl, rfl, rfl⟩
    · rw [mid, stop]; exact .quiet rfl
    · rw [stop]; exact ⟨_, hb⟩
  | i + 2 =>
    change S.move ((D, after, .inl (saved w)), gh) true ((D, after, .inl (saved w)), gh)
    exact step _ _ _ _ b .quiet true bD (by rw [stop]; exact hb) (quiet hw)
      (.quiet rfl) (by rw [stop]; exact ⟨_, hb⟩)

abbrev recipient := (solo 6 4).withTbl before.toTbl

/-- A fitting first continuation followed by an infinitely marked join run.
The chosen list changes thread 6's return from name w to name 4. Both
thread 5 of the liberal observer and peer 7 of the source survive. -/
theorem peerJoin :
    ∃ D₀ D w, w ≠ 4 ∧ 4 ∈ D ∧
      (sys machine Std.Fml.sem L).move (D₀, returned, .inl start) false (path w D 0).1 ∧
      (∀ i, S.move (path w D i) (i != 1) (path w D (i + 1))) ∧
      (∀ i, PrAt [(w, 4)] (lzOf (path w D i).1.2.2)) ∧
      ∃ y z, LzBackT machine Std.Fml.sem observer fz [(w, 4)] gh D before frame
          (pending w) (D ∪ {4}) recipient y ∧
        FitsAt Std.Fml.sem before frame z ∧ FitsAt Std.Fml.sem recipient (E.part y) z ∧
        y.pool.pool.val 5 = some (Tree.ret (.name 5), emp) ∧
        y.pool.pool.val 7 = some (Tree.ret (.num 7), emp) ∧
        recipient.pool.val 6 = some (Tree.ret (.name 4), emp) := by
  obtain ⟨D₀, D, w, hw, he, hD, first, steps⟩ := run
  have ht : ∀ i, S.tr (path w D i) (path w D (i + 1)) := fun i => .inr ⟨_, steps i⟩
  have ho : ∀ i, (path w D i).1.2.1.out = FMap.empty := by rintro (_ | _ | _) <;> rfl
  have apart : Disjoint (solo 5 5).pool.dom before.pool.dom := by decide
  obtain ⟨bs, ⟨n, hn⟩, hp, y, z, htarget, hs, hf, _⟩ :=
    Entry.target_of_seq (M := machine) (f := path w D) (x := pending w) (σ := before) (D := D)
      fz rfl ht ho (entry hw) (product frame 5 5) apart
      (fun _ _ _ _ => Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _)
      (Finset.disjoint_empty_right _)
  have e : [(w, 4)] = bs := hn (n + 2) (by omega)
  subst bs
  have ep : (bdPerm [(w, 4)] • (pending w).pool).withTbl before.toTbl = recipient := by
    rw [show bdPerm [(w, 4)] = FinPerm.swap w 4 by simp [bdPerm]]
    exact congrArg (fun σ : PoolY => σ.withTbl before.toTbl) (renamedPool hw)
  have g : (pending w).shown = frame := display _ rfl rfl
  erw [ep, g] at htarget
  erw [g] at hs
  rw [ep] at hf
  refine ⟨D₀, D, w, he, hD, first, steps, hp, y, z, by simpa using htarget, hs, hf, ?_⟩
  obtain ⟨_, _, _, _, _, hy, _⟩ := htarget
  rw [hy.pool 5, hy.pool 7]
  simp [solo, Cfg.setThr, Cfg.putTok, before, recipient, Cfg.withTbl, fz, Tree.ret_bind]

end
end SSA.V4648594c.SC.Pool.Entry.Example
