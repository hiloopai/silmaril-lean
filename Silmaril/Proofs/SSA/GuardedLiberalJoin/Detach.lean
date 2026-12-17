module

public import Silmaril.SSA.GuardedLiberalJoin.Detach.Defs
import Silmaril.SSA.KrishnaswamiLiberalJoin.Thread.PoolLazyBackShared.Thms

/-! Detach can expose a formula with a private name even when its only payload is empty.
Independent Silmaril extension of Neel Krishnaswami's ssa-v2, refinement §4.15.
See NOTICES/KrishnaswamiSSA and tests/ssa/guarded-liberal-join/README.md. -/

public section

namespace SSA.GuardedLiberalJoin.Detach.Proofs

open Pool Nom SepAlg
open SC.Pool (stripTok LibSt)
open LiberalJoinCounterexample (S M Resource Config D outside orphan resourceAlg)
open scoped ProdAlg Pointwise
attribute [local instance] resourceAlg

noncomputable section

theorem interp_smul (π : FinPerm ℕ) (φ : Std.Fml ℕ) (p : Resource) (hp : p ∈ interp φ) :
    π • p ∈ interp (π • φ) := by
  change p = emp at hp
  change π • p = emp
  rw [hp, NomSepAlg.smul_emp]

theorem tokNamed : TokNamed interp := by
  intro φ p hp
  change p = emp at hp
  rw [hp]
  exact (V6807f849.SC.Pool.supp_snd_subset (emp : Resource)).trans
    (by rw [NomSepAlg.supp_emp]; exact Finset.empty_subset _)

private theorem key_smul (π : FinPerm ℕ) (i t : ℕ) : π • key i t = key (π i) (π t) :=
  smul_hdl π t (orphan i)

theorem named : env.Named ∅ where
  part := by
    rintro π _ (_ | ⟨i, t⟩)
    · exact (NomSepAlg.smul_emp π).symm
    · exact (key_smul π i t).symm
  move := by
    rintro π _ _ _ _ _ _ _ ⟨i, t, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨π i, π t, rfl, Finset.map_empty _, Finset.map_empty _, rfl, rfl, rfl⟩
  known := by rintro _ _ _ _ _ _ ⟨_, _, _, rfl, _⟩; exact Finset.empty_subset _
  made := by
    rintro s _ _ _ _ _ _ _ hq ⟨i, t, rfl, rfl, _, rfl, _, rfl⟩
    refine ⟨fun _ _ => rfl, ?_⟩
    intro π fixed
    have e := hq π (fun i hi => fixed i (Finset.mem_union_left _ (Finset.mem_union_left _ hi)))
    change some (π i, π t) = some (i, t) at e
    change MvLbl.node (.detach (π t)) = _
    rw [(Prod.mk.inj (Option.some.inj e)).2]
  fresh := by
    rintro _ _ _ _ _ _ ⟨_, _, _, _, _, rfl, _⟩
    exact Finset.empty_subset _

private theorem tree_supported : Supports (↑D : Set ℕ) tree := by
  intro π fixed
  have h1 := fixed 1 (by simp [D])
  unfold tree
  erw [Tree.smul_node_mk (S := thrSigF ℕ (Std.Fml ℕ) S)]
  change Tree.node (R := (thrSigF ℕ (Std.Fml ℕ) S).R) ⟨.inr .detach, π 1⟩ (fun _ => π • Tree.ret ()) = _
  rw [h1, Tree.smul_ret]

private theorem state_supported (b : Bool) : Supports (↑D : Set ℕ) (q b) := by
  intro π fixed
  cases b
  · rfl
  · change some (π 0, π 1) = _
    rw [fixed 0 (by simp [D]), fixed 1 (by simp [D])]; rfl

private theorem part_supported (b : Bool) : Supports (↑D : Set ℕ) (env.part (q b)) :=
  supports_iff_supp.mpr (named.supp_part (Finset.empty_subset _) (state_supported b))

private theorem cfg_supported (b : Bool) : Supports (↑D : Set ℕ) (cfg b) := by
  have h1 : 1 ∈ (↑D : Set ℕ) := by simp [D]
  have hs : Supports (↑D : Set ℕ) (orphan 0) := by
    intro π fixed; change orphan (π 0) = _; rw [fixed 0 (by simp [D])]
  refine Cfg.supports_iff.mpr ⟨?_, ?_, FMap.supports_empty, fun π _ => NomSepAlg.smul_emp π, ?_⟩
  · exact Tbl.supports_iff.mpr ⟨FMap.supports_empty, FMap.supports_single h1
      (fun π ft => Prod.ext (hs π ft) rfl)⟩
  · refine FMap.supports_single h1 (fun π ft => Prod.ext ?_ (part_supported (!b) π ft))
    cases b
    · exact tree_supported π ft
    · exact Tree.smul_ret π ()
  · exact FMap.supports_single h1 hs

private theorem join_key : Join (key 0 1) (runTok _ 1 (orphan 0)) whole :=
  ⟨join_emp _, join_emp _, join_emp _, join_comm (join_emp _)⟩

private theorem fit (b : Bool) : FitsAt interp (cfg b) (env.part (q b)) whole := by
  have entry {a e} (h : table.th.val a = some e) : a = 1 ∧ e = (orphan 0, .running) := by
    obtain rfl := Finset.mem_singleton.mp (FMap.mem_dom_of_eq_some h)
    exact ⟨rfl, Option.some.inj (h.symm.trans (FMap.val_single_self _ _))⟩
  refine ⟨?_, ⟨?_, fun _ => rfl, ?_, ?_⟩,
    ⟨fun _ _ _ h => (nomatch h), ?_, fun _ _ h => (nomatch h)⟩, Finset.disjoint_empty_right _⟩
  · have slots : (cfg b).slots = {.ent 1, .rest, .tok 1, .thr 1, .env} := by
      simp [cfg, table, Cfg.one, Cfg.slots, tokOne]
      decide
    rw [slots]
    let f := (cfg b).part (env.part (q b))
    have owner : Join (f (.thr 1)) (f .env) (key 0 1) := by
      simp only [f, Cfg.part, cfg, Cfg.one, FMap.val_single_self, Option.map_some, Option.getD_some]
      cases b
      · exact join_emp _
      · exact join_comm (join_emp _)
    have run : f (.tok 1) = runTok _ 1 (orphan 0) := by
      simp [f, cfg, Cfg.one, Cfg.part, Cfg.tokPart, tokOne, optTok]
    have ent : f (.ent 1) = emp := by simp [f, cfg, table, Cfg.one, Cfg.part, ThrE.part]
    change BigJoin f _ _
    refine .insert (by simp) ?_ (by rw [ent]; exact join_comm (join_emp whole))
    refine .insert (by simp) ?_ (join_comm (join_emp whole))
    refine .insert (by simp) ?_ (by rw [run]; exact join_comm join_key)
    exact .insert (by simp) (BigJoin.singleton _ _) owner
  · intro a; by_cases e : a = 1 <;> simp [whole, cfg, table, key, hdl, FMap.single, Cfg.one, e]
  · intro a Q h; obtain ⟨rfl, eq⟩ := entry h
    cases eq
    exact FMap.val_single_self _ _
  · intro a Q p h; cases (entry h).2
  · intro a Q p h; cases (entry h).2

private theorem outside_prod (g : Resource) : BigJoin (outside.part g) outside.slots g := by
  rw [show outside.slots = {.rest, .env} by simp [outside, Cfg.slots, Tbl.nil]]
  exact .insert (by simp) (BigJoin.singleton _ _) (join_comm (join_emp g))

private theorem stripped {P : Finset ℕ} (h : 1 ∉ P) (b : Bool) :
    stripTok P (env.part (q b)) = env.part (q b) := by
  apply V6807f849.SC.Pool.stripTok_eq_of_disjoint
  cases b
  · change Disjoint (V6807f849.SC.Pool.tkn (emp : Resource)) P
    rw [V6807f849.SC.Pool.tkn_emp]; exact Finset.disjoint_empty_left _
  · change Disjoint (V6807f849.SC.Pool.tkn (hdl (Heap ℕ) 1 (orphan 0))) P
    rw [V6807f849.SC.Pool.tkn_hdl]; exact Finset.disjoint_singleton_left.mpr h

theorem initial {P : Finset ℕ} (hP : P ⊆ D) (h1 : 1 ∉ P) (b : Bool) (good : Std.Fml ℕ → Prop) :
    Guarded M interp env ∅ good 1 (before P b) (target b) (cfg b) := by
  have old : Supports (↑D : Set ℕ) outside :=
    Cfg.supports_iff.mpr ⟨Tbl.supports_nil, FMap.supports_empty, FMap.supports_empty,
      fun π _ => NomSepAlg.smul_emp π, FMap.supports_empty⟩
  have hq := state_supported b
  have hc := cfg_supported b
  have hn := named.mono (Finset.empty_subset D)
  have lib : liberal.Named D := SC.Pool.Env.Named.liberal Heap.w1
    (Ref.ModelD16.mt_persAct Std.localActD16 Heap.w1) (Ref.ModelD16.mt_equivariant Std.equivariantD16)
    (Ref.ModelD16.mt_noInvent Std.noInventD16 Heap.w1) interp_smul hn (fun _ _ _ h => h)
  have hi : Supports (↑D : Set ℕ) (inner P b) :=
    LibSt.supports_iff.mpr ⟨old, part_supported b, hq, Finset.empty_subset _, hP⟩
  have mg : V6807f849.SC.Pool.LibMg (cfg b) (inner P b) (cfg b) := by
    refine ⟨Mix.empty_right _, Mix.empty_right _, Mix.empty_right _, join_emp _,
      fun _ => (ite_self _).symm, ?_⟩
    intro a
    change table.th.val a = if a ∈ P then none else table.th.val a
    by_cases e : a = 1 <;> simp [e, h1, table, FMap.single]
  have hf := fit b
  have shown : Fits interp (cfg b) (liberal.part (inner P b)) := by
    change Fits interp _ (stripTok P (env.part (q b)))
    rw [stripped h1]; exact ⟨_, hf⟩
  refine ⟨⟨⟨fun _ _ => rfl, mg, (one_smul _ _).symm, (one_smul _ _).symm, shown,
    ⟨_, hf⟩, outside_prod _, ⟨lib, hc, hi⟩, ⟨hn, hc, hq⟩,
    ⟨D, hc, old, hq, Finset.disjoint_empty_right _⟩, ?_, ?_⟩,
    ⟨D, subset_rfl, Finset.empty_subset _, hc, old, hq, Finset.disjoint_empty_right _⟩, ?_⟩, ?_, ?_⟩
  · simp [before, inner, LibSt.start, Tbl.nil]
  · simpa [before, cfg, table, Cfg.one, inner] using h1
  · simpa [before, cfg, Cfg.one, inner] using h1
  · simp [slotIds, before, inner, LibSt.start]
  · intro z a Q prod _ ho
    obtain rfl := prod.func hf.prod
    have eq : a = 1 := Finset.mem_singleton.mp (FMap.mem_dom_of_eq_some ho.2)
    simp [eq, before, cfg, Cfg.one, table, Orphan] at ho

private theorem detach : TAct interp table (key 0 1) (.detach 1) (table.thDel 1) emp :=
  .detach _ _ .running (join_comm (join_emp _)) (fun _ hp => hp) (FMap.val_single_self _ _) rfl

theorem detaches_step {P : Finset ℕ} (hp : 1 ∉ P) :
    (sys M interp liberal).step (before P false) (after P false) := by
  have hf : FitsAt interp (cfg false) (liberal.part (inner P false)) whole := by
    change FitsAt _ _ (stripTok P (env.part (q false))) _
    rw [stripped hp]; exact fit false
  have st : Step M interp (cfg false) (liberal.part (inner P false)) 1 ∅ ∅ (nextCfg false) :=
    .detach (κ := fun _ => Tree.ret ()) (FMap.val_single_self _ _) detach
  have h := EStep.mk (D := D) hf st (Finset.disjoint_empty_left _)
  rw [show supp (𝔸 := ℕ) whole.1 = ∅ from NomSepAlg.supp_emp, Finset.union_empty, Finset.union_empty] at h
  exact h

theorem detaches_move {P : Finset ℕ} (hp : 1 ∉ P) :
    Inherited interp env (before P true) true (after P true) := by
  have act : EAct interp table (key 0 1) (.detach 1) (table.thDel 1) emp := .node trivial detach
  have bs : BsEnv interp env (outside, env.part (q true), q true) ∅ ∅ (.node (.detach 1)) true
      (outside, env.part (q false), q false) := by
    refine .env ⟨0, 1, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_ ⟨_, _, act⟩ (outside_prod _)
    intro l e; cases e; exact Finset.disjoint_empty_left _
  have h : Inherited interp env (before P true) true
      (D ∪ ∅ ∪ supp whole.1, nextCfg true, inner P false) := by
    refine .mk (B := ∅) (N := ∅) (z := whole) ?_ ⟨bs, rfl, rfl⟩ ?_ ?_ (Finset.disjoint_empty_left _)
    · change FitsAt _ _ (stripTok P (env.part (q true))) _
      rw [stripped hp]; exact fit true
    · change Move _ _ (stripTok P (env.part (q true))) _ _ (stripTok P (env.part (q false)))
      rw [stripped hp, stripped hp]; exact .node act (Finset.disjoint_empty_left _)
    · change Fits _ _ (stripTok P (env.part (q false)))
      rw [stripped hp]; exact detach.fitsAt_env (σ := cfg true) trivial (fit true)
  rw [show supp (𝔸 := ℕ) whole.1 = ∅ from NomSepAlg.supp_emp, Finset.union_empty, Finset.union_empty] at h
  exact h

theorem orphan_after {P : Finset ℕ} {b : Bool} {π : FinPerm ℕ} {u : Target S env} {m : Config}
    (h : V6807f849.SC.Pool.LibJoin M interp env ∅ π (after P b) u m) :
    ∃ w, FitsAt interp m (env.part (q false)) w ∧ Orphan (nextCfg b).toTbl w 1 (orphan 0) := by
  obtain ⟨w, hw⟩ := h.fitM
  have k : (nextCfg b).tok.val 1 = some (orphan 0) := by cases b <;> exact FMap.val_single_self _ _
  have t : (nextCfg b).th.val 1 = none := by cases b <;> exact FMap.val_erase_self _ _
  exact ⟨w, hw, t, Cfg.tok_whole hw.prod (h.mg.tok.left k)⟩

theorem not_fresh (b : Bool) (π : FinPerm ℕ) (u : Target S env) (m : Config) :
    ¬ Guarded M interp env ∅ (Fresh {0}) π (after {0} b) u m := by
  intro h
  obtain ⟨_, hw, ho⟩ := orphan_after h.rel.base
  have no := h.orphan hw.prod (by decide : 1 ∉ ({0} : Finset ℕ)) ho
  exact Finset.disjoint_left.mp no LiberalJoinCounterexample.hidden_handle.2.1 (Finset.mem_singleton_self _)

end

end SSA.GuardedLiberalJoin.Detach.Proofs
