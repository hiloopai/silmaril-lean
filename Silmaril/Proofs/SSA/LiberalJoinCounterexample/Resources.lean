module

public import Silmaril.SSA.LiberalJoinCounterexample.Defs

/-! Resource calculations for Neel Krishnaswami's orphan-stop example.
Independent Silmaril proofs. -/

public section

namespace SSA.LiberalJoinCounterexample.Proofs

open Pool Nom SepAlg
open SC.Pool (stripTok)
open scoped Pointwise ProdAlg

attribute [local instance] resourceAlg

theorem held_join (c t : ℕ) : Join (handle c) (token c t) (held c t) :=
  ⟨join_emp _, join_emp _, join_emp _, join_comm (join_emp _)⟩

theorem whole_join : Join (held 0 1) (runTok _ 0 child) whole :=
  join_runTok_of_not_mem child (by simp [held, token, runTok])

theorem payload : handle 0 ∈ sem (orphan 0) :=
  Set.mem_singleton _

theorem orphaned :
    1 ∉ before.priv ∧ outside.th.val 1 = none ∧ merged.th.val 1 = none ∧
    whole.2.2.2.val 1 = some ⟨orphan 0⟩ := by
  refine ⟨by simp [before], rfl, FMap.val_single_of_ne (by decide) _, ?_⟩
  unfold whole
  rw [FMap.val_insert_of_ne _ (by decide : 1 ≠ 0)]
  exact FMap.val_single_self _ _

private theorem remove_single {β : Type} (b : β) :
    (FMap.single 0 b).without {0} = (FMap.empty : FMap ℕ β) := by
  apply FMap.ext_val
  funext i
  by_cases eq : i = 0 <;> simp [FMap.without, FMap.single, eq]

private theorem remove_empty {β : Type} : (FMap.empty : FMap ℕ β).without {0} = FMap.empty := by
  apply FMap.ext_val
  funext i
  simp [FMap.without]

theorem hidden_handle :
    0 ∈ before.priv ∧ 0 ∈ supp (𝔸 := ℕ) (orphan 0) ∧ 0 ∈ (handle 0).2.1.dom ∧
    stripTok before.priv (handle 0) ≠ handle 0 := by
  have key : 0 ∈ (handle 0).2.1.dom := Finset.mem_singleton_self _
  refine ⟨Finset.mem_singleton_self _, Std.tokNamed ℕ _ _ payload ?_, key, ?_⟩
  · rw [supp_prod]
    exact Finset.mem_union_left _ (FMap.dom_subset_supp _ key)
  · intro eq
    have h := congrArg (fun p : Resource => p.2.1.val 0) eq
    simp [before, stripTok, handle, hdl, FMap.without] at h

theorem visible (mark : Bool) :
    (liberal mark).part before = token 0 1 ∧ (liberal mark).part after = emp := by
  have e : whole.2.2.2.without {0} = (token 0 1).2.2.2 := by
    apply FMap.ext_val
    funext i
    by_cases eq : i = 0
    · subst i
      simp [whole, FMap.without, token, runTok, FMap.single]
    · simp [whole, FMap.without, eq]
  change stripTok {0} whole = token 0 1 ∧ stripTok {0} (runTok _ 0 child) = emp
  constructor
  · rw [stripTok, e]; simp only [whole, handle, hdl, remove_single, remove_empty]; rfl
  · simp only [stripTok, runTok, remove_single, remove_empty]; rfl

private theorem outside_fits (g : Resource) (h : Tbl.Agree Tbl.nil g) : FitsAt sem outside g g := by
  refine ⟨?_, h, ⟨fun _ _ _ e => (nomatch e), fun _ _ _ e => (nomatch e),
    fun _ _ e => (nomatch e)⟩, Finset.disjoint_empty_left _⟩
  rw [show outside.slots = {.rest, .env} by simp [outside, Cfg.slots, Tbl.nil]]
  exact BigJoin.insert (by simp) (BigJoin.singleton (outside.part g) .env) (join_comm (join_emp g))

theorem fit_before (mark : Bool) : FitsAt sem outside ((liberal mark).part before) (token 0 1) := by
  rw [(visible mark).1]
  exact outside_fits _ ⟨fun _ => rfl, fun _ => rfl, fun _ _ e => (nomatch e),
    fun _ _ _ e => (nomatch e)⟩

theorem fit_after (mark : Bool) : FitsAt sem outside ((liberal mark).part after) emp := by
  rw [(visible mark).2]
  exact outside_fits _ ⟨fun _ => rfl, fun _ => rfl, fun _ _ e => (nomatch e),
    fun _ _ _ e => (nomatch e)⟩

theorem product {p z : Resource} (hj : Join p (runTok _ 0 child) z) :
    BigJoin (merged.part p) merged.slots z := by
  have slots : merged.slots = {.thr 0, .ent 0, .rest, .tok 0, .env} := by
    simp [merged, Cfg.one, Cfg.slots, tokOne]
    decide
  rw [slots]
  have toks : merged.part p (.tok 0) = runTok _ 0 child := by
    simp [merged, Cfg.one, Cfg.part, Cfg.tokPart, tokOne, optTok]
  have h : BigJoin (merged.part p) {.tok 0, .env} z :=
    BigJoin.insert (by simp) (BigJoin.singleton (merged.part p) .env) (by rw [toks]; exact join_comm hj)
  have r : BigJoin (merged.part p) {.rest, .tok 0, .env} z :=
    BigJoin.insert (by simp) h (join_comm (join_emp z))
  have ent : BigJoin (merged.part p) {.ent 0, .rest, .tok 0, .env} z :=
    BigJoin.insert (by simp) r (by simpa [merged, Cfg.one, Cfg.part, ThrE.part] using join_comm (join_emp z))
  exact BigJoin.insert (by simp) ent (by simpa [merged, Cfg.one, Cfg.part] using join_comm (join_emp z))

theorem fit_merged : FitsAt sem merged (held 0 1) whole := by
  have running {a : ℕ} {e} (h : merged.th.val a = some e) : a = 0 ∧ e = (child, .running) := by
    have ha : a = 0 := Finset.mem_singleton.mp (FMap.mem_dom_of_eq_some h)
    subst a
    exact ⟨rfl, Option.some.inj (h.symm.trans (FMap.val_single_self _ _))⟩
  refine ⟨product whole_join, ⟨?_, fun _ => rfl, ?_, ?_⟩,
    ⟨fun _ _ _ h => (nomatch h), ?_, fun _ _ h => (nomatch h)⟩, Finset.disjoint_empty_right _⟩
  · intro i
    by_cases eq : i = 0 <;> simp [merged, Cfg.one, whole, handle, hdl, FMap.single, eq]
  · intro a Q h
    obtain ⟨rfl, e⟩ := running h
    cases e
    exact FMap.val_insert_self _ _ _
  · intro a Q p h
    cases (running h).2
  · intro a Q p h
    cases (running h).2

end SSA.LiberalJoinCounterexample.Proofs
