module

public import Silmaril.SSA.KrishnaswamiPoolLiberal.Thms
public import tests.ssa.krishnaswami.PoolColours
import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridge.Thms
import Silmaril.SSA.Krishnaswami.Conc.Subst.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolFork.Thms

/-!
Clients of Neel Krishnaswami's liberal environment at c93ed2c8.
The first example uses the empty start. The others supply a pool and
stand-ins directly. They make no reachability claim from that start.
-/

@[expose] public section

namespace SSA.Std.PoolColoursClient

open Nom SepAlg Pool
open SC.Pool (LibSt LbThr stripTok)
open scoped ProdAlg
noncomputable section

attribute [local instance] instSepAlgResource

abbrev liberal (allow : Prop) := SC.Pool.Env.liberal M sem E (fun _ => allow)
abbrev Observer := LibSt ℕ (modelD16 ℕ).sig (Heap ℕ) (Fml ℕ) PUnit E.Q
abbrev emptyObserver : Observer := LibSt.start _ _ emp .unit

private theorem start : Start E D Tbl.nil 0 emp none .unit :=
  start_still (by simp [supp_emp]) (by simp [D]) (by simp [supp_emp])

/-- A real whole-pool fork lifts beside the named, initially empty observer. -/
theorem emptyFork :
    Start (liberal False) D Tbl.nil 0 emp none emptyObserver ∧
    (liberal False).part emptyObserver = emp ∧
    (sys M sem (liberal False)).step (D, σ, emptyObserver) (forked.1, raised, emptyObserver) := by
  have pers := Ref.ModelD16.mt_persAct (I := modelD16 ℕ) localActD16 Heap.w1
  refine ⟨SC.Pool.Start.liberal Heap.w1 pers mt_equivariantD16 mt_noInventD16
    (thrD16 ℕ).sem_smul (fun _ _ _ h => h) start,
    SC.Pool.liberal_part_start (M := M) (sem := sem) (E := E) (F := fun _ => False) .unit, ?_⟩
  have sim := SC.Pool.liberal_start (M := M) (sem := sem) (E := E) (F := fun _ => False)
  obtain ⟨_, h, rfl⟩ := sim.step initial _ forked rfl forkStep
  exact h

abbrev before (V : Finset ℕ) : Observer := ⟨σ, emp, .unit, V, ∅⟩
abbrev after (g : Resource) : Observer := ⟨raised, g, .unit, {2}, {1}⟩

private theorem loop : Tree.dagger body first = launch .unit := by
  erw [Tree.dagger_fix, body, launch, Tree.bind_node, launch]
  refine congrArg _ (funext ?_)
  rintro (i | _)
  · erw [Sum.elim_inl, Tree.ret_bind, Sum.elim_inr, Tree.dagger_fix, body,
      Tree.ret_bind, Sum.elim_inl]
  · erw [Sum.elim_inr, Tree.stopT_bind]
    rfl

private theorem parentKnown : Known E D σ .unit :=
  start.known (c := Tree.dagger body first) (by
    rw [loop]
    intro π _
    erw [launch, Tree.smul_node_mk]
    refine congrArg _ (funext ?_)
    rintro (i | _)
    · exact Tree.smul_ret π _
    · exact Tree.smul_stopT π)

private theorem own (V : Finset ℕ) (g : Resource) (hg : FitsAt sem raised emp g) :
    LbThr M sem E (before V) ({1} \ V) {1} .quiet ⟨raised, g, .unit, V \ {1}, {1}⟩ := by
  have head : σ.pool.val 0 = some (launch .unit, emp) := by
    rw [← loop]
    exact FMap.val_single_self ..
  have fit : FitsAt sem σ emp emp := fitsAt_one (join_emp emp)
  have spawn : Step M sem σ emp 0 {1} {1} raised := by
    refine Step.fork head (precise φ) (Body.mem_sem_emp.mpr rfl) (join_emp emp) ?_ ?_
      (.fork _ _ (FMap.val_empty 1) (join_comm (join_emp _))) fit.prod ?_
    · simp [σ, Cfg.one]
    · exact Finset.notMem_empty _
    · exact Finset.notMem_empty _
  have fresh : Disjoint ({1} ∩ V) D := Finset.disjoint_left.mpr (by simp [D])
  have h := LbThr.own (E := E) (P := ∅) (g₁ := emp) (q := PUnit.unit) spawn
    (fun k v κ p bad => by
      have eq := congrArg Prod.fst (Option.some.inj (head.symm.trans bad))
      cases Tree.node_kind_eq eq)
    ⟨D, parentKnown.pool, parentKnown.state, fresh⟩ hg.prod
  rwa [Finset.empty_union] at h

/-- Same internal fork. Reserving 1 changes the announced names, never the learnt names. -/
theorem privateFork :
    ∃ g : Resource, FitsAt sem raised emp g ∧
      LbThr M sem E (before {1, 2}) ∅ {1} .quiet (after g) ∧
      LbThr M sem E (before {2}) {1} {1} .quiet (after g) ∧
      g.2.1.val 1 = some ⟨φ⟩ ∧ ((liberal True).part (after g)).2.1.val 1 = none := by
  obtain ⟨e, hr, _⟩ := afterFork
  obtain ⟨g, hg⟩ := hr.sound.here.fits
  have ret : raised.pool.val 0 = some (Tree.ret .unit, handle) := FMap.val_insert_self ..
  obtain ⟨_, _, hj⟩ := hg.prod.take (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ret))
  rw [Cfg.part_thr_of ret] at hj
  refine ⟨g, hg, ?_, ?_, hdl_sub (Sub.of_join_left hj), ?_⟩
  · have hidden : ({1} : Finset ℕ) \ {1, 2} = ∅ :=
      Finset.sdiff_eq_empty_iff_subset.mpr (by simp)
    simpa [hidden, Finset.sdiff_singleton_eq_erase] using own {1, 2} g hg
  · simpa [Finset.sdiff_singleton_eq_erase] using own {2} g hg
  · simp [liberal, SC.Pool.Env.liberal, after, stripTok, FMap.without]

/-- A changed reservation rules out the inherited branch, even without inspecting E. -/
theorem markControl :
    ∃ g, (liberal True).move (before {1, 2}) ∅ {1} .quiet true (after g) ∧
      (liberal False).move (before {1, 2}) ∅ {1} .quiet false (after g) ∧
      ¬ (liberal False).move (before {1, 2}) ∅ {1} .quiet true (after g) := by
  obtain ⟨g, _, h, _⟩ := privateFork
  refine ⟨g, .inl ⟨h, fun _ => trivial⟩, .inl ⟨h, Bool.noConfusion⟩, ?_⟩
  rintro (⟨_, gate⟩ | ⟨_, free, _⟩)
  · exact gate rfl
  · have : 1 ∈ (after g).free := free.symm ▸ Finset.mem_insert_self ..
    simp at this

/-- The next internal return uses out. Both sets persist and the handle enters the outbox. -/
theorem privateReturn :
    ∃ g g' : Resource, LbThr M sem E (before {1, 2}) ∅ {1} .quiet (after g) ∧
      LbThr M sem E (after g) ∅ ∅ .quiet ⟨done.2.1, g', .unit, {2}, {1}⟩ ∧
      done.2.1.out.val 0 = some (.unit, handle) := by
  obtain ⟨g, fit, h, _⟩ := privateFork
  obtain ⟨_, hr, _⟩ := afterFork
  have ret : raised.pool.val 0 = some (Tree.ret .unit, handle) := FMap.val_insert_self ..
  obtain ⟨g', hg'⟩ := (Step.ret (M := M) ret).fits ⟨g, fit⟩
  have move := LbThr.out (E := E) (q := PUnit.unit) (V := {2}) (P := {1}) (g₁ := g)
    (BStep.ret (M := M) (sem := sem) ret) rfl
    ⟨forked.1, hr.known.pool, hr.known.state, by simp⟩ hg'.prod
  exact ⟨g, g', h, by simpa using move, by simp [Cfg.putOut]⟩

/-- Neither a reservation nor a private key can be omitted from a support. -/
theorem supportControl (g : Resource) :
    ¬ Supports (↑D : Set ℕ) (before {1, 2}) ∧ ¬ Supports (↑({0, 2} : Finset ℕ) : Set ℕ) (after g) := by
  constructor
  · intro h
    have := (LibSt.supports_iff.mp h).2.2.2.1 (Finset.mem_insert_self 1 {2})
    simp [D] at this
  · intro h
    have := (LibSt.supports_iff.mp h).2.2.2.2 (Finset.mem_singleton_self 1)
    simp at this

/-- Namedness transports the old support across the reserved fork with no enlargement. -/
theorem reservedSupport :
    ∃ g, (liberal False).move (before {1, 2}) ∅ {1} .quiet false (after g) ∧
      Supports (↑({0, 1, 2} : Finset ℕ) : Set ℕ) (after g) := by
  obtain ⟨g, _, move, _⟩ := markControl
  have sub : D ⊆ {0, 1, 2} := by simp [D]
  have old : Supports (↑({0, 1, 2} : Finset ℕ) : Set ℕ) (before {1, 2}) :=
    LibSt.supports_iff.mpr ⟨parentKnown.pool.mono (Finset.coe_subset.mpr sub),
      fun π _ => NomSepAlg.smul_emp π, parentKnown.state.mono (Finset.coe_subset.mpr sub),
      Finset.subset_insert .., Finset.empty_subset _⟩
  have named := emptyFork.1.env
  have h := (named.made _ _ _ _ _ _ _ sub old move).1
  simp only [MvLbl.given, Finset.union_empty] at h
  exact ⟨g, move, h⟩

end
end SSA.Std.PoolColoursClient
