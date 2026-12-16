module

public import Silmaril.SSA.Refinement.NoFault.Examples.Defs
import Silmaril.SSA.Krishnaswami.Model.Node.Thms

/-! An independent strictness witness for the domain change in
**Neel Krishnaswami**'s *ssa-v2*, `notes/concurrent/refinement.md` §4.11.
See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.NoFault.Examples

open Pool Pool.LocalOutcomes Nom SepAlg Machine.DetCounter Observations.Examples
open scoped ProdAlg
attribute [local instance] Observations.Examples.parts Observations.Examples.tokens

variable {D : Finset ℕ} {Sp : Finset ℕ → Set (Part ℕ World PUnit)}
  {Post : Finset ℕ → Set (PUnit × Part ℕ World PUnit)}

namespace Proofs

private theorem precise : Precise sem PUnit.unit := fun _ _ _ h k _ _ => h.trans k.symm

-- Each fork disappears in one step. Any remaining thread is at return.
private def Shape (σ : Config) : Prop :=
  ∀ i c p, σ.pool.val i = some (c, p) → (c = twoReturns ∧ p = owned) ∨ c = Tree.ret PUnit.unit

private theorem shape_start (T : Tbl ℕ World PUnit) (t : ℕ) (o : Option PUnit) :
    Shape (Cfg.one T t twoReturns owned o) := by
  intro i c p h
  obtain rfl : i = t := Finset.mem_singleton.mp (FMap.mem_dom_of_eq_some h)
  exact .inl (Prod.mk.inj (Option.some.inj (h.symm.trans (FMap.val_single_self ..))))

private theorem shape_free {σ : Config} (h : Shape σ) : ¬ LocalFault (mach ℕ) sem D σ := by
  rintro ⟨i, c, p, ent, bad⟩
  rcases h i c p ent with ⟨rfl, rfl⟩ | rfl
  · exact (threadFault_node.mp bad) ⟨precise, emp, owned, rfl, join_comm (join_emp owned)⟩
  · obtain ⟨a, κ, eq, _⟩ := bad
    exact Tree.ret_ne_node _ _ _ eq

private theorem shape_step {σ τ : Config} {g t B N}
    (st : Step (mach ℕ) sem σ g t B N τ) (h : Shape σ) : Shape τ := by
  obtain ⟨⟨c, p⟩, ent⟩ := FMap.mem_dom_iff.mp st.mem_pool
  rcases h t c p ent with ⟨rfl, rfl⟩ | rfl
  · obtain ⟨pc, pp, r, _, a, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := st.fork_inv ent
    intro i d v hv
    change ((σ.pool.insert a (Tree.ret PUnit.unit, pc)).insert t (Tree.ret PUnit.unit, r)).val i =
      some (d, v) at hv
    by_cases eq : i = t
    · subst i
      rw [FMap.val_insert_self] at hv
      exact .inr (Prod.mk.inj (Option.some.inj hv.symm)).1
    rw [FMap.val_insert_of_ne _ eq] at hv
    by_cases ea : i = a
    · subst i
      rw [FMap.val_insert_self] at hv
      exact .inr (Prod.mk.inj (Option.some.inj hv.symm)).1
    rw [FMap.val_insert_of_ne _ ea] at hv
    exact h i d v hv
  · obtain ⟨_, _, rfl⟩ := st.ret_inv ent
    intro i d v hv
    change (σ.pool.erase t).val i = some (d, v) at hv
    by_cases eq : i = t
    · subst i
      simp at hv
    rw [FMap.val_erase_of_ne _ eq] at hv
    exact h i d v hv

theorem domain : Domain (mach ℕ) sem Sp D twoReturns owned := by
  refine ⟨Tree.supports_node_const (fun _ _ => rfl) (fun π _ => Tree.smul_ret π PUnit.unit), ?_⟩
  intro E _ B q t T o _ _ _ _
  refine Free.coind (I := fun u => Shape u.2.1) (shape_start T t o) (fun _ h => shape_free h) ?_
  rintro _ _ h (hs | ⟨_, hm⟩)
  · cases hs with
    | mk _ st _ => exact shape_step st h
  · cases hm with
    | mk _ _ act _ _ => exact fun i c p ent => h i c p (act.pool_eq ▸ ent)

theorem not_safe :
    ¬ (mach ℕ).SafeD sem Post Sp D twoReturns owned ∧
    ¬ (mach ℕ).SafeDRev sem Post Sp D twoReturns owned := by
  obtain ⟨a, ha⟩ := Finset.exists_notMem D
  constructor <;> intro h <;>
    obtain ⟨_, _, _, _, _, child⟩ := h.unfold.fork PUnit.unit PUnit.unit _ rfl <;>
    exact ((child a ha).1.unfold.ret PUnit.unit rfl)

theorem child_result :
    Start idle {0, 1} Tbl.nil 0 owned none PUnit.unit ∧
    Fits sem (Cfg.one Tbl.nil 0 twoReturns owned none) (idle.part PUnit.unit) ∧
    ∃ B τ, (sys (mach ℕ) sem idle).SReach
      ({0, 1}, Cfg.one Tbl.nil 0 twoReturns owned none, .unit) (B, τ, .unit) ∧
      τ.out.val 2 = some (PUnit.unit, emp) := by
  let σ : Config := Cfg.one Tbl.nil 0 twoReturns owned none
  have hf : FitsAt sem σ (idle.part PUnit.unit) owned := fitsAt_one (join_emp _)
  have entry : σ.pool.val 0 = some (twoReturns, owned) := FMap.val_single_self ..
  refine ⟨(wait_dead (d := twoReturns)).1, ⟨_, hf⟩, ?_⟩
  obtain ⟨r, st⟩ := fork_step (M := mach ℕ) (i := 2) hf entry precise (q := emp) rfl
    (join_comm (join_emp owned)) (by change 2 ∉ ({0} : Finset ℕ); decide)
    (by change 2 ∉ (∅ : Finset ℕ); decide) rfl (by change 2 ∉ (∅ : Finset ℕ); decide)
  let τ := (((σ.setThr 2 (Tree.ret PUnit.unit) emp).withTbl
    (σ.toTbl.thIns 2 (PUnit.unit, .running))).setThr 0 (Tree.ret PUnit.unit) r).setTok 2 PUnit.unit
  have child : τ.pool.val 2 = some (Tree.ret PUnit.unit, emp) := by
    simp [τ, Cfg.setThr, Cfg.withTbl, Cfg.setTok]
  have step : (sys (mach ℕ) sem idle).step ({0, 1}, σ, .unit)
      ({0, 1} ∪ {2} ∪ supp owned.1, τ, .unit) :=
    .mk hf st (by simp [owned, supp_tok])
  obtain ⟨z, hz⟩ := st.fits ⟨_, hf⟩
  exact ⟨_, _, (Relation.ReflTransGen.single step).tail (.mk hz (.ret child)
    (Finset.disjoint_empty_left _)), FMap.val_insert_self ..⟩

theorem not_returns : ¬ Outbox.Returns (mach ℕ) sem Post (fun _ => ∅) ∅ twoReturns owned := by
  obtain ⟨hk, hf, _, _, run, out⟩ := child_result
  intro h
  have eq := (h idle {0, 1} .unit 0 Tbl.nil none (Finset.empty_subset _) hk (stopOk_empty _)
    hf _ _ _ run.reach _ _ _ out).1
  cases eq

theorem blocked :
    LeRev (mach ℕ) sem ∅ (wait (Tree.ret PUnit.unit)) (Tree.ret PUnit.unit) owned ∧
    ¬ NoFault.LeS (mach ℕ) sem (fun _ => ∅) ∅ (wait (Tree.ret PUnit.unit)) (Tree.ret PUnit.unit) owned ∧
    RunTotal (mach ℕ) sem Set.univ (fun _ => ∅) ∅ (Tree.ret PUnit.unit) owned ∧
    ¬ RunTotal (mach ℕ) sem {idle} (fun _ => ∅) ∅ (wait (Tree.ret PUnit.unit)) owned := by
  obtain ⟨four, _, no⟩ := Observations.Examples.strict
  refine ⟨four, fun le => no ((on_safe four.safe four.safe').mp le), ?_, ?_⟩
  · intro E _ B q t T o _ hd hk ho hf q'
    have self := Observations.Order.refl (tests := {Observations.dead}) four.safe'
    constructor
    · rintro ⟨_, _, run, dv⟩
      exact (self.progress Observations.dead_laws.2 hd hk ho hf run).1 dv
    · rintro ⟨_, _, run, live, _, disabled⟩
      obtain ⟨_, st⟩ := (self.progress Observations.dead_laws.2 hd hk ho hf run).2 live
      exact disabled _ (.inl st)
  · intro h
    obtain ⟨hk, hf, dead⟩ := wait_dead (d := Tree.ret PUnit.unit)
    exact (h idle {0, 1} .unit 0 Tbl.nil none rfl (Finset.empty_subset _) hk (stopOk_empty _)
      hf .unit).2 dead

theorem blocked_original :
    Pool.LeS (mach ℕ) sem (fun _ => ∅) ∅ (wait (Tree.ret PUnit.unit)) (Tree.ret PUnit.unit) owned := by
  have h := blocked.1
  refine ⟨?_, Machine.safeD_ret h.safe'.supports (Set.mem_univ _), h.shows⟩
  apply Machine.safeD_base h.safe.supports
  intro g w hj
  obtain ⟨ok, frame⟩ := h.safe.unfold.base .take PUnit.unit _ rfl g w hj
  refine ⟨ok, fun B b w' act fresh => ?_⟩
  obtain ⟨r, kept, safe⟩ := frame B b w' act fresh
  exact ⟨r, kept, Machine.safeD_ret safe.supports (Set.mem_univ _)⟩

end Proofs
end SSA.Refinement.NoFault.Examples
