module

public import Silmaril.SSA.Refinement.Observations.Defs
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridgeRun.Thms

/-! New proofs for Neel Krishnaswami’s *ssa-v2*, `notes/concurrent/refinement.md` §4.5(ii).
See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.Observations.Proofs

universe u

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F X : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}

variable {tests : Set (Test A S W F X)} {Sp : Finset A → Set (Part A W F)}
  {s D : Finset A} {c c' : Tree (thrSigF A F S).R X} {p : Part A W F}
  {E : Pool.Env A W F X} {q : E.Q}
  {σ : Cfg A S W F X} {T : Tbl A W F} {t : A} {o : Option F} {x : X}

variable {v : Finset A × Cfg A S W F X × E.Q}

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
theorem one_not_bot (hc : c ≠ ⊥) : ¬ (Cfg.one T t c p o).AtBot := by
  rintro ⟨a, r, ha⟩
  obtain rfl : a = t := Finset.mem_singleton.mp (FMap.mem_dom_of_eq_some ha)
  change (FMap.single a (c, p)).val a = some (⊥, r) at ha
  rw [FMap.val_single_self] at ha
  exact hc (Prod.mk.inj (Option.some.inj ha)).1

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
/-- Before the first step, only the table and the environment can change. -/
theorem copy_move {b : Bool} (hm : (sys M sem E).move (D, Cfg.one T t c p o, q) b v)
    (d : Tree (thrSigF A F S).R X) :
    ∃ T', v.2.1 = Cfg.one T' t c p o ∧ Fits sem v.2.1 (E.part v.2.2) ∧
      (sys M sem E).move (D, Cfg.one T t d p o, q) b (v.1, Cfg.one T' t d p o, v.2.2) := by
  cases hm with
  | mk hf mv action fit fresh =>
    cases action with
    | quiet h =>
      exact ⟨T, rfl, fit, .mk (fitsAt_one_iff.mp hf) mv (.quiet h)
        (fits_one_iff.mp fit) fresh⟩
    | node act dis =>
      exact ⟨_, rfl, fit, .mk (fitsAt_one_iff.mp hf) mv (.node act dis)
        (fits_one_iff.mp fit) fresh⟩
    | cont h _ _ => cases h

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
theorem return_step (hs : (sys M sem E).step (D, Cfg.one T t (Tree.ret x) p o, q) v) :
    ∃ z, FitsAt sem (Cfg.one (S := S) T t (Tree.ret x) p o) (E.part q) z ∧
      v = (D ∪ supp z.1, Cfg.oneRet T t x p o, q) := by
  cases hs with
  | @mk _ _ _ _ a _ _ z hf step _ =>
    obtain rfl : a = t := Finset.mem_singleton.mp step.mem_pool
    obtain ⟨_, rfl, rfl⟩ := step.ret_inv (FMap.val_single_self _ _)
    exact ⟨z, hf, by rw [Finset.union_empty, Cfg.one_dropThr_putOut]⟩

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
theorem return_enabled (hf : Fits sem (Cfg.one (S := S) T t (Tree.ret x) p o) (E.part q)) :
    ∃ v, (sys M sem E).step (D, Cfg.one T t (Tree.ret x) p o, q) v := by
  obtain ⟨_, hz⟩ := hf
  exact ⟨_, .mk hz (.ret (FMap.val_single_self _ _)) (Finset.disjoint_empty_left _)⟩

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
private theorem empty_no_step (he : σ.pool.dom = ∅) : ¬ (sys M sem E).step (D, σ, q) v := by
  intro hs
  cases hs with
  | mk _ st _ => exact Finset.notMem_empty _ (he ▸ st.mem_pool)

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
theorem return_shape (hf : Fits sem (Cfg.one (S := S) T t (Tree.ret x) p o) (E.part q))
    (hr : (sys M sem E).Reach (D, Cfg.one T t (Tree.ret x) p o, q) v) :
    (∃ T', v.2.1 = Cfg.one T' t (Tree.ret x) p o ∧ Fits sem v.2.1 (E.part v.2.2)) ∨
      v.2.1.pool.dom = ∅ := by
  induction hr with
  | refl => exact .inl ⟨T, rfl, hf⟩
  | @tail w v _ tr ih =>
    obtain ⟨D', ρ, q'⟩ := w
    rcases ih with ⟨T', rfl, _⟩ | he
    · rcases tr with hs | ⟨_, hm⟩
      · obtain ⟨_, _, rfl⟩ := return_step hs
        exact .inr rfl
      · obtain ⟨T'', eq, fit, _⟩ := copy_move hm (Tree.ret x)
        exact .inl ⟨T'', eq, fit⟩
    · rcases tr with hs | ⟨_, hm⟩
      · exact (empty_no_step he hs).elim
      · cases hm with
        | mk _ _ act _ _ => exact .inr ((congrArg FMap.dom act.pool_eq).trans he)

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
theorem return_no_div (hf : Fits sem (Cfg.one (S := S) T t (Tree.ret x) p o) (E.part q))
    {q' : E.Q} : ¬ DivAt M sem E D (Cfg.one T t (Tree.ret x) p o) q q' := by
  rintro ⟨D', ρ, hr, hz⟩
  rcases return_shape hf hr with ⟨_, rfl, _⟩ | he
  · rcases hz.unfold with hb | ⟨_, hs, hdiv⟩
    · exact one_not_bot (Ne.symm (Tree.bot_ne_ret x)) hb
    · obtain ⟨_, _, rfl⟩ := return_step hs
      exact not_div_oneRet hdiv
  · rcases hz.unfold with ⟨_, _, hb⟩ | ⟨_, hs, _⟩
    · exact Finset.notMem_empty _ (he ▸ FMap.mem_dom_of_eq_some hb)
    · exact empty_no_step he hs

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
theorem return_no_test (hf : Fits sem (Cfg.one (S := S) T t (Tree.ret x) p o) (E.part q))
    (sep : Separates tests) {P : Test A S W F X} (hP : P ∈ tests) {q' : E.Q} :
    ¬ At M sem P E D (Cfg.one T t (Tree.ret x) p o) q q' := by
  rintro ⟨D', ρ, hr, hl, _, test⟩
  rcases return_shape hf hr with ⟨T', rfl, fit⟩ | he
  · obtain ⟨v, hs⟩ := return_enabled (M := M) (D := D') fit
    have hn : ¬ Disabled (sys M sem E) (D', Cfg.one T' t (Tree.ret x) p o, q') :=
      fun h => h v (.inl hs)
    rw [eq_false hn] at test
    exact sep.rejects P hP _ _ _ _ _ test
  · exact hl he

end SSA.Refinement.Observations.Proofs
