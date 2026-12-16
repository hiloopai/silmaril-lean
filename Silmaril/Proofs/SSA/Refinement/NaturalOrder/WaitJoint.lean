module

public import Silmaril.SSA.Refinement.NaturalOrder.Wait
public import Silmaril.SSA.Refinement.NoFault.Validity.Thms
import Silmaril.SSA.Krishnaswami9BA.Thread.UnitPred.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolClosed6.Thms
import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridge.Thms

/-! Neel Krishnaswami, *ssa-v2*, concurrent invariant safety §1.3,
N7. Forking a bottom child prevents joint deadlock in the SC model. -/

public section

namespace SSA.Refinement.NaturalOrder

universe u

open SepAlg Nom Pool Observations
open scoped ProdAlg

namespace Proofs

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {P Q : F}
  {κ : (thrSigF A F S).R ⟨.inr .fork, (P, Q)⟩ → Tree (thrSigF A F S).R X}
  {t : A} {p r s : Part A W F} {D : Finset A} {σ : Cfg A S W F X}
  {E : Pool.Env A W F X} {q : E.Q} {y : Finset A × Cfg A S W F X × E.Q}

private theorem bot_step {g : Part A W F} {B N : Finset A} {τ : Cfg A S W F X}
    (hb : κ (.inr .unit) = ⊥) (ht : σ.pool.val t = some (Tree.node ⟨.inr .fork, (P, Q)⟩ κ, p))
    (hs : Step M sem σ g t B N τ) : τ.AtBot := by
  obtain ⟨pc, _, _, _, i, _, _, _, _, _, _, hi, _, _, _, _, rfl⟩ := hs.fork_inv ht
  have ne : i ≠ t := fun e => hi (e.symm ▸ FMap.mem_dom_of_eq_some ht)
  rw [hb]
  exact ⟨i, pc, (FMap.val_insert_of_ne _ ne _).trans (FMap.val_insert_self ..)⟩

theorem fork_bottom (hb : κ (.inr .unit) = ⊥) (hp : Precise sem P) (he : r ∈ sem P)
    (hj : Join r s p) (ht : σ.pool = FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ κ, p))
    (hf : Fits sem σ (E.part q)) (hr : (sys M sem E).Reach (D, σ, q) y) :
    y.2.1.AtBot ∨ ∃ v, (sys M sem E).step y v ∧ v.2.1.AtBot := by
  have shape : y.2.1.AtBot ∨ (y.2.1.pool = σ.pool ∧ Fits sem y.2.1 (E.part y.2.2)) := by
    induction hr with
    | refl => exact .inr ⟨rfl, hf⟩
    | tail _ tr ih =>
      rcases ih with ⟨i, p, hi⟩ | ⟨pool, _⟩
      · exact .inl ⟨i, p, reach_keeps_bot (.single tr) hi⟩
      rcases tr with step | ⟨_, move⟩
      · cases step with
        | @mk _ ρ _ _ i _ _ _ _ st _ =>
          have live := st.mem_pool
          change ρ.pool = σ.pool at pool
          rw [pool, ht] at live
          obtain rfl : i = t := Finset.mem_singleton.mp live
          exact .inl (bot_step hb (by rw [pool, ht, FMap.val_single_self]) st)
      · cases move with
        | mk _ _ mv hf' _ => exact .inr ⟨mv.pool_eq.trans pool, hf'⟩
  obtain ⟨K, τ, q'⟩ := y
  rcases shape with bot | ⟨pool, z, hz⟩
  · exact .inl bot
  have thread : τ.pool.val t = some (Tree.node ⟨.inr .fork, (P, Q)⟩ κ, p) := by
    change τ.pool = σ.pool at pool
    rw [pool, ht, FMap.val_single_self]
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset
    (K ∪ supp z.1 ∪ τ.pool.dom ∪ τ.out.dom ∪ τ.th.dom ∪ z.2.2.2.dom)
  simp only [Finset.mem_union, not_or] at hi
  obtain ⟨⟨⟨⟨⟨hK, hw⟩, live⟩, out⟩, tab⟩, tok⟩ := hi
  obtain ⟨_, step⟩ := LocalOutcomes.fork_step (M := M) hz thread hp he hj live out (FMap.val_eq_none tab) tok
  exact .inr ⟨_, .mk hz step (Finset.disjoint_singleton_left.mpr fun h => (Finset.mem_union.mp h).elim hK hw),
    bot_step hb thread step⟩

end Proofs

namespace N7.Proofs

variable {A : Type} [DecidableEq A] [Infinite A] {D : Finset A} {n : ℕ}
  {E : Pool.Env A (Heap A) (Std.Fml A) (Val A)} {q : E.Q} {T : Tbl A (Heap A) (Std.Fml A)}
  {t : A} {o : Option (Std.Fml A)}
  {y : Finset A × Cfg A (Std.modelD16 A).sig (Heap A) (Std.Fml A) (Val A) × E.Q}

local notation "M" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "sem" => Std.Fml.sem

theorem never_returns (n : ℕ) (E : Pool.Env A (Heap A) (Std.Fml A) (Val A)) [MulAction (FinPerm A) E.Q]
    {D K q q' t T o σ} (he : Start E D T t emp o q)
    (hf : Fits sem (Cfg.one T t (wait n) emp o) (E.part q))
    (hr : (sys M sem E).Reach (D, Cfg.one T t (wait n) emp o, q) (K, σ, q')) :
    ∀ i x r, σ.pool.val i ≠ some (Tree.ret x, r) := by
  intro i x r hi
  have h := equiv_bot (A := A) (D := D) n
  have hg := GoodRev.reach hr (good_one_of_safeDRev h.1.safe (Finset.Subset.refl D) (stopOk_empty _) hf)
  exact (live_return (no_return n).returns (Finset.Subset.refl D) he (stopOk_empty _) hf hr hg.fits hi).2

theorem diverges (hf : Fits sem (Cfg.one T t (wait n) emp o) (E.part q))
    (hr : (sys M sem E).Reach (D, Cfg.one T t (wait n) emp o, q) y) :
    (sys M sem E).Div y := by
  rcases NaturalOrder.Proofs.fork_bottom (P := emptyF A) (Q := emptyF A) (t := t)
    rfl (Std.precise _) rfl (join_emp emp) rfl hf hr with hb | ⟨v, st, hb⟩
  · exact .of_bot hb
  · exact .of_step st (.of_bot hb)

theorem joint_bot (n : ℕ) :
    Order M sem {dead} (fun _ => ∅) D (wait n) ⊥ emp ∧
      Order M sem {dead} (fun _ => ∅) D ⊥ (wait n) emp := by
  obtain ⟨h, h'⟩ := equiv_bot (A := A) (D := D) n
  refine ⟨⟨h, ?_⟩, ⟨h', ?_⟩⟩
  · rintro E _ K q t T o _ _ _ hf _ rfl _ ⟨_, _, hr, _, hn, hd⟩
    rcases (diverges hf hr).unfold with hb | ⟨v, st, _⟩
    · exact (hn hb).elim
    · exact (hd v (.inl st)).elim
  · rintro E _ K q t T o _ _ _ _ _ rfl _ ⟨_, _, hr, _, hn, _⟩
    exact (hn ⟨t, emp, reach_keeps_bot hr (FMap.val_single_self ..)⟩).elim

theorem not_total (n : ℕ) :
    ¬ NoFault.RunTotal M sem Set.univ (fun _ => ∅) D (wait n) emp := by
  intro h
  obtain ⟨t, _⟩ := Infinite.exists_notMem_finset D
  let E := Pool.Env.still (Val A) (emp : Part A (Heap A) (Std.Fml A))
  have he : Start E (insert t D) Tbl.nil t emp none .unit :=
    start_still (by simp [supp_emp]) (Finset.mem_insert_self ..) (by simp [supp_emp])
  have hf : Fits sem (Cfg.one Tbl.nil t (wait n) emp none) (E.part .unit) :=
    ⟨_, fitsAt_one (join_emp emp)⟩
  have hn := (h E (insert t D) .unit t Tbl.nil none trivial
    (Finset.subset_insert ..) he (stopOk_empty _) hf .unit).1
  exact hn ⟨_, _, .refl _, diverges hf (.refl _)⟩

end N7.Proofs
end SSA.Refinement.NaturalOrder
