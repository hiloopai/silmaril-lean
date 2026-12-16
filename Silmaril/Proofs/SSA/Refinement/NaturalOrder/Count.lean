module

public import Silmaril.SSA.Refinement.NaturalOrder.Counter
public import Silmaril.Proofs.SSA.Refinement.NaturalOrder.ParentStep
import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Steps
import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Interference
import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Support
import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLoopCong4.Thms

/-! Standard-model calculations for Neel Krishnaswami's *ssa-v2* §§N6–N8.
The singleton and handle arguments adapt Silmaril's `Refinement.Outbox.N5`. -/

public section
noncomputable section

namespace SSA.Refinement.NaturalOrder.N8.Proofs

open Nom SepAlg Pool
open Outbox.N5 (part occupied Resources)
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {D : Finset A} {l : A} {P : Finset A → Set (Val A × Resources A)}
  {Sp : Finset A → Set (Resources A)}

local notation "M" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "sem" => Std.Fml.sem
local notation "Tsig" => thrSigF A (Std.Fml A) (Ref.ModelD16.sig (Std.modelD16 A))

variable {σ τ : Config A} {a i j t : A} {k k' : Count A} {u v : ℕ}
  {g z : Resources A} {B N : Finset A}

private abbrev exactPost (l : A) : Finset A → Set (Val A × Resources A) :=
  fun _ => {(.num 2, part l (.num 2))}

private theorem read_two (hl : l ∈ D) :
    (M).SafeDRev sem (exactPost l) (fun _ => ∅) D (read l Tree.ret) (part l (.num 2)) := by
  refine NaturalOrder.Proofs.safe_read ?_ fun _ _ _ =>
    Machine.safeD_retRev (fun π _ => Tree.smul_ret π _) rfl
  intro π h
  rw [smul_read π l Tree.ret Tree.ret (Tree.smul_ret π), h l hl]

private theorem empty_out (h : KeptRev M sem t P D σ g) (ht : t ∈ σ.pool.dom) :
    ∀ i, σ.out.val i = none := by
  intro i
  cases hi : σ.out.val i with
  | none => rfl
  | some p =>
    have eq := (h.out i p.1 p.2 hi).1
    subst i
    exact (Finset.disjoint_left.mp h.good.fits.choose_spec.out ht (FMap.mem_dom_of_eq_some hi)).elim

private theorem active_step (h : Active σ l t) (hs : Step M sem σ g i B N τ) :
    Active τ l t ∨ τ.pool.val t = some (read l Tree.ret, part l (.num 2)) := by
  obtain ⟨a, k, I, hl, phase, cover⟩ := h
  by_cases e : i = t
  · subst i; exact phase.parent hl cover hs
  · have hi : i ∈ I := by
      by_contra hn
      exact FMap.not_mem_dom_iff.mpr (cover i e hn) hs.mem_pool
    exact .inl (phase.child hl cover hi hs)

/-- At destruction the private count becomes an ordinary exact read
precondition. Pool safety then propagates the exact post even through
environment moves that collect the return. -/
private def Invariant (l t : A) (D : Finset A) (σ : Config A) (g : Resources A) : Prop :=
  l ∈ D ∧ KeptRev M sem t (fun _ => Set.univ) D σ g ∧
    ((σ.pool.val t = some (wide l, part l (.num 0)) ∧ Covers σ t ∅) ∨
      Active σ l t ∨ KeptRev M sem t (exactPost l) D σ g)

variable {E : Pool.Env A (Heap A) (Std.Fml A) (Val A)}
  {x y : Finset A × Config A × E.Q}

private theorem invariant_step (h : Invariant l t x.1 x.2.1 (E.part x.2.2)) (hs : (sys M sem E).step x y) :
    Invariant l t y.1 y.2.1 (E.part y.2.2) := by
  obtain ⟨hl, hk, h⟩ := h
  have kept := hk.sys_step (fun _ _ _ => Set.Subset.rfl) hs
  cases hs with
  | @mk D σ τ q i B N z hf st hd =>
    have hl' : l ∈ D ∪ N ∪ supp z.1 := Finset.mem_union_left _ (Finset.mem_union_left _ hl)
    refine ⟨hl', kept, .inr ?_⟩
    rcases h with ⟨ht, hc⟩ | h | h
    · have eq : i = t := by
        by_contra hn
        exact FMap.not_mem_dom_iff.mpr (hc i hn (by simp)) st.mem_pool
      subst i
      exact .inl (start_step st ht hc)
    · rcases active_step h st with h | ht
      · exact .inl h
      · have hg := kept.good.only_setThr ht (read_two hl')
        rw [Cfg.setThr_self ht] at hg
        refine .inr ⟨hg, fun i x p hi => ?_⟩
        rw [empty_out kept (FMap.mem_dom_of_eq_some ht)] at hi
        cases hi
    · exact .inr (h.sys_step (fun _ _ _ => Set.Subset.rfl) (.mk hf st hd))

private theorem invariant_move {b} (h : Invariant l t x.1 x.2.1 (E.part x.2.2))
    (hm : (sys M sem E).move x b y) : Invariant l t y.1 y.2.1 (E.part y.2.2) := by
  obtain ⟨hl, hk, h⟩ := h
  have kept := hk.sys_move (fun _ _ _ => Set.Subset.rfl) hm
  cases hm with
  | mk hf act mv hf' hd =>
    refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hl), kept, ?_⟩
    rcases h with ⟨ht, hc⟩ | h | h
    · exact .inl ⟨mv.pool_eq.symm ▸ ht, fun i hi he => mv.pool_eq.symm ▸ hc i hi he⟩
    · have live := h.choose_spec.choose_spec.choose_spec.2.1.live
      exact .inr (.inl (h.move hf (empty_out hk live) mv))
    · exact .inr (.inr (h.sys_move (fun _ _ _ => Set.Subset.rfl) (.mk hf act mv hf' hd)))

private theorem invariant_reach (h : Invariant l t x.1 x.2.1 (E.part x.2.2)) (hr : (sys M sem E).Reach x y) :
    Invariant l t y.1 y.2.1 (E.part y.2.2) := by
  induction hr with
  | refl => exact h
  | tail _ h' ih =>
    rcases h' with hs | ⟨_, hm⟩
    · exact invariant_step ih hs
    · exact invariant_move ih hm

theorem runs (hl : l ∈ D) :
    Outbox.Valid M sem (fun _ => {(.num 2, part l (.num 2))}) (fun _ => ∅)
      D (wide l) (part l (.num 0)) := by
  refine Outbox.valid_of_returns monotone_const (safe hl) ?_
  intro E _ K q t T o hd _ _ hf K' σ q' hr i x p hi
  have hk := kept_oneD16 hf (safe (hd hl))
  have h := invariant_reach (l := l) (t := t) ⟨hd hl, hk, .inl
    ⟨FMap.val_single_self .., fun j hn _ => FMap.val_single_of_ne hn _⟩⟩ hr
  rcases h with ⟨_, hk', ⟨ht, _⟩ | ⟨_, _, _, _, ph, _⟩ | post⟩
  · rw [empty_out hk' (FMap.mem_dom_of_eq_some ht)] at hi
    cases hi
  · rw [empty_out hk' ph.live] at hi
    cases hi
  · exact post.out i x p hi

end SSA.Refinement.NaturalOrder.N8.Proofs
