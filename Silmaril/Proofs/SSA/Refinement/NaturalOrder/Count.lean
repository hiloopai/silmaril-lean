module

public import Silmaril.SSA.Refinement.NaturalOrder.Counter
public import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Replay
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

/-- The private steps preserve the stage. At the parent's return,
pool safety takes over with the exact post, even through collection. -/
private def Invariant (l t : A) (D : Finset A) (σ : Config A) (g : Resources A) : Prop :=
  (∃ T o n, Stage T l t o σ n) ∨ KeptRev M sem t (exactPost l) D σ g

variable {E : Pool.Env A (Heap A) (Std.Fml A) (Val A)}
  {x y : Finset A × Config A × E.Q}

private theorem invariant_step (h : Invariant l t x.1 x.2.1 (E.part x.2.2)) (hs : (sys M sem E).step x y) :
    Invariant l t y.1 y.2.1 (E.part y.2.2) := by
  rcases h with ⟨T, o, n, h⟩ | h
  · cases hs with
    | @mk D σ τ q i B N z hf st hd =>
      change Stage T l t o σ n at h
      by_cases hn : n = 0
      · subst n
        obtain rfl := h.zero
        have ret : (M).SafeDRev sem (exactPost l) (fun _ => ∅) D (result l) (part l (.num 2)) :=
          Machine.safeD_retRev (fun π _ => Tree.smul_ret π _) rfl
        exact .inr ((kept_oneD16 ⟨_, hf⟩ ret).sys_step (fun _ _ _ => Set.Subset.rfl) (.mk hf st hd))
      · obtain ⟨_, _, h'⟩ := h.step hn st
        exact .inl ⟨_, _, _, h'⟩
  · exact .inr (h.sys_step (fun _ _ _ => Set.Subset.rfl) hs)

private theorem invariant_move {b} (h : Invariant l t x.1 x.2.1 (E.part x.2.2))
    (hm : (sys M sem E).move x b y) : Invariant l t y.1 y.2.1 (E.part y.2.2) := by
  rcases h with ⟨T, o, n, h⟩ | h
  · cases hm with
    | mk hf _ mv _ _ =>
      obtain ⟨_, h', _⟩ := h.move hf mv
      exact .inl ⟨_, _, _, h'⟩
  · exact .inr (h.sys_move (fun _ _ _ => Set.Subset.rfl) hm)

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
  have h := invariant_reach (l := l) (t := t) (.inl ⟨T, o, 17, .start⟩) hr
  rcases h with ⟨T', o', n, h⟩ | post
  · change Stage T' l t o' σ n at h
    cases h with
    | start | read | write | done => cases hi
    | active _ _ _ sh => rw [sh.out] at hi; cases hi
  · exact post.out i x p hi

end SSA.Refinement.NaturalOrder.N8.Proofs
