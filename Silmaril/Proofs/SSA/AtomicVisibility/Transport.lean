module

public import Silmaril.Proofs.SSA.AtomicVisibility.Change

public section

namespace SSA.AtomicVisibility.Proofs

open Nom SepAlg RAV RAV.Atomic
open scoped ProdAlg

variable {A Fam Fml X : Type} [DecidableEq A] [Infinite A] [Nominal A Fam] [Nominal A Fml]

variable {S : ActSig.{0}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {σ σ' : St A S X} {vs vs' : Views A} {d d' : WData A S (CMem A Fam) Fml X}
  {r r' : Reserve A Fam Fml}

variable {i : Thr A} {l : A} {U V : RA.View A} {p x : APart A Fam Fml}
  {c : Tree (thrSigF A Fml S).R X}

theorem actor (hi : i ∈ σ.threads) (b : Bears p V l U) :
    PoolBears (σ.setTree i (Tree.forget c)) (vs.setView i V)
      ((d.setThr i c p).setX x) l U := by
  refine .inl ⟨i, by rwa [St.threads_setTree], ?_⟩
  simpa only [WData.setThr, WData.setX, Function.update_self, Views.view_setView_self] using b

theorem others (b : PoolBears σ vs d l U) :
    Bears (d.pt i) (vs.view i) l U ∨
      PoolBears (σ.setTree i (Tree.forget c)) (vs.setView i V)
        ((d.setThr i c p).setX x) l U := by
  rcases b with ⟨j, hj, b⟩ | ⟨k, hk, b⟩
  · by_cases e : j = i
    · subst j
      exact .inl b
    · refine .inr (.inl ⟨j, by rwa [St.threads_setTree], ?_⟩)
      simpa only [WData.setThr, WData.setX, Function.update_of_ne e,
        Views.view_setView_of_ne _ e] using b
  · refine .inr (.inr ⟨k, by rwa [St.lk_setTree], ?_⟩)
    simpa only [WData.setThr, WData.setX, Views.lock_setView] using b

theorem same_cells (hi : i ∈ σ.threads) (grow : vs.view i ≤ V) (eq : p.1.2 = (d.pt i).1.2) :
    Transport σ vs d r (σ.setTree i (Tree.forget c)) (vs.setView i V)
      ((d.setThr i c p).setX x) r := by
  refine .keep fun l U b => ?_
  rcases others (i := i) (c := c) (p := p) (x := x) (V := V) b with ⟨s, le⟩ | b
  · exact actor hi ⟨by rw [eq]; exact s, le.trans grow⟩
  · exact b

theorem transport (h : Covered σ vs d r) (step : Transport σ vs d r σ' vs' d' r') :
    Covered σ' vs' d' r' := by
  cases step with
  | keep move =>
    intro l hist live t e msg
    obtain ⟨ts, b⟩ := h l hist live t e msg
    exact ⟨ts, b.imp_left (move l e.2)⟩
  | @act i c p V x _ hi grow ch =>
    intro l hist live t e msg
    rcases messages ch live msg with ⟨h₀, live₀, msg₀⟩ | ⟨ts, b⟩
    · obtain ⟨ts, b | b⟩ := h l h₀ live₀ t e msg₀
      · rcases others (i := i) (c := c) (p := p) (x := x) (V := V) b with b | b
        · exact ⟨ts, (route ch grow live.1 (.inl b)).imp_left (actor hi)⟩
        · exact ⟨ts, .inl b⟩
      · exact ⟨ts, (route ch grow live.1 (.inr b)).imp_left (actor hi)⟩
    · exact ⟨ts, b.imp_left (actor hi)⟩

end SSA.AtomicVisibility.Proofs
