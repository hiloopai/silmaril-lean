module

public import Silmaril.SSA.Refinement.SchedulerAdequacy.Defs
import Silmaril.Proofs.SSA.Refinement.SchedulerAdequacy.Names

/-! Principal returns from Neel Krishnaswami’s path condition for forks,
including nested and detached children and environment collections.
See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Refinement.SchedulerAdequacy

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 W Fml X : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D D' : Finset 𝔸} {σs σs' : St 𝔸 S X} {w w' : W} {σ σ' : Cfg 𝔸 S W Fml X}

namespace Proofs

variable {E : Pool.Env 𝔸 W Fml X} {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml}

private def Head (t₀ t : 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X) : Prop :=
  Tree.ChildStops c ∧ (t ≠ t₀ → Tree.NoRet c)

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] [Nominal 𝔸 X]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
private theorem advance {t : 𝔸} {a : (thrSigF 𝔸 Fml S).Act}
    {κ : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R X}
    (h : Head t₀ t (Tree.node a κ)) (b : (thrSigF 𝔸 Fml S).R a) : Head t₀ t (κ b) :=
  ⟨h.1.sub b, fun ne => (h.2 ne).sub b⟩

private def Principal (t₀ : 𝔸) (σ : Cfg 𝔸 S W Fml X) : Prop :=
  Live (Head t₀) σ.pool ∧ σ.out.dom ⊆ {t₀}

omit [Nominal 𝔸 X] [∀ k, Nominal 𝔸 (S.Arg k)] in
private theorem principal_step {t : 𝔸} {B N : Finset 𝔸}
    (h : Principal t₀ σ) (st : Step M sem σ g t B N σ') : Principal t₀ σ' := by
  obtain ⟨live, out⟩ := h
  cases st with
  | @ret x p ht =>
    have main : t = t₀ := by
      by_contra ne
      exact ((live _ _ _ ht).2 ne).ne_ret x rfl
    exact ⟨live_erase live, Finset.insert_subset (by simp [main]) out⟩
  | stop | stopRest => exact ⟨live_erase live, out⟩
  | fork ht _ _ _ _ _ _ _ _ =>
    have parent := live _ _ _ ht
    exact ⟨live_insert (live_insert live ⟨parent.1.sub _, fun _ => parent.1.child⟩)
      (advance parent _), out⟩
  | base ht _ _ _ _ | join ht _ | detach ht _ | newlock ht _ | acquire ht _ | release ht _ | destroy ht _ =>
    exact ⟨live_insert live (advance (live _ _ _ ht) _), out⟩

omit [Nominal 𝔸 X] [∀ k, Nominal 𝔸 (S.Arg k)] in
private theorem principal_reach (h : Principal t₀ u.2.1) (path : (sys M sem E).Reach u v) :
    Principal t₀ v.2.1 := by
  induction path with
  | refl => exact h
  | tail _ tr ih =>
    rcases tr with step | ⟨_, move⟩
    · cases step with | mk _ st _ => exact principal_step ih st
    · cases move with
      | mk _ _ act _ _ =>
        cases act with
        | quiet | node => exact ih
        | cont => exact ⟨ih.1, (Finset.erase_subset _ _).trans ih.2⟩

omit [Nominal 𝔸 X] [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem childStops_out {T : Tbl 𝔸 W Fml} {o : Option Fml} {q : E.Q}
    (hc : Tree.ChildStops c) (path : (sys M sem E).Reach (D, Cfg.one T t₀ c k o, q) v) :
    v.2.1.out.dom ⊆ {t₀} := by
  have start : Principal t₀ (Cfg.one T t₀ c k o) := by
    refine ⟨fun t d p h => ?_, Finset.empty_subset _⟩
    obtain rfl : t = t₀ := Finset.mem_singleton.mp (FMap.mem_dom_of_eq_some h)
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj ((FMap.val_single_self ..).symm.trans h))
    exact ⟨hc, fun ne => (ne rfl).elim⟩
  exact (principal_reach start path).2

omit [Nominal 𝔸 X] [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem noToken_reach (ht : t₀ ∈ u.1) (hn : t₀ ∉ u.2.1.tok.dom) (path : (sys M sem E).Reach u v) :
    t₀ ∈ v.1 ∧ t₀ ∉ v.2.1.tok.dom := by
  induction path with
  | refl => exact ⟨ht, hn⟩
  | tail _ tr ih =>
    rcases tr with step | ⟨_, move⟩
    · cases step with
      | mk _ st hd =>
        refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ ih.1), ?_⟩
        have fresh := Finset.disjoint_right.mp hd (Finset.mem_union_left _ ih.1)
        cases st with
        | fork =>
          simp only [Cfg.setTok, Cfg.setThr, Cfg.withTbl, FMap.dom_insert, Finset.mem_insert,
            not_or, Finset.mem_singleton] at *
          exact ⟨fresh, ih.2⟩
        | stop | stopRest => exact fun h => ih.2 (Finset.mem_of_mem_erase h)
        | base | ret | join | detach | newlock | acquire | release | destroy => exact ih.2
    · cases move with
      | mk _ _ act _ _ =>
        refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ ih.1), ?_⟩
        cases act with
        | quiet | node => exact ih.2
        | cont => exact fun h => ih.2 (Finset.mem_of_mem_erase h)

omit [Nominal 𝔸 X] [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem okAt_iff {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (h : t₀ ∉ σ.tok.dom) :
    OkAt M sem Q Sp t₀ D σ ↔ ¬ LFault M sem D σ ∧
      ∀ t x p, σ.out.val t = some (x, p) → t = t₀ ∧ (x, p) ∈ Q D := by
  refine ⟨fun ok => ⟨ok.nofault, ok.out⟩, fun ⟨nf, out⟩ => ⟨nf, out, ?_⟩⟩
  intro κ p here
  exact (nf ⟨t₀, _, _, here, .stop rfl (fun _ tok => (h (FMap.mem_dom_of_eq_some tok)).elim)⟩).elim

end Proofs

end SSA.Refinement.SchedulerAdequacy
