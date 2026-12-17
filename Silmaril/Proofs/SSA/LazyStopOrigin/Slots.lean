module

public import Silmaril.SSA.LazyStopOrigin.Defs
public import Silmaril.SSA.KrishnaswamiPoolLazyBack.Thread.PoolLazyBack.Defs
import Silmaril.Proofs.SSA.LazyStopOrigin.Run
import Silmaril.SSA.KrishnaswamiPoolSides.Thread.PoolSides.Thms

/- Independent Silmaril proof (2026-12-17) for the stop restriction in
   Neel Krishnaswami's ssa-v2, notes/concurrent/refinement.md §4.15 at
   acc83fbe422fbbfd473dd95b4902e70a8811e6bc. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.Pool.StopOrigin

open Nom SepAlg
open scoped Pointwise ProdAlg
universe u

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W Fml X : Type u} {S : ActSig.{u}}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {T T' : Tbl 𝔸 W Fml} {a : 𝔸} {Q : Fml}
  {σ σ' : Cfg 𝔸 S W Fml X} {g g' z z' p p' : Part 𝔸 W Fml}

open SSA.SC.Pool (tk tk_join tk_subset_supp)
namespace Proofs

private theorem move_ids {l : MvLbl 𝔸 W Fml X} (m : Move sem σ g l σ' g')
    (ids : σ.tok.dom ⊆ σ.pool.dom ∪ σ.out.dom) :
    σ'.tok.dom ⊆ σ'.pool.dom ∪ σ'.out.dom := by
  cases m with
  | quiet | node => exact ids
  | cont =>
    intro a ha
    simp only [Cfg.dropTok, Cfg.dropOut, FMap.dom_erase, Finset.mem_erase] at ha ⊢
    simpa [ha.1] using ids ha.2

variable [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W} {t : 𝔸} {B N D : Finset 𝔸}

private theorem step_ids (m : Step M sem σ g t B N σ')
    (ids : σ.tok.dom ⊆ σ.pool.dom ∪ σ.out.dom) :
    σ'.tok.dom ⊆ σ'.pool.dom ∪ σ'.out.dom := by
  intro a ha
  cases m <;>
    simp only [Cfg.withTbl, Cfg.setRest, Cfg.dropThr, Cfg.dropTok, Cfg.putOut, Cfg.setThr,
      Cfg.setTok, FMap.dom_erase, FMap.dom_insert, Finset.mem_union, Finset.mem_insert,
      Finset.mem_erase] at ha ⊢
  all_goals try first
    | exact (Finset.mem_union.mp (ids ha)).imp_left Or.inr
    | exact (Finset.mem_union.mp (ids ha.2)).imp_left (fun h => ⟨ha.1, h⟩)
  · rcases ha with eq | ha
    · exact .inl (.inr (.inl eq))
    · exact (Finset.mem_union.mp (ids ha)).imp_left (fun h => .inr (.inr h))
  · by_cases eq : a = t
    · exact .inr (.inl eq)
    · exact (Finset.mem_union.mp (ids ha)).imp (fun h => ⟨eq, h⟩) Or.inr

private theorem step_rest (m : Step M sem σ g t B N σ') (hf : FitsAt sem σ g z) :
    σ'.rest = σ.rest ∨
      ∃ Q p, NontrivialOrphan sem σ.toTbl z t Q ∧ p ∈ sem Q ∧ Join p σ.rest σ'.rest := by
  cases m with
  | @stopRest _ p _ R _ tok hp missing j =>
    by_cases eq : p = emp
    · subst p
      exact .inl (join_func j (join_comm (join_emp _)))
    · exact .inr ⟨R, p, ⟨missing, Cfg.tok_whole hf.prod tok, p, hp, eq⟩, hp, j⟩
  | base | fork | stop | ret | join | detach | newlock | acquire | release | destroy => exact .inl rfl

variable {E : Env 𝔸 W Fml X} {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}

theorem rest_invariant (A : Part 𝔸 W Fml → Prop) (hf : FitsAt sem s.2.1 (E.part s.2.2) z)
    (init : A s.2.1.rest)
    (closed : ∀ a Q p r v, NontrivialOrphan sem s.2.1.toTbl z a Q → p ∈ sem Q → A r → Join p r v → A v)
    (h : (sys M sem E).Reach s s') : A s'.2.1.rest := by
  induction h with
  | refl => exact init
  | tail path tr ih =>
    rcases tr with st | ⟨_, mv⟩
    · cases st with
      | mk fit m _ =>
        rcases step_rest m fit with e | ⟨R, p, ho, hp, j⟩
        · simpa only [e] using ih
        · exact closed _ _ _ _ _ (of_reach path hf fit ho) hp ih j
    · cases mv with | mk _ _ m _ _ => cases m <;> exact ih

theorem token_ids (h : (sys M sem E).Reach s s') (ids : s.2.1.tok.dom ⊆ s.2.1.pool.dom ∪ s.2.1.out.dom) :
    s'.2.1.tok.dom ⊆ s'.2.1.pool.dom ∪ s'.2.1.out.dom := by
  induction h with
  | refl => exact ids
  | tail _ tr ih =>
    rcases tr with st | ⟨_, mv⟩
    · cases st with | mk _ m _ => exact step_ids m ih
    · cases mv with | mk _ _ m _ _ => exact move_ids m ih

variable [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] [MulAction (FinPerm 𝔸) E.Q]
  {q : E.Q}

theorem slots_of_start (hF : TokNamed sem) {o : Option Fml} {c : Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Start E D T t p o q) (hf : Fits sem (Cfg.one T t c p o) (E.part q))
    (h : (sys M sem E).Reach (D, Cfg.one T t c p o, q) s') :
    s'.2.1.tok.dom ⊆ s'.2.1.pool.dom ∪ s'.2.1.out.dom ∧ SSA.V2a3fbcd1.SC.Pool.tkn s'.2.1.rest ⊆ D := by
  obtain ⟨z, fit⟩ := hf
  refine ⟨token_ids h (by cases o <;> simp [Cfg.one, tokOne]), ?_⟩
  refine rest_invariant (fun v => tk v ⊆ D) fit (by change (∅ ∪ ∅ ∪ ∅ : Finset 𝔸) ⊆ D; simp) ?_ h
  intro a Q p r v ho hp hr j
  rw [tk_join j]
  exact Finset.union_subset ((tk_subset_supp p).trans ((hF Q p hp).trans
    (tok_support (start_support hs fit) ho.token))) hr

end Proofs

end SSA.Pool.StopOrigin
