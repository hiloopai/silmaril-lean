module

public import Silmaril.SSA.Refinement.NoFault.Bridge.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolResume.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolSeq.Thms

/-! Resumption for Neel Krishnaswami’s SC pools. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.Context.Proofs

universe u

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A Y : Type u} [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}
  {E : Pool.Env 𝔸 W Fml Y}

section Simulation

variable {U V : Type*} {L : Sys U} {R : Sys V} {H : U → V → Prop} {μ : U → ℕ}
  {x : U} {y : V}

private theorem nonbottom (sim : L.WSim R H μ) (rel : H x y) (dead : R.Dead y) : ¬ L.bot x := by
  intro bottom
  obtain ⟨_, steps, atBot⟩ := sim.bot _ _ rel bottom
  rcases steps.cases_head with rfl | ⟨_, st, _⟩
  · exact dead.1 atBot
  · exact dead.2 _ (.inl st)

/-- A weak simulation may stutter on the way to a dead state, but only finitely often. -/
theorem normalize_dead {x : U} (sim : L.WSim R H μ) (rel : H x y) (dead : R.Dead y) :
    ∃ x', L.SReach x x' ∧ H x' y ∧ L.Dead x' := by
  by_cases h : ∃ z, L.step x z
  · obtain ⟨z, st⟩ := h
    rcases sim.step _ _ _ rel st with ⟨_, _, go, _⟩ | ⟨r, lt⟩
    · exact (dead.2 _ (.inl go)).elim
    · obtain ⟨x', path, same, hd⟩ := normalize_dead sim r dead
      exact ⟨x', path.head st, same, hd⟩
  · refine ⟨x, .refl, rel, nonbottom sim rel dead, ?_⟩
    rintro _ (st | ⟨b, mv⟩)
    · exact h ⟨_, st⟩
    · obtain ⟨b', _, go, _⟩ := sim.move _ _ _ _ rel mv
      exact dead.2 _ (.inr ⟨b', go⟩)
termination_by μ x

theorem reflect_dead (sim : L.WSim R H (fun _ => 0)) (rel : H x y) (dead : R.Dead y) :
    L.Dead x := by
  obtain ⟨_, path, _, hd⟩ := normalize_dead sim rel dead
  rcases path.cases_head with rfl | ⟨_, st, _⟩
  · exact hd
  · rcases sim.step _ _ _ rel st with ⟨_, _, go, _⟩ | ⟨_, lt⟩
    · exact (dead.2 _ (.inl go)).elim
    · exact (Nat.lt_irrefl 0 lt).elim

end Simulation

variable {Z : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
  {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}
  {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}

theorem empty_pending (rel : BRel sem E d v u) (fit : Fits sem v.2.1 v.2.2.2.1)
    (hd : (W3r M sem E d).joined.Dead v) : v.2.1.out.dom = ∅ := by
  obtain ⟨K, σ, σ₂, g, q⟩ := v
  obtain ⟨τ, ρ, undo, pr, pair, _⟩ := rel
  cases pair with
  | mk split side whole _ _ =>
    obtain ⟨z, hz⟩ := fit
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨x, p, out, _, live, _⟩ := undo.pend i hi
    obtain ⟨_, ent, _⟩ := pr.thr live
    have np := FMap.not_mem_dom_iff.mpr (split.pool.right_none ent)
    have no : i ∉ σ₂.out.dom := fun e => Finset.disjoint_left.mp whole.choose_spec.out
      (FMap.mem_dom_of_eq_some (split.pool.left ent)) (split.out_sub_right e)
    have nt := split.tokR i (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some ent))
    obtain ⟨p', g', hp, hj⟩ := Cfg.cont_exists hz.prod out
    have other := Cfg.bigJoin_resume (c := d x) side np nt (show Join p (optTok W i (σ.tok.val i)) p' from hp) hj
    have next : Fits sem ((σ.dropOut i).dropTok i) g' :=
      ⟨z, Cfg.bigJoin_cont hz.prod out hp hj, hz.agree, hz.good, hz.out.mono_right (Finset.erase_subset ..)⟩
    have action : (W3r M sem E d).b (K, σ, σ₂, g, q)
        (K ∪ ∅ ∪ supp z.1, (σ.dropOut i).dropTok i, (σ₂.setThr i (d x) p).putTok i (σ.tok.val i), g', q) :=
      EMove.mk hz (RsThr.resume np no other) (Move.cont out hp hj) next (Finset.disjoint_empty_left _)
    exact hd.2 _ (.inl (.inr action))

end SSA.Refinement.Context.Proofs
