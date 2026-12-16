module

public import Silmaril.Proofs.SSA.Refinement.DeterministicPools.Base
public import Silmaril.SSA.ClosedPoolSafety.Segments.Thms

/-!
# Project steps and divergence of a singleton onto its owned state

For **Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md`
§4.5(iii). A persistent action can repeat a framed step in the empty frame.
An observer move before return changes neither the residual nor its part.
-/

public section

namespace SSA.Refinement.DeterministicPools.Proofs

universe u

open Nom Pool
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {s D : Finset A} {p : Part A W F} {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q]
  {t : A} {q : E.Q} {T : Tbl A W F} {o : Option F}
  {Sp : Finset A → Set (Part A W F)}
  {c : Tree (thrSigF A F S).R X} {b : Tree S.R X}

variable (hW : NomSepAlg.W1 A W) (hM : Machine.Acts M.PersAct b) (hE : M.Equivariant)
  (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))

variable {u v : State S E}

include hW hM in
private theorem project (known : Known E D (Cfg.one T t (Tree.thrF b) p o) q)
    (nf : ¬ M.Faults b p.1) (st : (sys M sem E).step (D, Cfg.one T t (Tree.thrF b) p o, q) v) :
    v.2.1.pool.dom = ∅ ∨ ∃ B d h, M.Step b p.1 B d h ∧
      v.2.1 = Cfg.one T t (Tree.thrF d) (h, p.2) o := by
  have support : Supports (↑D : Set A) b :=
    supports_base (Cfg.supports_thr known.pool (FMap.val_single_self ..)).2.1
  cases st with
  | @mk _ _ _ _ i B N z _ step fresh =>
    obtain rfl : i = t := Finset.mem_singleton.mp step.mem_pool
    rcases Tree.cases b with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
    · rw [Tree.thrF_bot] at step
      exact (step.not_bot (FMap.val_single_self ..)).elim
    · rw [Tree.thrF_ret] at step
      obtain ⟨_, _, rfl⟩ := step.ret_inv (FMap.val_single_self ..)
      exact .inl (by rw [Cfg.one_dropThr_putOut]; rfl)
    · rw [Tree.thrF_node] at step
      obtain ⟨g, z', y, w, h, _, join, ⟨O, act, mem, sub, dis⟩, join', _, rfl⟩ :=
        step.base_inv (FMap.val_single_self ..)
      have whole : M.Step (Tree.node a κ) z'.1 B (κ y) w :=
        ⟨a, κ, O, y, rfl, act, mem, sub, ⟨D, support, fresh.mono_right Finset.subset_union_left⟩, dis, rfl⟩
      have pers := Machine.persInv_acts (X := X) hW (𝒜 := M.PersAct) (fun _ h => h)
      exact .inr ⟨B, κ y, h, pers.step_alone ⟨hM, nf⟩ join.1 whole join',
        by rw [Cfg.one_setThr']⟩

include hW hM in
theorem residual (known : Known E D (Cfg.one T t (Tree.thrF b) p o) q)
    (nf : ¬ M.Faults b p.1) (run : (sys M sem E).Reach (D, Cfg.one T t (Tree.thrF b) p o, q) v) :
    v.2.1.pool.dom = ∅ ∨ ∃ U d h, v.2.1 = Cfg.one U t (Tree.thrF d) (h, p.2) o ∧
      M.Reaches b p.1 d h ∧ ¬ M.Faults d h := by
  induction run with
  | refl => exact .inr ⟨T, b, p.1, rfl, .refl .., nf⟩
  | @tail u v pre tr ih =>
    obtain ⟨K, σ, r⟩ := u
    rcases ih with he | ⟨U, d, h, rfl, reach, safe⟩
    · rcases tr with st | ⟨_, mv⟩
      · exact (empty_step he st).elim
      · exact .inl ((congrArg FMap.dom (move_pool mv)).trans he)
    rcases tr with st | ⟨_, mv⟩
    · rcases project hW (ClosedPoolSafety.acts_of_reaches hM reach) (Known.reach hW pre known) safe st with he | ⟨_, e, h', step, eq⟩
      · exact .inl he
      exact .inr ⟨U, e, h', eq, reach.tail step, fun f => safe (Machine.Halts.step step f)⟩
    · cases mv with
      | mk _ _ act _ _ =>
        obtain ⟨U', eq, _⟩ := move_out act
        exact .inr ⟨U', d, h, eq, reach, safe⟩

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] [MulAction (FinPerm A) E.Q] in
private theorem empty_no_div (he : u.2.1.pool.dom = ∅) (dv : (sys M sem E).Div u) : False := by
  rcases dv.unfold with ⟨i, _, hit⟩ | ⟨_, st, _⟩
  · exact Finset.notMem_empty i (he ▸ FMap.mem_dom_of_eq_some hit)
  · exact empty_step he st

include hW hM in
private theorem project_div (kn : Known E D (Cfg.one T t (Tree.thrF b) p o) q)
    (nf : ¬ M.Faults b p.1) (dv : (sys M sem E).Div (D, Cfg.one T t (Tree.thrF b) p o, q)) :
    M.Diverges b p.1 := by
  refine ⟨fun d h => Machine.Acts M.PersAct d ∧ ¬ M.Faults d h ∧ ∃ K r,
    Known E K (Cfg.one T t (Tree.thrF d) (h, p.2) o) r ∧
    (sys M sem E).Div (K, Cfg.one T t (Tree.thrF d) (h, p.2) o, r), ⟨hM, nf, D, q, kn, dv⟩, ?_⟩
  rintro d h ⟨acts, safe, K, r, known, div⟩
  rcases div.unfold with ⟨i, _, hit⟩ | ⟨⟨K', σ, r'⟩, st, next⟩
  · obtain rfl : i = t := Finset.mem_singleton.mp (FMap.mem_dom_of_eq_some hit)
    have eq := (FMap.val_single_self ..).symm.trans hit
    exact .inl (Tree.thrF_eq_bot.mp (congrArg Prod.fst (Option.some.inj eq)))
  rcases project hW acts known safe st with he | ⟨B, e, h', step, rfl⟩
  · exact (empty_no_div he next).elim
  have nextActs := ClosedPoolSafety.acts_of_reaches acts (Machine.Reaches.step step (.refl ..))
  exact .inr ⟨B, e, h', step, nextActs, fun f => safe (Machine.Halts.step step f), K', r',
    Known.step hW known st, next⟩

include hW hM in
theorem diverges_alone (known : Known E D (Cfg.one T t (Tree.thrF b) p o) q)
    (nf : ¬ M.Faults b p.1) {r : E.Q} (dv : DivAt M sem E D (Cfg.one T t (Tree.thrF b) p o) q r) :
    M.Diverges b p.1 := by
  obtain ⟨K, σ, run, div⟩ := dv
  rcases residual hW hM known nf run with he | ⟨U, d, h, rfl, reach, safe⟩
  · exact (empty_no_div he div).elim
  exact reach.diverges (project_div hW (ClosedPoolSafety.acts_of_reaches hM reach) (Known.reach hW run known) safe div)

end SSA.Refinement.DeterministicPools.Proofs
