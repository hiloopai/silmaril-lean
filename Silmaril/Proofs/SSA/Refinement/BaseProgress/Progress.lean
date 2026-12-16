module

public import Silmaril.SSA.Refinement.DeterministicPools.Thms
public import Silmaril.SSA.KrishnaswamiB387.Conc.Local.Thms

/-!
# Internal progress after an arbitrary finite open run

Independent proofs for **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §§4.4, 4.8. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Refinement.BaseProgress.Proofs

universe u

open Nom Pool LocalOutcomes
open scoped ProdAlg

variable {A F X : Type u} [DecidableEq A] [Nominal A F] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Ret k)]
  {c : Tree (thrSigF A F S).R X}

section Trees
variable [∀ k, Nominal A (S.Arg k)] [Nominal A X]

/-- If every action is a base action, the first segment encodes the
entire tree. No subtree of the cut suspends at a thread node. -/
theorem acts_base_iff :
    Machine.Acts (fun a => Sum.isLeft a.kind) c ↔ ∃ b : Tree S.R X, c = Tree.thrF b := by
  constructor
  · intro h
    let proj (y : Tree (thrSigF A F S).R X) : Tree S.R X :=
      (Tree.cut y).bind (Sum.elim Tree.ret (fun _ => ⊥))
    refine ⟨proj c, Tree.eq_of_bisim
      (fun y z => Machine.Acts (fun a => Sum.isLeft a.kind) y ∧ z = Tree.thrF (proj y))
      ?_ ⟨h, rfl⟩⟩
    rintro y _ ⟨hy, rfl⟩
    rcases Tree.thr_cases y with rfl | ⟨x, rfl⟩ | ⟨k, v, f, rfl⟩ | ⟨k, v, f, rfl⟩
    · left
      simp only [proj, Tree.cut_bot, Tree.bot_bind, Tree.thrF_bot]
    · left
      simp only [proj, Tree.cut_ret, Tree.ret_bind, Sum.elim_inl, Tree.thrF_ret]
    · right; right; right
      refine ⟨⟨.inl k, v⟩, f, fun r => Tree.thrF (proj (f r)), rfl, ?_, fun r => ⟨hy.node.2 r, rfl⟩⟩
      simp only [proj, Tree.cut_node, Tree.bind_node, Tree.thrF_node_mk]
    · cases hy.node.1
  · rintro ⟨b, rfl⟩
    exact Machine.acts_thrF (fun _ => rfl) b

end Trees

variable [Infinite A] {W : Type u} [NomSepAlg A W]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D : Finset A} {p : Part A W F} {E : Pool.Env A W F X}
  {t : A} {q : E.Q} {T : Tbl A W F} {o : Option F} {b : Tree S.R X}
  {v : Finset A × Cfg A S W F X × E.Q}

theorem enabled (h0 : ∀ a w, M.step a w ≠ some ∅)
    (fit : Fits sem (Cfg.one T t (Tree.thrF b) p o) (E.part q))
    (run : (sys M sem E).Reach (D, Cfg.one T t (Tree.thrF b) p o, q) v)
    (nf : ¬ LocalFault M sem v.1 v.2.1) (live : v.2.1.pool.dom ≠ ∅) (nb : ¬ v.2.1.AtBot) :
    ∃ w, (sys M sem E).step v w := by
  obtain ⟨K, σ, r⟩ := v
  obtain ⟨⟨z, hz⟩, shape⟩ := DeterministicPools.reached_base fit run
  obtain ⟨U, d, h, rfl⟩ := shape.resolve_left live
  have hit : (Cfg.one U t (Tree.thrF d) (h, p.2) o).pool.val t = some (Tree.thrF d, (h, p.2)) :=
    FMap.val_single_self ..
  have safe := fun bad => nf ⟨_, _, _, hit, bad⟩
  have off := fun (e : Tree.thrF (𝔸 := A) (Fml := F) d = ⊥) => nb ⟨t, (h, p.2), hit.trans (by rw [e])⟩
  have nw : ¬ Waits M (Cfg.one U t (Tree.thrF d) (h, p.2) o) z.1 (Tree.thrF d) := by
    rintro ⟨⟨k | k, x⟩, κ, eq, wait⟩
    · exact h0 _ _ wait
    · have base : Machine.Acts (fun a => Sum.isLeft a.kind) (Tree.thrF (𝔸 := A) (Fml := F) d) :=
        Machine.acts_thrF (fun _ => rfl) d
      rw [eq] at base
      cases base.node.1
  obtain ⟨_, _, _, st, fresh⟩ := (canStep_iff hz hit safe (K ∪ supp z.1)).mpr ⟨off, nw⟩
  exact ⟨_, .mk hz st fresh⟩

end SSA.Refinement.BaseProgress.Proofs
