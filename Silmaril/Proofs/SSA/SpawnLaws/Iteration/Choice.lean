module

public import Silmaril.SSA.SpawnLaws.Iteration.Defs

public section

namespace Silmaril.SSA.SpawnLaws.Proofs

universe u

open _root_.SSA Nom Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X X' Y Y' : Type u}

attribute [local instance] Machine.instNominalPUnit

variable (s : M.Sched)

open Classical in
private theorem again_eq :
    chooseAgain s = Tree.node s.ch (fun b => if b = s.l then Tree.ret .unit else chooseAgain s) := by
  conv_lhs => unfold chooseAgain; rw [Tree.dagger_fix, Tree.bind_node]
  congr 1
  funext b
  by_cases h : b = s.l <;> simp only [h, ↓reduceIte, Tree.ret_bind, Sum.elim_inl, Sum.elim_inr]
  rfl

private theorem again_supported : Tree.FinSupp 𝔸 (chooseAgain s) := by
  classical
  refine ⟨∅, fun π _ => ?_⟩
  unfold chooseAgain
  apply Tree.smul_dagger (x := PUnit.unit)
  intro u
  rw [Tree.smul_node_fixed π (s.fix_ch π)]
  congr 1
  funext b
  rw [s.fix_res, Tree.smul_ret]
  split <;> rfl

private def Returns (s : M.Sched) (t : Tree S.R PUnit.{u+1}) : Prop :=
  ∃ κ, t = Tree.node s.ch κ ∧ κ s.l = Tree.ret PUnit.unit ∧ (κ s.r = t ∨ κ s.r = Tree.ret PUnit.unit)

private theorem same_heads {a b : Tree S.R PUnit.{u+1}} (ha : Returns s a) (hb : Returns s b) :
    s.Le Eq a b := by
  refine ⟨fun t t' => t = a ∧ t' = b, ⟨rfl, rfl⟩, ?_⟩
  rintro t t' ⟨e, e'⟩
  subst t
  subst t'
  obtain ⟨κ, eq, hl, hr⟩ := ha
  obtain ⟨κ', eq', hl', _⟩ := hb
  refine ⟨fun _ e => (Tree.ret_ne_node _ _ _ (e.symm.trans eq)).elim,
    fun _ e => (Tree.ret_ne_node _ _ _ (e.symm.trans eq')).elim, ?_⟩
  rintro h ⟨path, nh⟩
  have only : ∀ t, s.Reach a t → t = a ∨ t = Tree.ret PUnit.unit := by
    intro t reach
    induction reach with
    | refl => exact .inl rfl
    | tail _ step ih =>
      rcases ih with ih | ih
      · rw [ih, eq] at step
        rcases step.inv with rfl | rfl
        · exact .inr hl
        · exact hr
      · exact (step.ne_ret _ ih).elim
  rcases only _ path with e | rfl
  · exact (nh κ (e.trans eq)).elim
  · have right := s.reach_l κ'
    rw [← eq', hl'] at right
    exact ⟨_, right.head_ret, .ret rfl⟩

theorem choice_divergence (w : W) :
    s.Le Eq (chooseAgain s) (chooseOnce s) ∧ s.Le Eq (chooseOnce s) (chooseAgain s) ∧
      M.Diverges (chooseAgain s) w ∧ ¬ M.Diverges (chooseOnce s) w := by
  classical
  have a : Returns s (chooseAgain s) := ⟨_, again_eq s, ite_eq_left rfl, .inl (ite_eq_right s.ne.symm)⟩
  have b : Returns s (chooseOnce s) := ⟨_, rfl, rfl, .inr rfl⟩
  refine ⟨same_heads s a b, same_heads s b a, ?_, ?_⟩
  · have eq := again_eq s
    have hs := again_supported s
    rw [eq] at hs
    have st := Step.node_fin hs (s.step_eq w) (b := s.r) (w' := w) (.inr rfl)
    rw [← eq, ite_eq_right s.ne.symm] at st
    refine ⟨fun t v => t = chooseAgain s ∧ v = w, ⟨rfl, rfl⟩, ?_⟩
    rintro _ _ ⟨rfl, rfl⟩
    exact Or.inr ⟨_, _, _, st, rfl, rfl⟩
  · intro hd
    obtain ⟨_, _, _, step, tail⟩ := diverges_node hd
    obtain ⟨_, _, _, _, _, _, _, rfl⟩ := step.node_inv
    exact M.not_diverges_ret tail

end Silmaril.SSA.SpawnLaws.Proofs
