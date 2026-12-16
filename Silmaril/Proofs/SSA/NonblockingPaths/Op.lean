module

public import Silmaril.SSA.NonblockingPaths.Op.Defs

/-! # Stationary tests characterize nonblocking for a single operation -/

public section

universe u

namespace SSA.NonblockingPaths.Op.Proofs

open Nom SepAlg Machine

variable {A W : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {a : S.Act} {h g w : W} {D : Finset A}

theorem stationary_named (hg : supp g ⊆ D) : (stationary A g).Named D where
  frame π fix _ := (supp_supports g π (fun x hx => fix x (hg hx))).symm
  move _ _ _ _ _ _ m := m.elim
  made _ _ _ _ _ _ _ m := m.elim

private theorem not_div {E : Env A W} {q : E.Q} : ¬ M.ADiv E D (Tree.op a) h q := by
  intro d
  rcases d.unfold with bot | ⟨_, _, _, _, _, _, st, _, _, tail⟩
  · exact Tree.bot_ne_node _ _ bot.symm
  · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := step_op_iff.mp st
    exact ADiv.not_ret tail

private theorem enabled_of_exit {q q' : (stationary A g).Q} {B N : Finset A}
    {c : Tree S.R (S.R a)} {x : S.R a} {v : W}
    (ex : M.AExits (stationary A g) D c h q B N x v q') (hc : c = Tree.op a)
    (hj : Join h g w) : EnabledIn M a w g D := by
  cases ex with
  | ret => exact (Tree.ret_ne_node _ _ _ hc).elim
  | move m => exact m.elim
  | step j st j' fresh _ =>
    subst c
    rw [join_func j hj] at st
    obtain ⟨_, b, _, _, _, _, _, rfl⟩ := step_op_iff.mp st
    exact ⟨_, b, _, _, st, j', fresh⟩

theorem stationary_iff (hj : Join h g w) :
    M.AEnds (stationary A g) D (Tree.op a) h .unit .unit ↔ EnabledIn M a w g D := by
  constructor
  · rintro (⟨_, _, x, _, ex⟩ | ⟨_, _, _, _, r, d⟩)
    · exact enabled_of_exit ex rfl hj
    · rcases r.of_op rfl with ⟨rfl, _, _⟩ | ⟨_, rfl⟩
      · exact (not_div d).elim
      · exact (ADiv.not_ret d).elim
  · rintro ⟨B, b, w', h', st, hj', fresh⟩
    exact .inl ⟨_, _, b, h', .step hj st hj' fresh (.ret _ _ _ _)⟩

theorem nbAt_iff :
    M.NbAt D (Tree.op a) h ↔ ∀ g w, Join h g w → ∀ F, EnabledIn M a w g F := by
  constructor
  · intro nb g w hj F
    let G := D ∪ supp h ∪ (supp g ∪ F)
    have hg : supp g ⊆ G := Finset.subset_union_left.trans Finset.subset_union_right
    have he := nb (stationary A g) G .unit .unit Finset.subset_union_left
      (stationary_named hg) (fun _ _ => rfl) ⟨w, hj⟩ ∅ ∅ _ _ (.refl _ _ _ _)
    obtain ⟨B, b, v, h', st, j', dis⟩ := (stationary_iff hj).mp he
    exact ⟨B, b, v, h', st, j', dis.mono_right (Finset.subset_union_right.trans Finset.subset_union_right)⟩
  · intro enabled E _ G q q' _ _ _ fit B N c' h' r
    rcases r.of_op rfl with ⟨hc, hh, _⟩ | ⟨b, rfl⟩
    · subst c' h'
      obtain ⟨w, hj⟩ := r.fits fit
      obtain ⟨B', b, v, h', st, j', dis⟩ := enabled _ w hj (G ∪ B ∪ N)
      exact .inl ⟨_, _, b, h', (r.trans (.step hj st j' dis (.refl _ _ _ _))).exits rfl⟩
    · exact .inl ⟨B, N, b, h', r.exits rfl⟩

theorem psiNb_iff :
    M.psiNb (S.R a) D (Tree.op a) h ↔ ∀ g w, Join h g w → ∀ F, EnabledIn M a w g F := by
  constructor
  · intro nb
    exact nbAt_iff.mp (nb emp h (join_emp h)).2
  · intro enabled g w hj
    refine ⟨fun fault => ?_, nbAt_iff.mpr ?_⟩
    · obtain ⟨_, _, _, _, st, _, _⟩ := enabled g w hj ∅
      obtain ⟨O, _, ho, _⟩ := step_op_iff.mp st
      exact Option.some_ne_none O (ho.symm.trans (faults_op_iff.mp fault))
    · intro f v j F
      obtain ⟨gf, jgf, jv⟩ := join_assoc hj j
      obtain ⟨B, b, v', h', st, j', dis⟩ := enabled gf v jv F
      obtain ⟨w', _, jw'⟩ := join_assoc' j' jgf
      exact ⟨B, b, v', w', st, jw', dis⟩

end SSA.NonblockingPaths.Op.Proofs
