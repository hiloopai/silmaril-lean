module

public import Silmaril.SSA.SpawnLaws.Inhale.Defs

public section

namespace Silmaril.SSA.SpawnLaws.Proofs

universe u

open _root_.SSA Nom Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]
  {c : Tree S.R X} {d : Tree S.R Y}

private theorem returning_ind {P : Tree S.R X → Prop} (t : Returning c)
    (go : ∀ e, Returning e → e ≠ ⊥ →
      (∀ {w B e' w'}, M.Step e w B e' w' → P e') → P e) : P c := by
  induction t with
  | ret x =>
    exact go _ (.ret x) (Tree.bot_ne_ret x).symm fun s => (M.not_step_ret s).elim
  | node sub ih =>
    refine go _ (.node sub) (Tree.bot_ne_node _ _).symm ?_
    intro w B e' w' s
    obtain ⟨_, b, _, _, _, _, _, rfl⟩ := s.node_inv
    exact ih b

theorem returning_pool (t : Returning c) (t' : Returning d) (D : Finset 𝔸) (w : W) :
    ¬ M.PDiv D c d w := by
  refine returning_ind (M := M) (P := fun c => ∀ (d : Tree S.R Y), Returning d →
    ∀ D w, ¬ M.PDiv D c d w) t ?_ d t' D w
  intro c _ nc left d t'
  refine returning_ind (M := M) (P := fun d => ∀ D w, ¬ M.PDiv D c d w) t' ?_
  intro d td nd right D w run
  rcases run.unfold with b | b | ⟨_, _, _, _, step, _, rest⟩
  · exact nc b
  · exact nd b
  cases step with
  | left s => exact left s d td _ _ rest
  | right s => exact right s _ _ rest

theorem returning_inter (s : M.Sched) (e : M.Equivariant) (i : M.NoInvent)
    {D : Finset 𝔸} {w : W} (g : Known D c d w) (t : Returning c) (t' : Returning d) :
    ¬ M.Diverges (s.inter c d) w :=
  fun h => returning_pool t t' D w (s.pDiv_of_divD i (h.divD e i (g.inter s) D) g)

end Silmaril.SSA.SpawnLaws.Proofs
