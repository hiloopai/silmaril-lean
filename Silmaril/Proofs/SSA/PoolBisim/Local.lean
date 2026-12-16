module

public import Silmaril.Proofs.SSA.PoolBisim.Core
public import Silmaril.SSA.Krishnaswami.Thread.PiSafeTEq.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PsiDet.Thms

/-!
# Support of the exit of a first segment on its own part

New proof for Neel Krishnaswami’s *ssa-v2*, concurrent notes P7 and G4.
-/

@[expose] public section

universe u

namespace SSA.PoolBisim.Proofs

open Nom SepAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {D B N : Finset 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {h h' : W} {k : Tok 𝔸 Fml} {q q' : E.Q}
  {e : Tree.End 𝔸 Fml S X}

omit [MulAction (FinPerm 𝔸) E.Q] in
/-- Each step in a locally enabled run can be replayed in the empty frame. -/
theorem LocalEnabled.exits_alone (ok : LocalEnabled M) (hW : NomSepAlg.W1 𝔸 W)
    (hM : ∀ a, M.PersAct a) {d : Tree S.R X} {x : X}
    (ex : M.AExits E D d h q B N x h' q') : M.Exits d h B x h' := by
  induction ex with
  | ret D x h q => exact .ret x h
  | move _ _ _ _ _ ih => exact ih
  | @step D d d' h h₁ w w' h₂ q q₂ B B' N x hj hs hj' _ _ ih =>
    have hs₀ := hs
    obtain ⟨a, κ, O, b, rfl, hO, ho, hb, ⟨s, hc, hav⟩, hdw, _⟩ := hs₀
    have nf := ok a h (E.frame q) w B b w' h₁ hj ⟨O, hO, ho, hb, hdw⟩
      (hav.mono_right (supp_subset (Tree.supports_node_act hc))) hj'
    have halone := (hM a).step_move hW nf hj hs hj' (join_emp h) (join_emp h₁)
      (by rw [NomSepAlg.supp_emp]; exact Finset.disjoint_empty_right _)
    exact .step halone ih

/-- The end of the first segment uses only names known initially and names made
by this thread. Replay the exit without the frame to exclude names made by others. -/
theorem own_support (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent) (ex : M.AExits E D (Tree.cut c) h q B N e h' q')
    (kn : AKnown E D (Tree.cut c) h q)
    (ready : LocalEnabled M ∨ M.SafeD sem (fun _ => Set.univ) (fun _ => Set.univ) D c (h, k)) :
    supp e ⊆ D ∪ B := by
  have alone : M.Exits (Tree.cut c) h B e h' := by
    rcases ready with ok | hs
    · exact LocalEnabled.exits_alone ok hW hM ex
    · exact ex.exits_alone hW hM (hs.not_faults_cut hE hI (join_emp h))
  have hs := alone.supp_subset_union hI kn.tree
  rw [supp_prod, Finset.union_eq_left.2 kn.part] at hs
  exact Finset.subset_union_left.trans hs

end SSA.PoolBisim.Proofs
