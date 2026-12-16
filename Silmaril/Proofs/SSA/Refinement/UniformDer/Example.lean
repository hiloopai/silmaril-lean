module

public import Silmaril.SSA.Refinement.UniformDer.Example.Defs

/-!
# Derive the square and its feedback in the fixed standard calculus

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.ForgetLocation

open _root_.SSA.Ref _root_.SSA.Std
open _root_.SSA.Designated.Ref _root_.SSA.Designated.Ref.UniformDer
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

namespace Proofs

theorem tyErase : Der (.lab .part K erase M) := by
  refine Ref.CDer.lam (𝓔 := eff ℕ) (ε := Fx.one) .part ?_
  exact Ref.CDer.app .part (Ref.CDer.stoup .part) .unit (Fx.le_refl _)

private theorem tyRight : Der (.lab .part (.prod K K) right M) := by
  refine Ref.CDer.lam (𝓔 := eff ℕ) (ε := Fx.one) .part ?_
  exact Ref.CDer.app .part (Ref.CDer.snd .part (Ref.CDer.stoup .part)) .unit (Fx.le_refl _)

theorem squareDer (b : Bool) : Der (.eqLab b (.prod K K) left right M) := by
  refine Ref.CDer.andBeta2 ?_ ?_
  · exact Ref.CDer.snd .part (Ref.CDer.pair .part (Ref.CDer.fst .part (Ref.CDer.stoup .part)) tyRight)
  · exact tyRight

theorem loopDer (b : Bool) : Der (.eqLab b K loopL loopR M) := by
  exact Ref.CDer.fixUnif (s := exit) (h := erase) (t := repeatKey) (t' := repeatUnit)
    (.lam (.app .unit .stoup)) (Ref.CDer.stoup .part) (Ref.CDer.snd .part (Ref.CDer.stoup .part))
    (Ref.CDer.snd .part (Ref.CDer.stoup .part)) tyErase (squareDer b)

theorem losesName : ¬ erase.KeepsNames M := by
  intro keep
  let _ : Nominal ℕ (thr ℕ).Fml := (thr ℕ).nomF
  let _ : NomSepAlg ℕ (Tok ℕ (thr ℕ).Fml) := inferInstance
  have k := keep () (0 : ℕ) () ((emp, emp), Obs.none) trivial rfl
  change supp (𝔸 := ℕ) (0 : ℕ) ⊆ supp () ∪ supp () ∪ supp ((emp, emp) : Part ℕ (Heap ℕ) (thr ℕ).Fml) at k
  have hu : supp (𝔸 := ℕ) () = ∅ := Finset.subset_empty.1 (supp_subset fun _ _ => rfl)
  simp [supp_name, hu, supp_prod, supp_emp] at k

private theorem spin {A X : Type} {R : A → Type} (x : X) :
    Tree.dagger (fun y : X => Tree.ret (.inr y) : X →
      Tree R (Unit ⊕ X)) x = ⊥ := by
  by_contra hn
  obtain ⟨y, _, hy, _⟩ := Tree.dagger_ne_bot hn
  exact hy y rfl

theorem divergent (x : ℕ) : loopL.den () x = ⊥ ∧ loopR.den () x = ⊥ := by
  constructor
  · change Tree.bind (Tree.dagger (fun y : ℕ => Tree.ret (.inr y)) x) Tree.ret = _
    rw [spin, Tree.bot_bind]
  · erw [Ref.CTm.den_ssubst_lab, Tree.ret_bind]
    change Tree.bind (Tree.dagger (fun y : Unit => Tree.ret (.inr y)) ()) Tree.ret = _
    rw [spin, Tree.bot_bind]

end Proofs

end SSA.Designated.SC.Std.ForgetLocation
