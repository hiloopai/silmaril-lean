module

import Silmaril.SSA.RunEffects.Reserved.Thms
import Silmaril.SSA.KrishnaswamiDesignations.Std.Example.Thms
import Silmaril.SSA.Refinement.UniformSwap.Example.Thms

/-! Use Neel Krishnaswami's standard signature, a derived write,
and the §7 interpretation. See `docs/ssa/ssa-v2/reserved-effects.md`. -/

namespace SSA.RunEffects.Reserved

open Designated Designated.Ref Designated.SC.Std Nom Pool
open scoped ProdAlg

-- Migrate the author's program that writes 1 into a cell containing 0.
-- Both det and nb are genuine promises in both modes.
open SSA.Std (SBase eff1c9BA) in
example (μ : Mode) :
    let L := LTyR.arr .unit ((Designated.Ref.obsA (thr ℕ) [.unit, Ty.base SBase.loc] 0 ∅).star
      (cellF .z 1).wk.assn) Fx.one
    let P := (Designated.Ref.obsA (thr ℕ) [Ty.base SBase.loc] 0 ∅).star (cellF .z 0).assn
    Reg μ L child1 P Fx.detNb := by
  intro L P
  have h := Typed.of_derivation (he := SSA.Std.equivariantD16) (hi := SSA.Std.noInventD16)
    (hw := Heap.w1) (hl := SSA.Std.localActD16) not_blocked specs_valid (eff_actValid ℕ)
    (fun e => e.1 rfl) (fun e => e.2 rfl) (by trivial)
    (child1_der (Ax := fun _ _ _ _ => False) μ)
  exact Reg.subEff (δ := eff1c9BA) h (Fx.le_iff.mpr fun π tag => Fx.has_both.mpr ⟨tag, Fx.has_one π⟩)

open RunEffects.Example in
example (x : ℚ) (hx : 0 < x) (hu : x ≤ 1) :
    Typed (𝓔 := eff ℕ) (.reg .part (after x hx hu) takeLock (before x hx hu) Fx.nbOnly) ↔ x = 1 :=
  Reserved.Example.nb_iff (A := ℕ) x hx hu

open RunEffects.Example in
example (x : ℚ) (hx : 0 < x) (lt : x < 1) (δ : Fx) :
    Typed (𝓔 := eff ℕ) (.reg .part (after x hx lt.le) takeLock (before x hx lt.le) δ) ↔
      ∀ π, ¬ δ.has π :=
  Reserved.Example.share_iff (A := ℕ) x hx lt.le lt δ

-- Different returns really do bound the same bottom tree on an impossible part.
open SSA.Std in
example :
    let p := cell (Heap ℕ) 0 (LCell.full false PUnit.unit)
    let sem := fun _ : PUnit => (∅ : Set (Part ℕ (Heap ℕ) PUnit))
    let c : Tree (thrSigF ℕ PUnit (asig ℕ)).R ℕ := ⊥
    ¬ Admits sem c p ∧ LeRet (mach ℕ) sem {0,1} c (Tree.ret 0) p ∧
      LeRet (mach ℕ) sem {0,1} c (Tree.ret 1) p := by
  intro p sem c
  refine ⟨no_start_empty_lock rfl, empty_lock_bot_le rfl ?_, empty_lock_bot_le rfl ?_⟩
  · exact Tree.supports_ret_iff.mpr (fun π h => h 0 (by simp))
  · exact Tree.supports_ret_iff.mpr (fun π h => h 1 (by simp))

-- Only the witness reserves s. Neither the program nor the caller needs it.
example {Γ : Ctx SSA.Std.sigD16} {l : SSA.Std.sigD16.LTy} (L : LTyR (thr ℕ).parts Γ l)
    (c : (thr ℕ).Tr ((model ℕ).lab l)) (q : LPart ℕ (Heap ℕ) (thr ℕ).Fml)
    (D s : Finset ℕ) (tag : Exits .det L D c q.1)
    (bound : Det (model ℕ).Mt (thr ℕ).sem (fun _ => ∅) (D ∪ s) c q.1) :
    EffAtR .det L D c q ∧ NbR (model ℕ).Mt (thr ℕ).sem (fun _ => ∅) D c q.1 :=
  ⟨⟨tag, s, bound⟩, DetR.nb Heap.w1 (Model.mt_equivariant SSA.Std.equivariantD16)
    mt_not_blocked (thr ℕ).sem_smul tag.sup ⟨s, bound⟩⟩

-- The round forks an empty child, joins it and discards its fresh ID.
-- Strengthen the published square's empty effects to all three tags on
-- every admitted input, including at a stoup with two exits.
open Designated.SC.Std.UniformReserve.Fresh in
example :
    let all := fun B : SSA.Std.sigD16.Ty =>
      LTyR.arr (I := (thr ℕ).parts) (Γ := []) B ⟨fun _ => Set.univ, fun _ _ _ _ => trivial⟩ Fx.one
    Lab .part (.prod (all .unit) (all .unit)) left (all tid) := by
  intro all
  have le : LabLe left right (all tid) := fun γ x q hq D hd hk =>
    (UniformSwap.square_on_runs γ x q hq D hd hk).2.2.1
  apply Lab.sub Heap.w1 le
  have ret (γ : (model ℕ).env []) (x : (model ℕ).lab key) :
      right.den γ x = Tree.ret (.inr ()) := by cases γ; rfl
  constructor
  · intro γ x q hq D hd hk
    have sup := (le γ x q hq D hd hk).valid'.sup
    rw [ret] at sup
    change ValidRuns _ _ _ _ D (right.den γ x) q.1
    rw [ret]
    exact .ret sup (fun _ _ => ⟨∅, Set.mem_univ _⟩)
  · intro π γ x _ q hq D hd hk
    have sup := (le γ x q hq D hd hk).valid'.sup
    rw [ret] at sup ⊢
    exact ⟨.ret sup (fun _ _ => Fx.has_one π), RoR.unit (Ro.ret sup) π⟩

-- Hide a logical location, then frame a resource. The fraction or
-- deterministic witness names in the premise are not fixed globally.
example {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {l : SSA.Std.sigD16.LTy}
    {L : LTyR (thr ℕ).parts Γ l} {r : CTm (thr ℕ) Γ ξ l .reg}
    {P : CAssn (thr ℕ) (.base SSA.Std.SBase.loc :: Γ)} {μ : Mode} {δ : Fx}
    (F : CAssn (thr ℕ) Γ) (h : Reg μ L.wk r.wkG P δ) :
    Reg μ (L.star F) r (P.ex.star F) δ :=
  Reg.frame Heap.w1 F (Reg.ex Heap.w1 SSA.Std.equivariantD16 h)

end SSA.RunEffects.Reserved
