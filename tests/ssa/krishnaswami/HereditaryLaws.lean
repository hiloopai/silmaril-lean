module

import Silmaril.SSA.KrishnaswamiHereditaryLaws.Thms
import Silmaril.SSA.KrishnaswamiPartialRo.Std.EqPoolHolesRuns.Thms

/-! Silmaril clients of Neel Krishnaswami's hereditary safety laws at
`591017e0`. Use his SC heap and the allocation/read/free equation. -/

namespace SSA.HereditaryLawsClient

open Nom SepAlg Designated Designated.Ref Designated.SC Designated.SC.Std
open scoped ProdAlg

noncomputable section

variable {N : Type} [DecidableEq N] [Infinite N]

private abbrev F := (thr N).Fml
private abbrev Resource := Part N (Heap N) (F (N := N))

local instance : SepAlg (Resource (N := N)) := NomSepAlg.toSepAlg N

/-- Start with no owned resource. Frame any standard part, including its
tokens. At exit recover that exact part with its support in the reservation. -/
theorem framedReturn (f : Resource (N := N)) (m : WithTop ℕ) (O : Finset ℕ) :
    SSA.SC.Pool.TotCl (model N).Mt (thr N).sem (thr N).lvl
      (Machine.namesPostT (fun _ => {(PUnit.unit, f)})) (fun _ _ => ∅)
      (supp f) (Tree.ret .unit) f m O := by
  let Q : PostT N (Heap N) (F (N := N)) PUnit := fun _ _ => {(.unit, emp)}
  have base : SSA.SC.Pool.TotCl (model N).Mt (thr N).sem (thr N).lvl
      Q (fun _ _ => ∅) (supp f) (Tree.ret .unit) emp m O :=
    .ret (fun _ _ _ _ => subset_rfl) (fun π _ => Tree.smul_ret π _) rfl
  have unitFrame := join_comm (join_emp f)
  have h := SSA.SC.Pool.TotCl.frame Heap.w1 (thr N).sem_smul base unitFrame
  refine SSA.SC.Pool.TotCl.conseq (SSA.SC.Pool.TotCl.names Heap.w1 (Finset.Subset.refl _) h)
    ?_ (fun _ _ => subset_rfl)
  rintro _ _ ⟨x, g⟩ ⟨⟨p, joined, eq⟩, known⟩
  have empty : p = emp := congrArg Prod.snd eq
  subst p
  exact ⟨Prod.ext (by cases x; rfl) (join_func joined unitFrame), known⟩

/-- Fold a child stop with a growing, nonempty stop post. On this branch
the contract records the exact resource, its names and the empty lockset. -/
theorem stopWith (p : Resource (N := N)) (m : WithTop ℕ) :
    SSA.SC.Pool.TotCl (X := PUnit) (model N).Mt (thr N).sem (thr N).lvl
      (fun _ _ => ∅) (fun O D => {r | r = p ∧ supp r ⊆ D ∧ O = ∅})
      (supp p) Tree.stopT p m ∅ := by
  refine SSA.SC.Pool.TotCl.fold Heap.w1 (Model.mt_persAct SSA.Std.localActD16 Heap.w1)
    mt_equivariant mt_noInvent (thr N).sem_smul (fun _ _ _ _ => subset_rfl) ?_ ?_
  · rintro O D D' sub r ⟨same, names, locks⟩
    exact ⟨same, names.trans sub, locks⟩
  · rw [Tree.stopT_eq]
    refine Machine.safeDTF_stopRev ?_ ⟨rfl, Finset.Subset.refl _, rfl⟩
    rw [← Tree.stopT_eq]
    exact Tree.supports_stopT _

private abbrev safety (A : Type) [DecidableEq A] [Infinite A] :=
  SSA.Ref.scRunsTotClSafety (T := thr A) (Sg := specs A)
    SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 specs_valid

private abbrev rules (_ : Bool) := Vff77e904.Ref.CRule.NoDetA1

private theorem allowed (b : Bool) : rules b .fixUnif → (poolEqRuns N).Unif :=
  fun h => absurd rfl h.2.2

/-- A label derivation works at both modes of the new safety object. -/
theorem label {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {l : SSA.Std.sigD16.LTy}
    (L : LTyR (thr N).parts Γ l) (mode : Mode) :
    ((safety N).rel mode).toSafeRel.ValidLab L (CTm.stoup (ξ := ξ)) L := by
  have h : (SSA.Ref.scTotCl (thr N)).ValidLab L (CTm.stoup (ξ := ξ)) L :=
    SSA.SC.Std.CDerOn.totCl_std_lab allowed (.stoup (by decide) .tot)
  cases mode with
  | tot => exact h
  | part => exact fun γ x => (safety N).forget (h γ x)

private abbrev entry := Designated.Ref.obsA (thr N) [] ⊤ ∅

/-- This exit requires the initial observation back but places no restriction
on the numeric return value. The equation itself uses the precise stoup lty7. -/
private abbrev exitType :=
  LTyR.arr (I := (thr N).parts) (Ty.base SSA.Std.SBase.val)
    (Designated.Ref.obsA (thr N) [Ty.base SSA.Std.SBase.val] ⊤ ∅) Fx.one

private theorem direct :
    V60339516.Ref.CDerOn (specs N).lift (Vff77e904.SC.Std.eff N) (ax N) rules
      (.reg .tot exitType exit7 entry Fx.one) := by
  unfold exitType exit7
  refine .conseq (by decide) .tot
    (.app (by decide) .tot (.stoup (by decide) .tot) _ (Fx.le_refl _)) ?_
  intro γ q h
  rw [subst_sat]
  exact h

/-- Use both settings of the equation flag at an inhabited precondition.
Transport a validity with a different exit contract than the equation. -/
theorem allocation (b : Bool) :
    (((emp, emp), Obs.obs ⊤ ∅) : LPart N (Heap N) (F (N := N))) ∈ (entry (N := N)).sat () ∧
    ((safety N).rel .tot).toSafeRel.ValidReg exitType prog3 entry := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  exact SSA.SC.CEqRegRuns.totCl SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16
    (V60339516.SC.Std.CEq.sound_std allowed (j := .reg _ _ _ _) (V60339516.SC.Std.prog3_eq b))
    (SSA.SC.Std.CDerOn.totCl_std allowed direct)

end

end SSA.HereditaryLawsClient
