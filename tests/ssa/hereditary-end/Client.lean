module

import Silmaril.SSA.KrishnaswamiHereditaryEnd.Thms
import Silmaril.SSA.RunCong.Closed.Examples.Thms

/-! Silmaril clients of Neel Krishnaswami's hereditary end theorem.
The separating fork/join is his N6. See `NOTICES/KrishnaswamiSSA`. -/

namespace SSA.HereditaryEndClient

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

noncomputable section

section Fork

open Refinement.NaturalOrder.N6
local notation "M" => Ref.ModelD16.Mt (Std.modelD16 ℕ)
local notation "Cell" => Part ℕ (Heap ℕ) (Std.Fml ℕ)
local instance : SepAlg (Tok ℕ (Std.Fml ℕ)) := NomSepAlg.toSepAlg ℕ

private abbrev post (l : ℕ) : Set (PUnit × Cell) :=
  {(PUnit.unit, (Heap.single l (.num 0), emp))}

/-- The order on runs allows replacement at a larger reservation. The
original reservation still needs its own proof of run validity. -/
theorem joinedAt (l a : ℕ) :
    SC.Pool.TotCl M Std.Fml.sem Std.Fml.lv (retPost True (post l)) (fun _ _ => ∅)
      {l} (program l) (Heap.single l (.num 0), emp) ⊤ ∅ := by
  have le := (RunCong.Closed.Examples.n6_equiv (D := {l}) (l := l) (by simp)).1
  have sub : ({l} : Finset ℕ) ⊆ insert a {l} := Finset.subset_insert _ _
  refine SC.Pool.TotCl.of_le ?_ sub (le.mono sub) ?_
  · have hv : ValidRuns M Std.Fml.sem (fun _ => post l) (fun _ => ∅)
        {l} (program l) (Heap.single l (.num 0), emp) :=
      LeR.validRuns Heap.w1 (fun _ _ _ _ _ _ h => h) le
        (ValidRuns.ret (fun π _ => Tree.smul_ret π _) fun _ _ => rfl)
    exact hv.conseq (fun _ _ h => ⟨∅, h, fun _ => rfl⟩) (fun _ _ h => h.elim)
  · exact SC.Pool.TotCl.ret (fun _ _ _ _ => subset_rfl)
      (fun π _ => Tree.smul_ret π _) ⟨rfl, fun _ => rfl⟩

/-- The actual scheduler returns the zero cell under a frame. No
threadwise partial post works for this same program and holding. -/
theorem joinedTotal (l : ℕ) {Q : Finset ℕ → Set (PUnit × Cell)}
    {Sp : Finset ℕ → Set Cell} {D : Finset ℕ} :
    (M).withSched.TripleTotal (run (St.init (program l).forget))
      {Heap.single l (.num 0)} (Machine.plus (post l)) ∧
    ¬ (M).SafeDRev Std.Fml.sem Q Sp D (program l) (Heap.single l (.num 0), emp) := by
  refine ⟨?_, not_safe⟩
  let x : PUnit × Cell := (.unit, Heap.single l (.num 0), emp)
  have hs : Supports (↑(supp x : Finset ℕ) : Set ℕ) ({x} : Set (PUnit × Cell)) := by
    intro π hπ
    simp [Set.smul_set_singleton, supp_supports x π hπ]
  apply SC.Pool.TotCl.run_tripleTotal (lvl := Std.Fml.lv) Heap.w1
    (Ref.ModelD16.mt_persAct Std.localActD16 Heap.w1) Std.mt_equivariantD16 Std.mt_noInventD16
    (Designated.SC.Std.thr ℕ).sem_smul Designated.SC.Std.mt_not_blocked hs
  rintro _ rfl
  exact ⟨{l}, by simp [Heap.supp_single, Val.supp_num], joinedAt l (l + 1)⟩

end Fork

section Region

open Designated Designated.Ref Designated.SC Designated.SC.Std

private abbrev T := thr ℕ
private abbrev k : SSA.Std.sigD16.LTy := .arr .unit
private abbrev pre : CAssn T [] := Designated.Ref.obsA T [] ⊤ ∅
private abbrev result : CAssn T [.unit] := .emp
private abbrev exits : LTyR T.parts [] k :=
  .arr .unit ((Designated.Ref.obsA T [.unit] ⊤ ∅).star result) Fx.one
private abbrev code : CTm T [] .nil k .reg := .app .stoup .unit

local instance : SepAlg (LPart ℕ (Heap ℕ) T.Fml) := NomSepAlg.toSepAlg ℕ

/-- The stoup returns the top obligation with no locks. The standard
theorem needs no machine-law hypotheses from the caller. -/
theorem regionTotal :
    (SSA.Ref.scTotCl T).ValidReg exits code pre ∧
    (model ℕ).Mt.withSched.TripleTotal (run (St.init (code.den .unit).forget))
      {emp} (Machine.plus (exitPostT result)) := by
  have ht : (scTot T).ValidReg exits code pre := by
    intro γ q h D _ hD
    exact scTot_ret (T := T) (l := k) (Post := exits.at γ) (e := PUnit.unit)
      (by rw [SSA.Std.supp_punit]; exact Finset.empty_subset _) hD ⟨q, emp, h, rfl, join_emp _⟩
  have hc : (SSA.Ref.scTotCl T).ValidReg exits code pre :=
    fun γ => SSA.Ref.scTot_validAt_cl (ht γ)
  refine ⟨hc, SSA.SC.Std.scTotCl_run_tripleTotal_std hc ?_⟩
  rintro _ rfl
  exact ⟨rfl, rfl⟩

end Region
end
end SSA.HereditaryEndClient
