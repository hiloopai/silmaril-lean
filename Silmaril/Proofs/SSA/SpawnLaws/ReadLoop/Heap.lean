module

public import Silmaril.SSA.SpawnLaws.ReadLoop.Defs
public import Silmaril.SSA.SpawnLaws.Thms
import Silmaril.Proofs.SSA.SpawnLaws.ReadLoop.Read
import Silmaril.Proofs.SSA.SpawnLaws.ReadLoop.Typing

public section

namespace Silmaril.SSA.SpawnLaws.Proofs

open _root_.SSA Nom Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {T : S.CTy}

-- The single base action is the scheduler. Reads are ghost observations
-- of a points-to assertion in Krishnaswami's finite heap model.
private abbrev sig : Sig :=
  ⟨PUnit, Empty, PUnit, Empty.elim, Empty.elim, fun _ => .unit, fun _ => .sum .unit .unit⟩

private abbrev sorts : sig.Base → Type := fun _ => ℕ

private noncomputable def heapModel : Model ℕ sig (Heap ℕ) where
  base := sorts
  pop p := p.elim
  pop_smul p := p.elim
  mach := ⟨fun _ w => some {o | o = Res.mk ∅ (Sum.inl PUnit.unit, w) ∨
    o = Res.mk ∅ (Sum.inr PUnit.unit, w)}⟩
  sched := {
    ch := ⟨.unit, .unit⟩, l := .inl .unit, r := .inr .unit
    ne := Sum.inl_ne_inr, fix_ch := fun _ => rfl
    fix_res := fun _ b => by cases b <;> rfl
    step_eq := fun _ => rfl }
  loc := .unit
  ofName := id
  ofName_smul := fun _ _ => rfl

private noncomputable def pointsTo : Assn heapModel [.base .unit] where
  sat γ := {h | ∃ v, h = Heap.single (𝔸 := ℕ) γ.2 v}
  smul_mem π γ _ h := by
    obtain ⟨v, rfl⟩ := h
    exact ⟨π • v, Heap.smul_single π γ.2 v⟩

private theorem not_empty (γ : heapModel.env [.base .unit]) : SepAlg.emp ∉ pointsTo.sat γ := by
  rintro ⟨v, h⟩
  have eq := congrArg Heap.dom h
  exact Finset.singleton_ne_empty (α := ℕ) γ.2 (eq.trans (Heap.single_dom (𝔸 := ℕ) γ.2 v)).symm

theorem heap_counterexample :
    ∃ (S : Sig) (I : Model ℕ S (Heap ℕ)) (Γ : Ctx S) (P : Assn I Γ) (γ : I.env Γ) (h : Heap ℕ),
      h ∈ P.sat γ ∧ (∀ δ, SepAlg.emp ∉ P.sat δ) ∧
      I.M.Ro ((readLoop P).den γ) (P.sat γ) ∧
      ¬ ValidS (.arr .unit (Assn.emp.and P.wk) Fx.one) (startLoop P) P ∧
      I.M.Diverges ((serialS (badProgram P)).den γ) h ∧
      ¬ I.M.Faults ((serialS (badProgram P)).den γ) h ∧
      I.M.Faults (Machine.Sched.close ((badProgram P).den γ)) h := by
  let γ : heapModel.env [.base .unit] := (PUnit.unit, (0 : ℕ))
  let h := Heap.single 0 (.num 7)
  have owns : h ∈ pointsTo.sat γ := ⟨_, rfl⟩
  have seq := serial_badProgram pointsTo γ Heap.w1 owns (SepAlg.join_emp h)
  exact ⟨sig, heapModel, _, pointsTo, γ, h, owns, not_empty,
    readLoop_ro pointsTo γ Heap.w1, not_valid_inv pointsTo γ h owns (not_empty γ),
    seq.1, seq.2.1, concurrent_badProgram pointsTo γ h⟩

end Silmaril.SSA.SpawnLaws.Proofs
