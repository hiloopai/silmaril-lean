module

public import Silmaril.SSA.KrishnaswamiRunOrder.RA.Atomic.StageExample.Thms
public import Silmaril.SSA.KrishnaswamiAtomicErasure.RA.Atomic.StageEraseRun.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/StageExample.lean
   Revision 689b6d0ecb6b53ec173fd19382d91d3a749f3f63. See docs/ssa/ssa-v2/krishnaswami-atomic-erasure.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RunOrder.RAV.Atomic

open _root_.SSA.RAV _root_.SSA.RAV.Atomic _root_.SSA.RAV.Atomic.Counting
open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.RAV.Atomic
open _root_.SSA.RunOrder.Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

noncomputable section

theorem proof_casOnce_run :
    RPoolTripleV (machW 𝔸 (Counting.IFam 𝔸))
      (St.init (Tree.forget ((casOnce (𝔸 := 𝔸)).den (PUnit.unit : (interp 𝔸 (Counting.IFam 𝔸)).env []))))
      ((over 𝔸).upPre {emp}) (plusW (exitQ postC (Obs.obs ⊤ ∅))) :=
  CDerOn.run_triple_inst (fun h => h.1 rfl) (fun h => h.2.1 rfl) (fun h => h.2.2 rfl)
    (casOnce_der (Ax := fun _ _ _ _ => False) .part) fun h hh => by
      obtain rfl := hh
      exact ⟨rfl, rfl⟩

theorem proof_returns_of_triple {S₀ : ActSig.{0}} [∀ k, Nominal 𝔸 (S₀.Arg k)]
    [∀ k, Nominal 𝔸 (S₀.Ret k)] {MR : Machine 𝔸 (S₀.withView 𝔸) (Mem 𝔸)}
    {σ : St 𝔸 S₀ (Val 𝔸 ⊕ PUnit)}
    (ht : RPoolTripleV MR σ ((over 𝔸).upPre {emp}) (plusW (exitQ postC (Obs.obs ⊤ ∅))))
    (m : Mem 𝔸) (V : RA.View 𝔸) :
    ¬ RPoolFaults MR (σ, Views.init V) m ∧
      ∀ B (x : Val 𝔸 ⊕ PUnit) V' m', RPoolExitsV MR (σ, Views.init V) m B x V' m' →
        x = Sum.inr PUnit.unit ∨ x = Sum.inl (Val.num 1) := by
  have hp : (V, (emp : Mem 𝔸)) ∈ (over 𝔸).upPre {emp} :=
    ⟨(over 𝔸).erase_emp, (over 𝔸).cur_emp V⟩
  obtain ⟨hF, hX⟩ := ht V emp m m hp (join_comm (join_emp m))
  refine ⟨hF, fun B x V' m' hx => ?_⟩
  obtain ⟨B₁, x₁, V₁, p', m₁, e, -, -, -, pm, ⟨O', hq⟩, -, -⟩ := hX B x V' m' hx ∅
  have h1 : x₁ = Sum.inr PUnit.unit ∨ x₁ = Sum.inl (Val.num 1) := hq.2
  obtain ⟨π, hπ, -⟩ := Res.mk_eq_mk.1 e
  have h3 : π • x = x₁ := congrArg Prod.fst hπ
  cases x with
  | inr u => exact Or.inl rfl
  | inl y =>
    rcases h1 with h1 | h1
    · rw [h1] at h3
      cases h3
    · rw [h1] at h3
      have h4 : π • y = Val.num 1 := Sum.inl.inj h3
      cases y with
      | num n => exact Or.inr (congrArg Sum.inl h4)
      | name a => cases h4

theorem proof_casOnce_er_run :
    RPoolTripleV (SSA.RAV.Atomic.mach 𝔸)
      (St.init ((casOnce (𝔸 := 𝔸)).erased.den₀ (iThr 𝔸)
        ((interp 𝔸 (Counting.IFam 𝔸)).cenv .nil (PUnit.unit : (interp 𝔸 (Counting.IFam 𝔸)).env []))))
      ((over 𝔸).upPre {emp}) (plusW (exitQ postC (Obs.obs ⊤ ∅))) :=
  CDerOn.run_triple_er_inst (fun h => h.1 rfl) (fun h => h.2.1 rfl) (fun h => h.2.2 rfl)
    (casOnce_der (Ax := fun _ _ _ _ => False) .part) fun h hh => by
      obtain rfl := hh
      exact ⟨rfl, rfl⟩

end

end RunOrder.RAV.Atomic

end SSA
