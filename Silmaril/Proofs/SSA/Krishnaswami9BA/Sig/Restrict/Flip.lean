module

public import Silmaril.SSA.Krishnaswami9BA.Sig.Restrict.Part1.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Sig/Restrict.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom

open Ref

namespace Ref.ModelD16

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S S' : Sig} {W : Type} [NomSepAlg 𝔸 W]

theorem proof_restrict_flip_step (I' : ModelD16 𝔸 S' W) (h : Sig.Hom S S') (flip : S.Flip)
    (hf : h.eop flip.op = I'.flip.op)
    (a : TyDen (rebase h.base I'.base) (S.esrc flip.op)) (w : W) :
    (I'.mach.restrict (h.actHom I'.base)).step ⟨flip.op, a⟩ w =
      some {o | o = Res.mk ∅ (flip.inl (rebase h.base I'.base), w) ∨
        o = Res.mk ∅ (flip.inr (rebase h.base I'.base), w)} := by
  rw [Machine.restrict_step]
  refine (congrArg (Option.map _) (I'.step_of_eq_flip hf _ w)).trans ?_
  refine congrArg some ?_
  ext o
  constructor
  · rintro ⟨o', ho' | ho', rfl⟩
    · left
      rw [ho']
      exact congrArg (fun c => Res.mk ∅ (c, w)) (TyDen.ofMap_cast_inl h.base I'.base flip.trg (h.etrg flip.op)
        (hf ▸ I'.flip.trg : S'.etrg (h.eop flip.op) = .sum .unit .unit))
    · right
      rw [ho']
      exact congrArg (fun c => Res.mk ∅ (c, w)) (TyDen.ofMap_cast_inr h.base I'.base flip.trg (h.etrg flip.op)
        (hf ▸ I'.flip.trg : S'.etrg (h.eop flip.op) = .sum .unit .unit))
  · rintro (ho | ho)
    · refine ⟨_, Or.inl rfl, ?_⟩
      rw [ho]
      exact congrArg (fun c => Res.mk ∅ (c, w)) (TyDen.ofMap_cast_inl h.base I'.base flip.trg (h.etrg flip.op)
        (hf ▸ I'.flip.trg : S'.etrg (h.eop flip.op) = .sum .unit .unit))
    · refine ⟨_, Or.inr rfl, ?_⟩
      rw [ho]
      exact congrArg (fun c => Res.mk ∅ (c, w)) (TyDen.ofMap_cast_inr h.base I'.base flip.trg (h.etrg flip.op)
        (hf ▸ I'.flip.trg : S'.etrg (h.eop flip.op) = .sum .unit .unit))

end Ref.ModelD16

end SSA
