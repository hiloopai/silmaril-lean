module

public import Silmaril.Proofs.SSA.BasePreservation.InlineModel.Typing

/-! # Ordinary action congruence cannot change the record

Original results for Neel Krishnaswami’s *ssa-v2*. See
`NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/inline-independence.md`. -/

@[expose] public section
noncomputable section

namespace SSA.BasePreservation.InlineModel
open Nom Ref SSA.Std SepAlg BaseStructure BaseStructure.Standard Escape JointExits
open scoped Pointwise ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig}
  {A B : sig.Ty} {l k : sig.LTy} {T : sig.CTy}
local notation "Md" => model N

namespace Proofs

variable {m : Mode} {ε δ : Fx} {L : LTyR (model N) Γ l} {P Q : Assn (model N) Γ}
  {r s : RTm (model N) Γ l .reg} {a : Keys Γ} {i : Option ℕ}
  {K : LTyR (model N) Γ k} {t u : RTm (model N) Γ l (.lab k)}

variable {f : SEOp} {v v' : Tm sig .pure Γ (sig.esrc f)}
  {e : Tm sig .pure Γ ((specs N).sp f).G} {F : Assn (model N) Γ}
  {b b' : RTm (model N) (sig.etrg f :: Γ) l .reg}

theorem raw_eq (hv : (Md).ValEq v v')
    (h : EqReg L.wk b b' ((((specs N).sp f).postAt v e).star F.wk)) :
    EqReg L (.op f v b) (.op f v' b') ((((specs N).sp f).preAt v e).star F) := by
  have pre : ((specs N).sp f).preAt v e = ((specs N).sp f).preAt v' e := by
    apply Assn.ext
    intro γ
    change ((specs N).sp f).pre ((Md).val v γ) _ = _
    rw [hv γ]; rfl
  have post : ((specs N).sp f).postAt v e = ((specs N).sp f).postAt v' e := by
    apply Assn.ext
    intro γ
    change ((specs N).sp f).post ((Md).val v γ.1) _ _ = _
    rw [hv γ.1]; rfl
  refine ⟨(action f v e h.1).none, ?_, AgreeReg.op Std.equivariant Std.noInvent Heap.w1
    ((specs N).sp f) (Std.specs_valid f) e hv h.2.2⟩
  rw [pre]
  rw [post] at h
  exact (action f v' e h.2.1).none

theorem cong_op (hv : (Md).ValEq v v')
    (d : Proven (.eqReg L.wk b b' ((((specs N).sp f).postAt v e).star F.wk)))
    (h : Interpreted (.eqReg L.wk b b' ((((specs N).sp f).postAt v e).star F.wk))) :
    Interpreted (.eqReg L (.op f v b) (.op f v' b') ((((specs N).sp f).preAt v e).star F)) := by
  intro a
  have u := h a.wk
  rw [Keys.cells_wk, ← LTyR.wk_star, ← Assn.star_assoc_wk_eq] at u
  have x := raw_eq hv u
  rw [← Std.star_assoc] at x
  cases f <;> try exact x
  refine ⟨(record x.1 (fun _ _ _ _ _ => rfl)).none, (record x.2.1 (fun _ _ _ _ _ => rfl)).none,
    log_cong x.2.2 ?_⟩
  rintro γ ⟨_, p, g, ⟨_, w, rfl, hw, j⟩, hg, k⟩
  have e := join_func (join_comm j) (join_emp w)
  rw [e] at k
  have hd := (a.reserved _ _ hg k).2
  have t := valid d
  exact iff_of_false (fun z => Mark.no_cong z hw hd t.1.typ)
    (fun z => Mark.no_cong z hw hd t.2.1.typ)

end Proofs

end SSA.BasePreservation.InlineModel
