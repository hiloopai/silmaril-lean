module

public import Silmaril.SSA.LexicalReflection.Preservation.Thms

/-! A presentation at the bare arrow type removes the empty summand
from the state of a singleton fix in the pinned translation. -/

public section

namespace SSA.LexicalReflection.Proofs

open Rgn LexEquations

variable {S : Sig} {Γ K L : Ctx S} {A B : S.Ty}

/-- Present a single recursive block at its argument arrow. -/
theorem tr_singleton (r : Rgn S Γ (A :: L)) (W : Blocks S Γ L [A]) :
    LEqv (.wh [A] r W : Rgn S Γ L).tr
      (.slet (.pair .stoup (.fix .stoup (.lam (W .z).tr))) r.tr) := by
  let h : Lbl S Γ (.arr A) (lty [A]) := .pair .top .stoup
  let t : Lbl S Γ (.prod (lty L) (.arr A)) (.arr A) := .lam (W .z).tr
  have hf : LEqv (LTm.whFix [A] fun _ x => (W x).tr) (h.ssubst (.fix .stoup t)) := by
    refine LEqv.whFix_pres _ h (.pair .top .stoup) t ?_
    intro B x
    cases x with
    | s y => nomatch y
    | z =>
      refine (LEqv.snd_pair _ t).trans (.lam_congr ?_)
      refine (LEqv.of_eq (LTm.ssubst_stoup (W .z).tr).symm).trans (LEqv.ssubst_right _ ?_)
      exact ((LEqv.pair_congr (.refl _) (.snd_pair _ _)).trans (.pair_eta .stoup)).symm
  exact .slet_congr (.pair_congr (.refl _) ((LEqv.snd_congr hf).trans (.snd_pair _ _))) (.refl _)

/-- Decode the entry tag first. A local jump starts a single loop
on the bare parameter type. An external jump returns immediately. -/
theorem D_singleton (r : Rgn S Γ (A :: L)) (W : Blocks S Γ L [A]) :
    SSA.Eqv (.wh [A] r W : Rgn S Γ L).tr.D
      (.case r.tr.D (.var .z) (.iter (.var .z) (W .z).tr.D.wk₁)) := by
  refine (SSA.Eqv.of_LEqv_reg (tr_singleton r W)).trans ?_
  refine SSA.Eqv.trans ?_ (SSA.Eqv.case_bind _ _ _).symm
  exact .let_congr (.refl _) (.case_congr (.refl _) (.refl _) (SSA.Eqv.let_eta _).wk₁)

end SSA.LexicalReflection.Proofs
