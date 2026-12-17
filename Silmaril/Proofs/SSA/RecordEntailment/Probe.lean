module

public import Silmaril.Proofs.SSA.RecordEntailment.Observe
public import Silmaril.SSA.BaseRuleRepair.Arrow.Thms

/-! The probe offers *all* representatives, then exhales the empty footprint. -/

@[expose] public noncomputable section

namespace SSA.RecordEntailment.Proofs
open Ref SSA.Std Nom BasePreservation.Escape SepAlg HeapTypicality

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A B : sig.Ty}

theorem exact_image (v : View N Γ A B) (P : Assn (model N) (A :: Γ))
    (ha : Nonempty ((model N).ty A)) (hp : Exact (v.image P)) : v.Representatives P := by
  intro γ b
  by_cases ht : ((v.image P).sat (γ, b)).Nonempty
  · obtain ⟨w, hw⟩ := ht
    obtain ⟨x, hx, e⟩ := hw
    refine ⟨x, fun q hq => ?_⟩
    have eq := hp (γ, b) hq ⟨x, hx, e⟩
    exact ⟨eq.symm ▸ hx, e⟩
  · obtain ⟨x⟩ := ha
    exact ⟨x, fun w hw => (ht ⟨w, hw⟩).elim⟩

private def offer (v : View N Γ A B) (P : Assn (model N) (A :: Γ)) : Assn (model N) (A :: B :: Γ) where
  sat δ := {p | p = emp ∧ ∀ w ∈ (v.image P).sat δ.1, w ∈ P.sat (δ.1.1, δ.2) ∧ v.get δ.1.1 δ.2 = δ.1.2}
  smul_mem := by
    rintro π ⟨⟨γ, b⟩, x⟩ _ ⟨rfl, h⟩
    refine ⟨NomSepAlg.smul_emp π, fun w hw => ?_⟩
    have p := (v.image P).smul_mem π⁻¹ (π • (γ, b)) w hw
    rw [inv_smul_smul] at p
    obtain ⟨q, e⟩ := h _ p
    have u := P.smul_mem π (γ, x) _ q
    rw [smul_inv_smul] at u
    exact ⟨u, (v.map π γ x).trans (congrArg (π • ·) e)⟩

private theorem available {v : View N Γ A B} {P : Assn (model N) (A :: Γ)} (h : v.Representatives P) :
    (offer v P).Avail := by
  rintro ⟨γ, b⟩ w
  obtain ⟨x, hx⟩ := h γ b
  exact ⟨x, emp, ⟨rfl, hx⟩, w, join_emp w⟩

private theorem determinate {T : Assn (model N) Γ} (h : ∀ γ w, w ∈ T.sat γ → w = emp) (γ : (model N).env Γ) :
    ((T.wk (A := .unit)).fam γ).Determinate := by
  intro _ _ _ _ _ _ _ j k p q
  obtain rfl := h γ _ p
  obtain rfl := h γ _ q
  exact ⟨rfl, (join_func j (join_emp _)).symm.trans (join_func k (join_emp _))⟩

private def pick {l : sig.LTy} (T : Assn (model N) (A :: Γ)) (r : RTm (model N) (.unit :: A :: Γ) l .reg) :
    RTm (model N) Γ l .reg :=
  .inhale A T (.exhale .unit T.wk r)

private theorem retain {T F : Assn (model N) Γ} (h : ∀ γ w, w ∈ T.sat γ → w = emp) :
    (T.star F).Entails (T.star (T.star F)) := by
  rintro γ w ⟨p, q, hp, hq, j⟩
  obtain rfl := h γ p hp
  exact ⟨emp, w, hp, ⟨emp, q, hp, hq, j⟩, join_comm (join_emp w)⟩

private theorem pick_type {l : sig.LTy} {L : LTyR (model N) Γ l}
    {T : Assn (model N) (A :: Γ)} {F : Assn (model N) Γ} {r : RTm (model N) (.unit :: A :: Γ) l .reg}
    (h : ∀ γ w, w ∈ T.sat γ → w = emp)
    (d : Proven (.reg .part L.wk.wk r (T.star F.wk).wk Fx.none)) :
    Proven (.reg .part L (pick T r) F Fx.none) := by
  have b := Der.exhale (𝓔 := effects N) (L := L.wk) (ε := Fx.none) (F := T.star F.wk)
    .unit (determinate h) (.conseq d (fun _ _ p => p.1))
  exact .subEffectReg (.inhale (𝓔 := effects N) (ε := Fx.none)
    (.subEffectReg (.conseq b (retain h)) (Fx.le_none _))) (Fx.le_none _)

private theorem pick_eq {l : sig.LTy} {L : LTyR (model N) Γ l}
    {T : Assn (model N) (A :: Γ)} {F : Assn (model N) Γ} {r s : RTm (model N) (.unit :: A :: Γ) l .reg}
    (h : ∀ γ w, w ∈ T.sat γ → w = emp) (d : Proven (.eqReg L.wk.wk r s (T.star F.wk).wk)) :
    Proven (.eqReg L (pick T r) (pick T s) F) := by
  have b := Der.congExhale (L := L.wk) (F := T.star F.wk) .unit (determinate h) (.conseqEq d (fun _ _ p => p.1))
  exact .congInhale (.conseqEq b (retain h))

theorem section_view (v : View N Γ A B) (P : Assn (model N) (A :: Γ)) (h : v.Representatives P) :
    HasSection v.run (.arr A P .none) (.arr B (v.image P) .none) := by
  let T := offer v P
  let F := v.image P
  let M := LTyR.arr A P .none
  let K := LTyR.arr B F .none
  let X := (T.star F.wk).wk (A := .unit)
  let V := ((v.lift B).lift A).lift .unit
  let U := shift (shift (shift P B) A) .unit
  have empty : ∀ γ w, w ∈ T.sat γ → w = emp := fun _ _ p => p.1
  have rep : ∀ γ b x w, w ∈ X.sat (((γ, b), x), ()) → w ∈ P.sat (γ, x) ∧ v.get γ x = b := by
    rintro γ b x w ⟨_, q, ⟨rfl, r⟩, hq, j⟩
    have eqw := join_func j (join_comm (join_emp q))
    subst w
    exact r q hq
  let g : RTm (model N) Γ (.arr A) (.lab (.arr B)) := .lam (pick T (.app .stoup (.var (.s .z))))
  have p : Proven (.lab .part M g K) := by
    refine Der.lam (L := M) (𝓔 := effects N) (pick_type (L := M.wk) empty (jump U (.s .z) ?_))
    rintro ⟨⟨⟨γ, b⟩, x⟩, _⟩ w hw
    exact (rep γ b x w hw).1
  have r := forward v P
  refine ⟨r, g, p, ?_⟩
  let idCall : RTm (model N) (B :: Γ) (.arr B) .reg := .app .stoup (.var .z)
  have idType : Proven (.reg .part K.wk idCall F Fx.none) := jump (shift F B) .z (fun _ _ hw => hw)
  have after : Proven (.reg .part K.wk.wk.wk idCall.wk.wk X Fx.none) := by
    apply jump (shift (shift (shift F B) A) .unit) (.s (.s .z))
    rintro ⟨⟨⟨γ, b⟩, x⟩, _⟩ w hw
    exact ⟨x, rep γ b x w hw⟩
  have same : v.run.wk.wk.wk = V.run := by rw [run_lift, run_lift, run_lift]
  obtain ⟨a, e⟩ := run_at V U (.s .z) (.s (.s .z)) X
    (fun ⟨⟨⟨γ, b⟩, x⟩, _⟩ w hw => rep γ b x w hw)
  rw [← same] at a e
  have both : Proven (.lab .part K (g.ssubst v.run) K) :=
    Der.lam (L := K) (𝓔 := effects N) (pick_type (L := K.wk) empty a)
  have beta := Der.stoupBetaLab (.sletLab r p) both
  have close := Der.inhaleExhale idCall (available h) (determinate empty) (pick_type (L := K.wk) empty after) idType
  have changeBody := (pick_eq (L := K.wk) empty e).transReg close
  have st : Proven (.lab .part K .stoup K) := .stoup
  exact beta.transLab ((Der.congLam (L := K) (φ := Fx.none) changeBody).transLab (BaseRuleRepair.eta st idType).2)

theorem section_pure (v : View N Γ A B) (P : Assn (model N) (A :: Γ)) (b : Tm sig .pure (A :: Γ) B)
    (h : ∀ γ x, (P.sat (γ, x)).Nonempty → v.get γ x = (model N).val b (γ, x)) (ok : v.Representatives P) :
    HasSection (.lam (.app .stoup b)) (.arr A P .none) (.arr B (v.image P) .none) := by
  obtain ⟨d, e⟩ := pure v P b h
  obtain ⟨_, g, a, c⟩ := section_view v P ok
  exact ⟨d, g, a, (Der.congSletLab e a.reflLab).transLab c⟩

end SSA.RecordEntailment.Proofs
