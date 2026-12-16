module

public import Silmaril.SSA.ThreadS7.Defs
import Silmaril.Proofs.SSA.ThreadS7.Inner

/-! # Ownership and availability in Krishnaswami's pinned ghost rules

New proofs. The structural induction follows `ConcurrentSyntax.check_typing`
and Krishnaswami's exhale inversion in `Conc/MetaCommExhale`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section
noncomputable section

namespace SSA.ThreadS7.Arguments

open Nom SepAlg Ref
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Sg : Specs I} {E : CEffAlg T} {Ax : CAx T}
  {Γ : Ctx S} {l k : S.LTy} {A B : S.Ty} {μ : Mode} {L : LTyR T.parts Γ l}
  {P : CAssn T Γ} {ε : E.E Γ}

-- Only follow initial ghost binders. Inhabited total inputs propagate
-- through each binder, even if an existential has first named a resource.
private def Ready : {Γ : Ctx S} → {l : S.LTy} → {p : S.CTy} → CTm T Γ l p → Prop
  | _, _, _, .inhale _ Q r => Q.Avail ∧ Ready r
  | _, _, _, .exhale _ _ r | _, _, _, .new r => Ready r
  | _, _, _, _ => True

private theorem surj_lift {Δ : Ctx S} {ρ : Ren Γ Δ} (h : Function.Surjective (I.renEnv ρ)) :
    Function.Surjective (I.renEnv (ρ.lift (A := A))) := by
  rintro ⟨γ, a⟩
  obtain ⟨δ, rfl⟩ := h γ
  exact ⟨(δ, a), I.renEnv_lift ρ δ a⟩

private theorem avail_pull {Δ : Ctx S} {ρ : Ren Γ Δ} {Q : Assn I (A :: Γ)}
    (h : Function.Surjective (I.renEnv ρ)) (ha : (Q.ren ρ.lift).Avail) : Q.Avail := by
  intro γ w
  obtain ⟨δ, rfl⟩ := h γ
  obtain ⟨a, p, hp, hj⟩ := ha δ w
  change p ∈ Q.sat (I.renEnv ρ.lift (δ, a)) at hp
  rw [I.renEnv_lift] at hp
  exact ⟨a, p, hp, hj⟩

private theorem pull {Δ : Ctx S} {p : S.CTy} (r : CTm T Γ l p) (ρ : Ren Γ Δ)
    (h : Function.Surjective (I.renEnv ρ)) (ready : Ready (r.ren ρ)) : Ready r := by
  induction r generalizing Δ <;> try exact trivial
  case inhale ih => exact ⟨avail_pull h ready.1, ih _ (surj_lift h) ready.2⟩
  case exhale ih => exact ih _ (surj_lift h) ready
  case new ih => exact ih _ (surj_lift h) ready

private def Checks : CJudg T E → Prop
  | .reg μ _ r Q _ => μ = .tot → ∀ γ, (Q.sat γ).Nonempty → Ready r
  | _ => True

private theorem checked {j : CJudg T E} (d : CDer Sg E Ax j) : Checks j := by
  induction d <;> try exact trivial
  all_goals try assumption
  all_goals intro tot γ ⟨w, hw⟩
  all_goals try exact trivial
  case forgetReg => cases tot
  case inhale => cases tot
  case bot => exact hw.elim
  case conseq hp ih => exact ih tot γ ⟨w, hp γ hw⟩
  case or h g => exact hw.elim (fun p => h tot γ ⟨w, p⟩) (fun p => g tot γ ⟨w, p⟩)
  case frameReg ih =>
    obtain ⟨p, _, hp, _⟩ := hw
    exact ih tot γ ⟨p, hp⟩
  case roInv ih =>
    obtain ⟨p, _, hp, _⟩ := hw
    exact ih tot γ ⟨p, hp.1⟩
  case exReg r _ _ ih =>
    obtain ⟨a, ha⟩ := hw
    exact pull r Ren.wk (fun θ => ⟨(θ, a), I.renEnv_wk θ a⟩) (ih tot _ ⟨w, ha⟩)
  case new ih =>
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (supp (𝔸 := 𝔸) γ)
    exact ih tot (γ, I.ofName x) ⟨w, hw, Finset.disjoint_of_subset_left (supp_ofName_subset x)
      (Finset.disjoint_singleton_left.mpr hx)⟩
  case exhale e _ _ ih =>
    obtain ⟨_, f, _, hf, _⟩ := hw
    exact ih tot (γ, T.parts.val e γ) ⟨f, hf, rfl⟩
  case inhaleTotal ha _ ih =>
    obtain ⟨a, p, hp, z, hj⟩ := ha γ w.1.1
    refine ⟨ha, ih rfl (γ, a) ⟨((z, w.1.2), w.2), ((p, emp), .none), w, ⟨hp, rfl, rfl⟩, hw, ?_⟩⟩
    exact ⟨⟨join_comm hj, join_comm (join_emp _)⟩, join_comm (join_emp _)⟩

private theorem impossible {r : CTm T Γ l .reg} (h : ¬ ∃ γ, (P.sat γ).Nonempty) :
    CDer Sg E Ax (.reg μ L r P ε) :=
  .subEffectReg _ (.conseq _ (.bot _) (fun γ w hw => (h ⟨γ, w, hw⟩).elim)) (E.one_le _ _)

-- At an inhabited input, total mode supplies a value in the first
-- binder's sort. This makes the projection back onto Γ surjective.
private theorem both {Q : Assn I (A :: Γ)} {R : Assn I (B :: Γ)} {r : CTm T (B :: A :: Γ) l .reg}
    (d : CDer Sg E Ax (.reg μ L (.inhale A Q (.inhale B (R.ren Ren.wk.lift) r)) P ε))
    (h : ∃ γ, (P.sat γ).Nonempty) (tot : μ = .tot) : Q.Avail ∧ R.Avail := by
  obtain ⟨γ, hp⟩ := h
  obtain ⟨ha, hb, _⟩ := checked d tot γ hp
  obtain ⟨a, _⟩ := ha γ emp
  exact ⟨ha, avail_pull (fun δ => ⟨(δ, a), I.renEnv_wk δ a⟩) hb⟩

/-- Exchange independent inhales in either mode. No external availability
proof is required, even for an empty context sort or impossible input. -/
theorem swap_inhales {Q : Assn I (A :: Γ)} {R : Assn I (B :: Γ)}
    {r : CTm T (B :: A :: Γ) l .reg}
    (d : CDerOn Sg E Ax CRule.NoRoInv (.reg μ L (.inhale A Q (.inhale B (R.ren Ren.wk.lift) r)) P ε)) :
    CDer Sg E Ax (.reg μ L (.inhale B R (.inhale A (Q.ren Ren.wk.lift) (r.ren Ren.swap))) P ε) := by
  by_cases h : ∃ γ, (P.sat γ).Nonempty
  · exact inhale_exchange (fun e => (both d.toCDer h e).1) (fun e => (both d.toCDer h e).2) d
  · exact impossible h

/-- Undo the exchange at exactly the old mode and grade. -/
theorem unswap_inhales {Q : Assn I (A :: Γ)} {R : Assn I (B :: Γ)}
    {r : CTm T (B :: A :: Γ) l .reg}
    (d : CDerOn Sg E Ax CRule.NoRoInv
      (.reg μ L (.inhale B R (.inhale A (Q.ren Ren.wk.lift) (r.ren Ren.swap))) P ε)) :
    CDer Sg E Ax (.reg μ L (.inhale A Q (.inhale B (R.ren Ren.wk.lift) r)) P ε) := by
  by_cases h : ∃ γ, (P.sat γ).Nonempty
  · exact inhale_exchange_back (fun e => (both d.toCDer h e).2) (fun e => (both d.toCDer h e).1) d
  · exact impossible h

/-- Move a fresh binder after an independent inhale, inferring availability. -/
theorem delay_new {Q : Assn I (A :: Γ)} {r : CTm T (A :: .base I.loc :: Γ) l .reg}
    (d : CDerOn Sg E Ax CRule.NoRoInv (.reg μ L (.new (.inhale A (Q.ren Ren.wk.lift) r)) P ε)) :
    CDer Sg E Ax (.reg μ L (.inhale A Q (.new (r.ren Ren.swap))) P ε) := by
  by_cases h : ∃ γ, (P.sat γ).Nonempty
  · obtain ⟨γ, hp⟩ := h
    obtain ⟨n⟩ := (inferInstance : Nonempty 𝔸)
    exact new_inhale_exchange (fun tot => avail_pull (fun δ =>
      ⟨(δ, I.ofName n), I.renEnv_wk δ _⟩) (checked d.toCDer tot γ hp).1) d
  · exact impossible h

/-- A fresh binder does not localize the total availability check in
the pinned rules. One inhabited input forces global availability. -/
theorem fresh_inhale_requires {Q : Assn I (A :: .base I.loc :: Γ)}
    {r : CTm T (A :: .base I.loc :: Γ) l .reg}
    (d : CDer Sg E Ax (.reg .tot L (.new (.inhale A Q r)) P ε))
    (h : ∃ γ, (P.sat γ).Nonempty) : Q.Avail := by
  obtain ⟨γ, hp⟩ := h
  exact (checked d rfl γ hp).1

/-- Exact criterion for expanding a fresh cancellation at the original
grade. The condition also follows from a typing at *any* grade. -/
theorem fresh_cancellation_iff {r : CTm T Γ l .reg} {Q : Assn I (A :: .base I.loc :: Γ)}
    (ha : Q.AvailNu) (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (d : CDerOn Sg E Ax CRule.NoRoInv (.reg μ L r P ε)) :
    CDer Sg E Ax (.reg μ L (.new (.inhale A Q (.exhale .unit Q.wk r.wk.wk.wk))) P ε) ↔
      (μ = .tot → (∃ γ, (P.sat γ).Nonempty) → Q.Avail) := by
  constructor
  · rintro g tot ⟨γ, hp⟩
    exact (checked g tot γ hp).1
  · intro ok
    by_cases h : ∃ γ, (P.sat γ).Nonempty
    · exact fresh_cancellation_expand ha (fun tot => ok tot h) hd d
    · exact impossible h

private theorem removable {j : CJudg T E} (d : CDer Sg E Ax j) :
    ∀ {Γ : Ctx S} {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty} {Q : Assn I (A :: Γ)}
      {r : CTm T (A :: Γ) l .reg} {P : CAssn T Γ} {ε : E.E Γ},
      j = .reg μ L (.exhale A Q r) P ε → Assn.Exhalable Q P := by
  induction d <;> intro Γ μ l L A Q r P ε eq <;> cases eq
  case exhale =>
    rintro γ w ⟨q, f, hq, _, hj⟩
    exact ⟨_, q, f, ⟨hq.1, hq.2⟩, hj⟩
  case bot => exact fun _ _ h => h.elim
  case conseq ih => exact fun γ w h => ih rfl γ w (‹Assn.Entails _ _› γ h)
  case or a b => exact fun γ w h => h.elim (a rfl γ w) (b rfl γ w)
  case narrowReg ih => exact ih rfl
  case exReg ih =>
    rintro γ w ⟨y, hy⟩
    obtain ⟨b, q, f, hq, hj⟩ := ih rfl (γ, y) w hy
    exact ⟨b, q, f, mem_liftA_ren_wk_lift.mp hq, hj⟩
  case forgetReg ih => exact ih rfl
  case subEffectReg ih => exact ih rfl
  case thenReg ih => exact ih rfl
  case eqEffectReg ih _ => exact ih rfl
  case frameReg ih =>
    rintro γ w ⟨p, f, hp, _, hj⟩
    obtain ⟨b, q, f', hq, hj'⟩ := ih rfl γ p hp
    obtain ⟨g, _, k⟩ := join_assoc hj' hj
    exact ⟨b, q, g, hq, k⟩
  case roInv ih =>
    rintro γ w ⟨p, f, hp, _, hj⟩
    obtain ⟨b, q, f', hq, hj'⟩ := ih rfl γ p hp.1
    obtain ⟨g, _, k⟩ := join_assoc hj' hj
    exact ⟨b, q, g, hq, k⟩

/-- Necessary even for unrestricted typings at an arbitrary grade. -/
theorem havoc_requires {Q : Assn I Γ} {r : CTm T Γ l .reg}
    (d : CDer Sg E Ax (.reg μ L (CTm.havoc Q r) P ε)) :
    P.Entails ((liftA T Q).star .top) ∧
      (μ = .tot → (∃ γ, (P.sat γ).Nonempty) → (Q.wk (A := .unit)).Avail) := by
  constructor
  · intro γ w hw
    obtain ⟨_, q, f, hq, hj⟩ := removable d rfl γ w hw
    exact ⟨q, f, hq, trivial, hj⟩
  · rintro tot ⟨γ, hp⟩ δ w
    exact (checked d tot γ hp).1 (δ, PUnit.unit) w

/-- Expand havoc-absorb exactly when the stronger removal is supplied
and, at a live total input, its refill is globally available. -/
theorem havoc_absorb_iff {r : CTm T Γ l .reg} {Q Q' : Assn I Γ} (env : E.LeEnv)
    (ent : Q'.Entails Q) (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (d : CDerOn Sg E Ax CRule.NoRoInv (.reg μ L (CTm.havoc Q r) P ε)) :
    CDer Sg E Ax (.reg μ L (CTm.havoc Q' (CTm.havoc Q r)) P ε) ↔
      P.Entails ((liftA T Q').star .top) ∧
        (μ = .tot → (∃ γ, (P.sat γ).Nonempty) → (Q'.wk (A := .unit)).Avail) := by
  refine ⟨havoc_requires, fun ⟨owns, avail⟩ => ?_⟩
  by_cases h : ∃ γ, (P.sat γ).Nonempty
  · exact havoc_prepend env ent hd (fun tot => avail tot h) owns d
  · exact impossible h

/-- Repetition needs no extra availability proof. -/
theorem havoc_idem_expand {r : CTm T Γ l .reg} {Q : Assn I Γ} (env : E.LeEnv)
    (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (d : CDerOn Sg E Ax CRule.NoRoInv (.reg μ L (CTm.havoc Q r) P ε)) :
    CDer Sg E Ax (.reg μ L (CTm.havoc Q (CTm.havoc Q r)) P ε) :=
  (havoc_absorb_iff env (.refl Q) hd d).mpr (havoc_requires d.toCDer)

end SSA.ThreadS7.Arguments
