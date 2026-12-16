module

public import Silmaril.SSA.RefinedConcurrent.Defs
import Silmaril.Proofs.SSA.RefinedConcurrent.Sub
import Silmaril.Proofs.SSA.RefinedConcurrent.Fork
import Silmaril.Proofs.SSA.RefinedConcurrent.Transport
import Silmaril.Proofs.SSA.RefinedConcurrent.Reindex

/-!
# Value eta

Extends Neel Krishnaswami's *ssa-v2*, §6.1 of `notes/concurrent/theorems.md`.
Compare Krishnaswami’s `Conc/MetaEtaVal` at `c046b5a`. Here
contraction uses a direct induction through read-only invariance.
See `NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-refined-concurrent.md`.
-/

public section

namespace SSA.RefinedConcurrent.Proofs

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ Δ : Ctx S} {l k : S.LTy} {P : S.CTy}

variable {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T} {μ ν : Mode}
  {A B : S.Ty} {L : LTyR T.parts Γ l} {U D : CAssn T Γ} {ε : 𝓔.E Γ}

private theorem both {E : CAssn T Δ} {σ τ : Subst Γ Δ} (r : CTm T Γ l .reg)
    (ha : ν = .tot → Available r) (h : ∀ δ, (E.sat δ).Nonempty → I.substEnv σ δ = I.substEnv τ δ) :
    Agree ν E (r.subst σ) (r.subst τ) ∧ Agree ν E (r.subst τ) (r.subst σ) :=
  ⟨agree_subst r ha h, agree_subst r ha (fun δ hd => (h δ hd).symm)⟩

private theorem pair_agrees (v : Tm S .pure Γ (.prod A B)) (r : CTm T (.prod A B :: Γ) l .reg)
    (ha : ν = .tot → Available r) :
    Agree ν (Assn.pairTop v) (r.subst Subst.pair) (r.subst₁ v).wk.wk ∧
      Agree ν (Assn.pairTop v) (r.subst₁ v).wk.wk (r.subst Subst.pair) := by
  simp only [CTm.wk_eq_subst, CTm.subst₁, CTm.subst_subst]
  apply both r ha
  rintro ⟨⟨γ, x⟩, y⟩ ⟨_, h⟩
  change T.parts.val v γ = (x, y) at h
  rw [T.val_eq] at h
  simp only [Subst.pair, I.substEnv_comp, I.substEnv_cons, I.substEnv_id, I.substEnv_wk₂,
    I.substEnv_ofRen, I.renEnv_wk, h, Ref.Model.val, Ref.Model.var]

private theorem branch_agrees {Z C : S.Ty} {X : CAssn T (C :: Γ)} (v : Tm S .pure Γ Z)
    (w : Tm S .pure (C :: Γ) Z) (r : CTm T (Z :: Γ) l .reg) (ha : ν = .tot → Available r)
    (hv : ∀ γ a, (X.sat (γ, a)).Nonempty → I.val v γ = I.val w (γ, a)) :
    Agree ν X (r.substTop w) (r.subst₁ v).wk ∧ Agree ν X (r.subst₁ v).wk (r.substTop w) := by
  simp only [CTm.wk_eq_subst, CTm.subst₁, CTm.subst_subst]
  apply both r ha
  rintro ⟨γ, x⟩ h
  simp only [I.substEnv_comp, I.substEnv_cons, I.substEnv_id, I.substEnv_wk,
    I.substEnv_ofRen, I.renEnv_wk, hv γ x h]

private theorem left_agrees (v : Tm S .pure Γ (.sum A B)) (r : CTm T (.sum A B :: Γ) l .reg)
    (ha : ν = .tot → Available r) :
    Agree ν (Assn.inlTop v) (r.substTop (.inl (.var .z))) (r.subst₁ v).wk ∧
      Agree ν (Assn.inlTop v) (r.subst₁ v).wk (r.substTop (.inl (.var .z))) := by
  apply branch_agrees v _ r ha
  rintro γ a ⟨_, h⟩
  change T.parts.val v γ = Sum.inl a at h
  simpa only [T.val_eq, Ref.Model.val, Ref.Model.var] using h

private theorem right_agrees (v : Tm S .pure Γ (.sum A B)) (r : CTm T (.sum A B :: Γ) l .reg)
    (ha : ν = .tot → Available r) :
    Agree ν (Assn.inrTop v) (r.substTop (.inr (.var .z))) (r.subst₁ v).wk ∧
      Agree ν (Assn.inrTop v) (r.subst₁ v).wk (r.substTop (.inr (.var .z))) := by
  apply branch_agrees v _ r ha
  rintro γ a ⟨_, h⟩
  change T.parts.val v γ = Sum.inr a at h
  simpa only [T.val_eq, Ref.Model.val, Ref.Model.var] using h

private inductive Split (ν : Mode) :
    {Γ : Ctx S} → {l : S.LTy} → CTm T Γ l .reg → CTm T Γ l .reg → Prop
  | pair {Γ : Ctx S} {l : S.LTy} {A B : S.Ty} {v : Tm S .pure Γ (.prod A B)}
      {t : CTm T (B :: A :: Γ) l .reg} {s : CTm T Γ l .reg} :
      Agree ν (Assn.pairTop v) t s.wk.wk → Split ν (.letpair v t) s
  | sum {Γ : Ctx S} {l : S.LTy} {A B : S.Ty} {v : Tm S .pure Γ (.sum A B)}
      {t : CTm T (A :: Γ) l .reg} {u : CTm T (B :: Γ) l .reg} {s : CTm T Γ l .reg} :
      Agree ν (Assn.inlTop v) t s.wk → Agree ν (Assn.inrTop v) u s.wk → Split ν (.case v t u) s

private theorem Split.wk {r s : CTm T Γ l .reg} (h : Split ν r s) (C : S.Ty) :
    Split ν (r.wk (A := C)) s.wk := by
  rw [CTm.wk_eq_subst, CTm.wk_eq_subst]
  let σ := Subst.ofRen (Ren.wk (Γ := Γ) (A := C))
  cases h with
  | pair e =>
    have t := agree_reindex e σ.lift.lift
    simp only [csubst, CTm.subst_wk] at t
    exact .pair t
  | sum e f =>
    have t := agree_reindex e σ.lift
    have u := agree_reindex f σ.lift
    simp only [csubst, CTm.subst_wk] at t u
    exact .sum t u

private def Contracts (Sg : Specs I) (𝓔 : CEffAlg T) (Ax : CAx T) (ν : Mode) : CJudg T 𝓔 → Prop
  | .reg μ L r U ε => (ν = .tot → μ = .tot) → ∀ {s}, Split ν r s →
      Updated Sg 𝓔 Ax true false (.reg ν L s U ε)
  | _ => True

private theorem contract_branch (hC : 𝓔.ThreadCongr) (hm : ν = .tot → μ = .tot)
    {X : CAssn T (A :: Γ)} {r : CTm T (A :: Γ) l .reg} {s : CTm T Γ l .reg}
    (h : Updated Sg 𝓔 Ax true false (.reg μ L.wk r (U.wk.and X) (𝓔.wk ε))) (z : Agree ν X r s.wk) :
    Updated Sg 𝓔 Ax true false (.reg ν L s (U.wk.and X).ex ε) :=
  inherit_step (.exReg _ (replace_assuming hC hm h z (fun _ w p => ⟨w, p.2⟩))) rfl

set_option maxHeartbeats 1000000 in
private theorem contract_step (hC : 𝓔.ThreadCongr) {j : CJudg T 𝓔} {c : CRule}
    (st : CStep Sg 𝓔 Ax (fun i => Updated Sg 𝓔 Ax true false i ∧ Contracts Sg 𝓔 Ax ν i) c j)
    (hc : inherited false c) : Contracts Sg 𝓔 Ax ν j := by
  cases st
  all_goals try exact True.intro
  all_goals cases hc
  all_goals intro hm s z
  case bot => exact inherit_step (.bot _) rfl
  case conseq h e => exact consequence (h.2 hm z) e
  case subEffectReg h e => exact sub_effect (h.2 hm z) e
  case forgetReg h => exact h.2 (fun _ => rfl) z
  case or h g => exact inherit_step (.or _ (h.2 hm z) (g.2 hm z)) rfl
  case exReg h => exact inherit_step (.exReg _ (h.2 hm (z.wk _))) rfl
  case frameReg h F => exact inherit_step (.frameReg _ (h.2 hm z) F) rfl
  case thenReg h δ => exact inherit_step (.thenReg _ (h.2 hm z) δ) rfl
  case roInv h hp A F δ => exact inherit_step (.roInv _ (h.2 hm z) hp A F δ) rfl
  case letpair v r ε h =>
    cases z with
    | pair e =>
      have t := contract_branch hC hm h.1 e
      refine consequence (inherit_step (.exReg _ t) rfl) ?_
      exact fun γ _ p => ⟨(T.parts.val v γ).1,(T.parts.val v γ).2, p, rfl⟩
  case case v r u ε δ h g =>
    cases z with
    | sum e f =>
      have t := sub_effect (contract_branch hC hm h.1 e) (𝓔.le_join_left _ ε δ)
      have u := sub_effect (contract_branch hC hm g.1 f) (𝓔.le_join_right _ ε δ)
      refine consequence (inherit_step (.or _ t u) rfl) ?_
      intro γ _ p
      cases eq : T.parts.val v γ with
      | inl a => exact Or.inl ⟨a, p, eq⟩
      | inr b => exact Or.inr ⟨b, p, eq⟩
  all_goals cases z

private theorem contracts (hC : 𝓔.ThreadCongr) {j : CJudg T 𝓔} (d : Updated Sg 𝓔 Ax true false j) :
    Contracts Sg 𝓔 Ax ν j := by
  induction d
  case step hc st ds ih => exact contract_step hC (st.mono (fun i x => ⟨ds i x, ih i x⟩)) hc
  all_goals try exact True.intro
  all_goals intro hm s z
  case narrowReg e ih => exact .narrowReg _ (ih hm z) e
  all_goals cases z

/-- Product η in both directions with the exact effect. -/
theorem prod_eta (hC : 𝓔.ThreadCongr) (v : Tm S .pure Γ (.prod A B))
    (r : CTm T (.prod A B :: Γ) l .reg) (ha : μ = .tot → Available r) :
    Updated Sg 𝓔 Ax true false (.reg μ L (.letpair v (r.subst Subst.pair)) U ε) ↔
      Updated Sg 𝓔 Ax true false (.reg μ L (r.subst₁ v) U ε) := by
  obtain ⟨e, f⟩ := pair_agrees v r ha
  refine ⟨fun h => contracts hC h id (.pair e), fun h => ?_⟩
  have t := weaken_region (weaken_region h A) B
  refine inherit_step (.letpair _ ?_) rfl
  exact replace_assuming hC id (consequence t (fun _ _ p => p.1)) f (fun _ w p => ⟨w, p.2⟩)

/-- Sum η in both directions. Existentially close each branch and
    use the disjoint cases of the scrutinee. -/
theorem sum_eta (hC : 𝓔.ThreadCongr) (v : Tm S .pure Γ (.sum A B))
    (r : CTm T (.sum A B :: Γ) l .reg) (ha : μ = .tot → Available r) :
    Updated Sg 𝓔 Ax true false (.reg μ L
      (.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))) U ε) ↔
      Updated Sg 𝓔 Ax true false (.reg μ L (r.subst₁ v) U ε) := by
  obtain ⟨e, f⟩ := left_agrees v r ha
  obtain ⟨i, j⟩ := right_agrees v r ha
  refine ⟨fun h => contracts hC h id (.sum e i), fun h => ?_⟩
  refine sub_effect (inherit_step (.case _ ?_ ?_) rfl) (𝓔.join_le (𝓔.le_refl U ε) (𝓔.le_refl U ε))
  · exact replace_assuming hC id (consequence (weaken_region h A) (fun _ _ p => p.1)) f (fun _ w p => ⟨w, p.2⟩)
  · exact replace_assuming hC id (consequence (weaken_region h B) (fun _ _ p => p.1)) j (fun _ w p => ⟨w, p.2⟩)

/-- Either partial typing suffices to derive the product equation. -/
theorem prod_equation (hC : 𝓔.ThreadCongr) (v : Tm S .pure Γ (.prod A B))
    (r : CTm T (.prod A B :: Γ) l .reg) {b : Bool}
    (h : Updated Sg 𝓔 Ax true false (.reg .part L (.letpair v (r.subst Subst.pair)) U ε) ∨
      Updated Sg 𝓔 Ax true false (.reg .part L (r.subst₁ v) U ε)) :
    Updated Sg 𝓔 Ax true false (.eqReg b L (.letpair v (r.subst Subst.pair)) (r.subst₁ v) U) := by
  rcases h with h | h
  · exact inherit_step (.prodEta h ((prod_eta (μ := .part) hC v r nofun).mp h)) rfl
  · exact inherit_step (.prodEta ((prod_eta (μ := .part) hC v r nofun).mpr h) h) rfl

/-- Either partial typing suffices to derive the sum equation. -/
theorem sum_equation (hC : 𝓔.ThreadCongr) (v : Tm S .pure Γ (.sum A B))
    (r : CTm T (.sum A B :: Γ) l .reg) {b : Bool}
    (h : Updated Sg 𝓔 Ax true false (.reg .part L
      (.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))) U ε) ∨
      Updated Sg 𝓔 Ax true false (.reg .part L (r.subst₁ v) U ε)) :
    Updated Sg 𝓔 Ax true false (.eqReg b L
      (.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))) (r.subst₁ v) U) := by
  rcases h with h | h
  · exact inherit_step (.sumEta h ((sum_eta (μ := .part) hC v r nofun).mp h)) rfl
  · exact inherit_step (.sumEta ((sum_eta (μ := .part) hC v r nofun).mpr h) h) rfl

end SSA.RefinedConcurrent.Proofs
