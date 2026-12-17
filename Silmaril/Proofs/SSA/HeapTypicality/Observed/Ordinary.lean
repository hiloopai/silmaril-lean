module

public import Silmaril.SSA.HeapTypicality.Observed.Defs

/-! From the backward heap test to a derivation with ordinary replies.
Bind the specification parameter and the observation answer by the region
existential rule. Neither requires a pure selector. -/

public section
namespace SSA.HeapTypicality.Observed.Proofs
open Ref Nom SSA.Std SepAlg BaseStructure BasePreservation.ObservationRelay
open Silmaril.SSA.RestrictiveExits.Sequential (residual residual_smul)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A B : sig.Ty} {d n : ℕ}
  {r : RTm (model N) Γ (.arr A) .reg} {P : Assn (model N) Γ}

local notation "I" => model N
local notation "E" => effects N
local macro "ordinary" : term => `(by unfold Ordinary; decide)

private abbrev Free (r : RTm I Γ (.arr A) .reg) (P : Assn I Γ) :=
  On (specs N) E Ordinary (.reg .part (.arr A .top .one) r P Fx.none)

private theorem move (h : Free r P) (ρ : Ren Γ Δ) : Free (r.ren ρ) (P.ren ρ) := by
  have k := on_subst (heapSubst N) ordinary (fun _ => ordinary) h (Subst.ofRen ρ) (fun a => (a.1 rfl).elim)
  simp only [subst, ctx, csubst, subst_ofRen] at k
  refine .conseq ordinary k ?_
  intro δ w hw
  change w ∈ P.sat ((I).substEnv (Subst.ofRen ρ) δ)
  rwa [Model.substEnv_ofRen]

private def Covered (r : RTm I Γ (.arr A) .reg) : Prop :=
  ∃ P, Free r P ∧ ∀ γ, safe r γ ⊆ P.sat γ

private noncomputable def freshPre (U : Assn I (.base .loc :: Γ)) : Assn I Γ where
  sat γ := {w | ∀ b : N, b ∉ supp γ → w ∈ U.sat (γ, b)}
  smul_mem π γ w h := by
    intro a ha
    obtain ⟨b, rfl⟩ := π.val.surjective a
    rw [supp_smul] at ha
    exact U.smul_mem π (γ, b) w (h b (fun hb => ha (Finset.mem_map.mpr ⟨b, hb, rfl⟩)))

private noncomputable def wand (H U : Assn I Γ) : Assn I Γ where
  sat γ := {g | ∀ p ∈ H.sat γ, ∀ w, Join p g w → w ∈ U.sat γ}
  smul_mem π γ g h := by
    intro p hp w j
    have x := H.smul_mem π⁻¹ _ _ hp
    have k := NomSepAlg.join_smul π⁻¹ j
    rw [inv_smul_smul] at x k
    simpa using U.smul_mem π γ _ (h _ x _ k)

private theorem ordinaryObs {H : Assn I (B :: Γ)} (hf : ∀ γ, (H.fam γ).Functional)
    {t : RTm I (B :: Γ) (.arr A) .reg} (c : Covered t) : Covered (.observe B H t) := by
  obtain ⟨U, ht, le⟩ := c
  let e : Tm sig .pure (B :: Γ) B := .var .z
  let H' := H.ren (Ren.wk (A := B)).lift
  let R := (H'.subst e).star (wand H U)
  have get (γ : (I).env Γ) (b : (I).ty B) : (H'.subst e).sat (γ, b) = H.sat (γ, b) := by
    change H.sat ((I).renEnv Ren.wk.lift ((γ, b), (I).val e (γ, b))) = _
    rw [Model.renEnv_lift, Model.renEnv_wk, Model.val_var]; rfl
  refine ⟨R.ex, .exReg ordinary ?_, ?_⟩
  · refine .subEffectReg (ε := Fx.one.both .none) ordinary
      (.observe (𝓔 := E) (ε := Fx.none) ordinary e ?_ (.conseq ordinary (move ht Ren.wk.lift) ?_)) (Fx.le_none _)
    · rintro ⟨γ, b⟩
      rw [RTm.fam_ren, Model.renEnv_wk]
      exact hf γ
    · rintro ⟨⟨γ, b⟩, z⟩ w ⟨⟨p, g, hp, hg, j⟩, hz⟩
      change z = (I).val e (γ, b) at hz
      change p ∈ (H'.subst e).sat (γ, b) at hp
      rw [get] at hp
      change w ∈ U.sat ((I).renEnv Ren.wk.lift ((γ, b), z))
      rw [Model.renEnv_lift, Model.renEnv_wk, hz, Model.val_var]
      exact hg p hp w j
  · rintro γ w ⟨b, p, g, hp, j, h⟩
    exact ⟨b, p, g, (get γ b).symm ▸ hp, fun q hq u k => le _ (h q hq u k), j⟩

section Operation
variable {f : SEOp} (v : Tm sig .pure Γ (sig.esrc f))

private noncomputable def rest (U : Assn I (sig.etrg f :: Γ)) : Assn I (((specs N).sp f).G :: Γ) where
  sat δ := residual (specs N) .unit f ((I).val v δ.1) δ.2 () (fun b => U.sat (δ.1, b))
  smul_mem π δ g h := by
    change π • g ∈ residual (specs N) .unit f ((I).val v (π • δ.1)) (π • δ.2) () _
    rw [Model.val_smul]
    exact residual_smul π (fun b w k => U.smul_mem π (δ.1, b) w k) h

private theorem ordinaryOp {t : RTm I (sig.etrg f :: Γ) (.arr A) .reg} (c : Covered t) :
    Covered (.op f v t) := by
  obtain ⟨U, ht, le⟩ := c
  let G := ((specs N).sp f).G
  let e : Tm sig .pure (G :: Γ) G := .var .z
  let R := (((specs N).sp f).preAt v.wk e).star (rest v U)
  have eq (γ : (I).env Γ) (z : (I).ty G) : (I).val v.wk (γ, z) = (I).val v γ :=
    ((I).val_ren v _ _).trans (congrArg _ ((I).renEnv_wk γ z))
  refine ⟨R.ex, .exReg ordinary ?_, ?_⟩
  · refine .subEffectReg (ε := (actFx f).both .none) ordinary
      (.op (𝓔 := E) (ε := Fx.none) ordinary v.wk e (.conseq ordinary (move ht Ren.wk.lift) ?_)) (Fx.le_none _)
    rintro ⟨⟨γ, z⟩, b⟩ w ⟨p, g, hp, hg, j⟩
    change p ∈ ((specs N).sp f).post ((I).val v.wk (γ, z)) ((I).val e (γ, z)) b at hp
    rw [eq, Model.val_var] at hp
    change w ∈ U.sat ((I).renEnv Ren.wk.lift ((γ, z), b))
    rw [Model.renEnv_lift, Model.renEnv_wk]
    exact hg b (fun _ => by rw [supp_unit]; exact Finset.disjoint_empty_right _) p hp w j
  · rintro γ w ⟨z, _, p, g, hp, hg, j⟩
    refine ⟨z, p, g, ?_, fun b hb q hq u k => le _ (hg b hb q hq u k), j⟩
    change p ∈ ((specs N).sp f).pre ((I).val v.wk (γ, z)) ((I).val e (γ, z))
    rw [eq, Model.val_var]
    exact hp

end Operation

private theorem cover (hr : Path A d n r) : Covered r := by
  induction hr with
  | jump v => exact ⟨.top, .app ordinary (.stoup ordinary) v (Fx.one_le _), fun _ _ _ => trivial⟩
  | abort v => exact ⟨.top, .subEffectReg ordinary (.abort ordinary v) (Fx.one_le _), fun _ _ _ => trivial⟩
  | observe H hf _ ih => exact ordinaryObs hf ih
  | op _ v _ ih => exact ordinaryOp v ih
  | new _ ih =>
    obtain ⟨U, d, h⟩ := ih
    refine ⟨freshPre U, .subEffectReg (ε := Fx.detNb.both .none) ordinary
      (.new (𝓔 := E) (ε := Fx.none) ordinary (.conseq ordinary d ?_)) (Fx.le_none _),
      fun γ w k b hb => h _ (k b hb)⟩
    rintro ⟨γ, b⟩ w ⟨k, hb⟩
    change N at b
    change Disjoint (supp (𝔸 := N) b) (supp γ) at hb
    rw [supp_name, Finset.disjoint_singleton_left] at hb
    exact k b hb
  | let_ v _ ih =>
    obtain ⟨U, d, h⟩ := ih
    refine ⟨U.subst v, .let_ ordinary (.conseq ordinary d ?_), fun _ _ k => h _ k⟩
    rintro ⟨γ, b⟩ w ⟨k, hb⟩
    change b = (I).val v γ at hb
    subst b
    exact k
  | letpair v _ ih =>
    obtain ⟨U, d, h⟩ := ih
    refine ⟨(U.and (Assn.pairTop v)).ex.ex, .letpair ordinary (.conseq ordinary d ?_), ?_⟩
    · rintro ⟨⟨γ, b⟩, c⟩ w ⟨⟨b', c', k, e⟩, e'⟩
      have ee : (b', c') = (b, c) := e.symm.trans e'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ee
      exact k
    · exact fun γ _ k => ⟨((I).val v γ).1, ((I).val v γ).2, h _ k, rfl⟩
  | case v _ _ i j =>
    obtain ⟨U, a, h⟩ := i
    obtain ⟨V, b, k⟩ := j
    refine ⟨(U.and (Assn.inlTop v)).ex.or (V.and (Assn.inrTop v)).ex,
      .subEffectReg (ε := Fx.none.both .none) ordinary (.case (𝓔 := E) (ε := Fx.none) (ε' := Fx.none)
        ordinary (.conseq ordinary a ?_) (.conseq ordinary b ?_)) (Fx.le_none _), ?_⟩
    · rintro ⟨γ, x⟩ w ⟨(⟨y, hy, e⟩ | ⟨y, _, e⟩), he⟩
      · have ee : y = x := Sum.inl.inj (e.symm.trans he)
        subst y
        exact hy
      · cases e.symm.trans he
    · rintro ⟨γ, x⟩ w ⟨(⟨y, _, e⟩ | ⟨y, hy, e⟩), he⟩
      · cases e.symm.trans he
      · have ee : y = x := Sum.inr.inj (e.symm.trans he)
        subst y
        exact hy
    · intro γ w hw
      simp only [safe] at hw
      cases e : (I).val v γ with
      | inl x =>
        rw [e] at hw
        exact .inl ⟨x, h _ hw, e⟩
      | inr y =>
        rw [e] at hw
        exact .inr ⟨y, k _ hw, e⟩

theorem checkSafe (hr : Path A d n r) (h : ∀ γ, P.sat γ ⊆ safe r γ) :
    On (specs N) E Ordinary (.reg .part (.arr A .top .one) r P Fx.none) := by
  obtain ⟨_, d, le⟩ := cover hr
  exact .conseq ordinary d (fun γ => (h γ).trans (le γ))

end SSA.HeapTypicality.Observed.Proofs
