module

public import Silmaril.SSA.Refinement.NoFault.Bridge.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolResume.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolSeq.Thms

/-! Adapted from Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Thread/PoolSeq.lean`.
The split uses run soundness and the fifth test includes joint deadlock. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.Context.Proofs

universe u

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A Y : Type u} [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}
  {E : Pool.Env 𝔸 W Fml Y}

variable {Z : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

section Resume

variable {E : Pool.Env 𝔸 W Fml Y} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {F : E.Q → Prop}
  {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}

omit [Nominal 𝔸 Z] in
private theorem q_same {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (h : FRelOf sem E (Sound M sem E) d u v) :
    v.2.2.2.2 = u.2.2 := by
  obtain ⟨D, σ, q⟩ := u
  obtain ⟨D₁, σ₁, σ₂, g₁, q₁⟩ := v
  obtain ⟨ρ₁, -, hJ, -⟩ := h
  cases hJ
  rfl

omit [Nominal 𝔸 Z] in
private theorem end_unique {D' D₁ : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {q' : E.Q}
    {σ₁ : Cfg 𝔸 S W Fml Z} {x' : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q}
    (h : FRelOf sem E (Sound M sem E) d (D', σ', q') (D₁, σ₁, x')) (he : σ'.pool.dom = ∅) :
    σ₁.pool.dom = ∅ ∧
      ∀ (D₂ : Finset 𝔸) (u₂ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q),
        BRel sem E d (D₂, σ₁, x') u₂ → u₂.2 = (σ', q') := by
  obtain ⟨ρ₁, hP, hJ, -⟩ := h
  cases hJ with
  | @mk _ _ _ _ σ₂ g₁ _ hsp hside hfit hsub hids =>
    have he₁ : σ₁.pool.dom = ∅ := by
      rw [← hP.pool.dom_eq]
      exact Finset.subset_empty.1 (he ▸ hsp.pool_sub_left)
    refine ⟨he₁, ?_⟩
    rintro D₂ ⟨D₃, σ'', q''⟩ ⟨τ₁, ρ, hU, hP₂, hJ₂, -⟩
    have ho : σ₁.out.dom = ∅ := Finset.eq_empty_of_forall_notMem fun a ha => by
      obtain ⟨y, hy⟩ := FMap.mem_dom_iff.1 ha
      obtain ⟨y', -, hx, -⟩ := hP.out.left hy
      exact hx
    have hU' : Unret ∅ σ₁ τ₁ := ho ▸ hU
    obtain rfl := hU'.eq_of_empty
    obtain rfl : ρ = ρ₁ := PRel.cont_func hP hP₂
    cases hJ₂ with
    | mk hsp₂ _ _ _ _ =>
      obtain rfl := hsp₂.func hsp
      rfl

end Resume

section Core

variable {E : Pool.Env 𝔸 W Fml Y} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {D : Finset 𝔸}
  {σ₁ σ₁' : Cfg 𝔸 S W Fml Z} {x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q}
  {u u₂ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}

omit [Nominal 𝔸 Z] in
theorem sound_reach (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hle : PoolLe M sem (E.resume M sem d fun _ => False) D σ₁ σ₁' x)
    (hR : FRelOf sem E (Sound M sem E) d u (D, σ₁, x)) (hB : BRel sem E d (D, σ₁', x) u₂)
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (hr : (sys M sem E).Reach u u') :
    ∃ u₂', (sys M sem E).Reach u₂ u₂' ∧ u₂'.2.2 = u'.2.2 := by
  obtain ⟨⟨D₁, σ₁₁, x'⟩, hr₁, hF'⟩ := (resume_split_sound hW).reach hR hr
  have hc : Covers M sem (E.resume M sem d fun _ => False) D σ₁ x x' :=
    ⟨D₁, σ₁₁, reach_resume_iff.2 hr₁⟩
  obtain ⟨D₂, σ₁₂, hr₂⟩ := hle.covers x' hc
  obtain ⟨u₂', hr₃, hB₃⟩ := (resume_merge hW hM).reach hB (reach_resume_iff.1 hr₂)
  have e := q_same hF'
  exact ⟨u₂', hr₃, hB₃.q_eq.trans e⟩

omit [Nominal 𝔸 Z] in
theorem sound_ends (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hle : PoolLe M sem (E.resume M sem d fun _ => False) D σ₁ σ₁' x)
    (hR : FRelOf sem E (Sound M sem E) d u (D, σ₁, x)) (hB : BRel sem E d (D, σ₁', x) u₂)
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {q' : E.Q}
    (hr : (sys M sem E).Reach u (D', σ', q')) (he : σ'.pool.dom = ∅) :
    ∃ D'', (sys M sem E).Reach u₂ (D'', σ', q') := by
  obtain ⟨⟨D₁, σ₁₁, x'⟩, hr₁, hF'⟩ := (resume_split_sound hW).reach hR hr
  obtain ⟨he₁, hinv⟩ := end_unique hF' he
  have hends : Ends M sem (E.resume M sem d fun _ => False) D σ₁ x σ₁₁ x' :=
    ⟨he₁, D₁, reach_resume_iff.2 hr₁⟩
  obtain ⟨-, D₂, hr₂⟩ := hle.ends _ _ hends
  obtain ⟨⟨D₃, σ'', q''⟩, hr₃, hB₃⟩ := (resume_merge hW hM).reach hB (reach_resume_iff.1 hr₂)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hinv D₂ _ hB₃)
  exact ⟨D₃, hr₃⟩

omit [Nominal 𝔸 Z] in
theorem sound_infs (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hle : PoolLe M sem (E.resume M sem d fun _ => False) D σ₁ σ₁' x)
    (hR : FRelOf sem E (Sound M sem E) d u (D, σ₁, x)) (hB : BRel sem E d (D, σ₁', x) u₂)
    (hi : (sys M sem E).Inf u) : (sys M sem E).Inf u₂ := by
  have h₁ : (W3r M sem E d).joined.Inf (D, σ₁, x) := (resume_split_sound hW).inf hR hi
  have h₂ : Infs M sem (E.resume M sem d fun _ => False) D σ₁ x :=
    inf_resume_iff.2 (Sys3.inf_apart_false_iff.2 h₁)
  have h₃ := inf_resume_iff.1 (hle.infs h₂)
  exact (resume_merge hW hM).inf hB (Sys3.inf_apart_false_iff.1 h₃)

omit [Nominal 𝔸 Z] in
theorem sound_div (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (F : E.Q → Prop)
    (hle : PoolLe M sem (E.resume M sem d F) D σ₁ σ₁' x)
    (hR : FRelOf sem E (Sound M sem E) d u (D, σ₁, x)) (hB : BRel sem E d (D, σ₁', x) u₂)
    (hmk : ∀ q B N l q', ¬ E.move q B N l true q')
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (hr : (sys M sem E).Reach u u') (hFu : F u'.2.2)
    (hd : (sys M sem E).Div u') :
    ∃ u₂', (sys M sem E).Reach u₂ u₂' ∧ F u₂'.2.2 ∧ (sys M sem E).Div u₂' := by
  obtain ⟨v', hr₁, hF'⟩ := (resume_split_sound hW).reach hR hr
  have hd₁ : (W3r M sem E d).joined.Div v' := (resume_split_sound hW).div hF' hd
  have hFv' : F v'.2.2.2.2 := by
    rw [(q_same hF')]
    exact hFu
  have hkeep := w3r_keep (M := M) (sem := sem) (d := d) F
  have hkeepS : ∀ s s', (W3r M sem E d).joined.SReach s s' → F s.2.2.2.2 → F s'.2.2.2.2 := by
    intro s s' hs hF
    induction hs with
    | refl => exact hF
    | tail _ ht ih => exact hkeep _ _ ih ht
  have hnomark : ∀ s s', ¬ (W3r M sem E d).m s true s' := fun s s' hm => by
    obtain ⟨B, N, l, hmE⟩ := w3r_move hm
    exact hmk _ _ _ _ _ hmE
  have hstuck' : ∀ s acc s', F s.2.2.2.2 → ¬ (W3r M sem E d).m s acc s' :=
    fun s acc s' hF hm => by
      obtain ⟨B, N, l, hmE⟩ := w3r_move hm
      exact hstuck _ hF _ _ _ _ _ hmE
  rcases Sys3.div_cases (fun v => F v.2.2.2.2) hd₁ with ⟨s', hs, hdiv⟩ | ⟨s', hs, hbot⟩ | hinf
  · -- the first pool diverges
    have hFs := hkeepS _ _ hs hFv'
    obtain ⟨D₁, σ₁₁, x'⟩ := s'
    have hda : DivAt M sem (E.resume M sem d F) D σ₁ x x' :=
      ⟨D₁, σ₁₁, reach_resume_iff.2 (hr₁.trans hs.reach), div_resume_iff.2 hdiv⟩
    obtain ⟨D₂, σ₁₂, hr₂, hd₂⟩ := hle.divAt x' hda
    obtain ⟨u₂', hr₃, hB₃⟩ := (resume_merge hW hM).reach hB (reach_resume_iff.1 hr₂)
    refine ⟨u₂', hr₃, ?_, (resume_merge hW hM).div hB₃
      (Sys3.div_joined_of_apart (div_resume_iff.1 hd₂))⟩
    rw [hB₃.q_eq]
    exact hFs
  · -- a thread that goes on is at `⊥`
    have hFs := hkeepS _ _ hs hFv'
    obtain ⟨D₁, σ₁₁, x'⟩ := s'
    have hc : Covers M sem (E.resume M sem d F) D σ₁ x x' :=
      ⟨D₁, σ₁₁, reach_resume_iff.2 (hr₁.trans hs.reach)⟩
    obtain ⟨D₂, σ₁₂, hr₂⟩ := hle.covers x' hc
    obtain ⟨u₂', hr₃, hB₃⟩ := (resume_merge hW hM).reach hB (reach_resume_iff.1 hr₂)
    refine ⟨u₂', hr₃, ?_, (resume_merge hW hM).div hB₃
      (Sys.Div.of_bot (S := (W3r M sem E d).joined) (Or.inr hbot))⟩
    rw [hB₃.q_eq]
    exact hFs
  · -- the threads that go on step for ever
    have hi : ((W3r M sem E d).apart fun v => F v.2.2.2.2).Inf v' :=
      Sys3.inf_apart_of_infB hkeep hFv' hinf
    have hi₀ : Infs M sem (E.resume M sem d F) D σ₁ x :=
      inf_resume_iff.2 (Sys.Inf.of_reach (Sys3.reach_apart_iff.2 hr₁) hi)
    have hi₂ := inf_resume_iff.1 (hle.infs hi₀)
    obtain ⟨s₁, hr₂, hFs₁, hi₃⟩ := Sys3.inf_apart_reach hnomark hi₂
    have hd₃ : (W3r M sem E d).joined.Div s₁ := Sys3.div_of_inf_apart hkeep hstuck' hFs₁ hi₃
    obtain ⟨u₂', hr₃, hB₃⟩ := (resume_merge hW hM).reach hB hr₂
    refine ⟨u₂', hr₃, ?_, (resume_merge hW hM).div hB₃ hd₃⟩
    rw [hB₃.q_eq]
    exact hFs₁

end Core

end SSA.Refinement.Context.Proofs
