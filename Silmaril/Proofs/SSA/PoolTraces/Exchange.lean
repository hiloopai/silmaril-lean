module

public import Silmaril.Proofs.SSA.PoolTraces.Windows

/-! Adapt resumption and replacement to prefixes with open returns.
Iterate replacement over any finite set of live threads.

Based on Neel Krishnaswami’s *ssa-v2*, `lean/SSA/Thread/`,
`PoolSeq`, `PoolReplace`. -/

@[expose] public section

namespace SSA.Pool.PoolTraces.Proofs

universe u

open SSA Nom SepAlg SSA.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

structure Laws (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) : Prop where
  hW : NomSepAlg.W1 𝔸 W
  hM : ∀ a, M.PersAct a
  hE : M.Equivariant
  hI : M.NoInvent
  hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ)

variable {Y Z : Type u} [Nominal 𝔸 Y] [Nominal 𝔸 Z] {R : Discipline M sem Y}
  {E : Env 𝔸 W Fml Y} {d : Z → Tr 𝔸 Fml S Y}
  {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}

omit [Nominal 𝔸 Z] in
/-- The state of `E` is the same in the two readings. -/
theorem Forward.q_eq {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (h : Forward R E d u v) :
    v.2.2.2.2 = u.2.2 := by
  obtain ⟨D, σ, q⟩ := u
  obtain ⟨D₁, σ₁, σ₂, g₁, q₁⟩ := v
  obtain ⟨ρ₁, -, hJ, -⟩ := h
  cases hJ
  rfl

omit [Nominal 𝔸 Z] in
/-- A pool that goes on, with no thread: the pool beside the environment that goes on has no thread
and no result, and it is the reading of that pool only. -/
theorem Forward.end_inv {D' D₁ : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {q' : E.Q}
    {σ₁ : Cfg 𝔸 S W Fml Z} {x' : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q}
    (h : Forward R E d (D', σ', q') (D₁, σ₁, x')) (he : σ'.pool.dom = ∅) :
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

section Core

variable {E : Env 𝔸 W Fml Y} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {D : Finset 𝔸}
  {σ₁ σ₁' : Cfg 𝔸 S W Fml Z} {x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q}
  {u u₂ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}

omit [Nominal 𝔸 Z] in
/-- A run of the pool that goes on after `σ₁`, to a state of `E`, is one of the pool that goes on
after `σ₁'`. -/
private theorem open_reach (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hle : PoolLe M sem (E.resume M sem d fun _ => False) D σ₁ σ₁' x)
    (hR : Forward R E d u (D, σ₁, x)) (hB : BRel sem E d (D, σ₁', x) u₂)
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (hr : (sys M sem E).Reach u u') :
    ∃ u₂', (sys M sem E).Reach u₂ u₂' ∧ u₂'.2.2 = u'.2.2 := by
  obtain ⟨⟨D₁, σ₁₁, x'⟩, hr₁, hF'⟩ := (resumeChecked hW).reach hR hr
  have hc : Covers M sem (E.resume M sem d fun _ => False) D σ₁ x x' :=
    ⟨D₁, σ₁₁, reach_resume_iff.2 hr₁⟩
  obtain ⟨D₂, σ₁₂, hr₂⟩ := hle.covers x' hc
  obtain ⟨u₂', hr₃, hB₃⟩ := (resume_merge hW hM).reach hB (reach_resume_iff.1 hr₂)
  exact ⟨u₂', hr₃, hB₃.q_eq.trans hF'.q_eq⟩

omit [Nominal 𝔸 Z] in
/-- A run of the pool that goes on after `σ₁`, which ends with no thread, is one of the pool that
goes on after `σ₁'`. -/
private theorem open_ends (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hle : PoolLe M sem (E.resume M sem d fun _ => False) D σ₁ σ₁' x)
    (hR : Forward R E d u (D, σ₁, x)) (hB : BRel sem E d (D, σ₁', x) u₂)
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {q' : E.Q}
    (hr : (sys M sem E).Reach u (D', σ', q')) (he : σ'.pool.dom = ∅) :
    ∃ D'', (sys M sem E).Reach u₂ (D'', σ', q') := by
  obtain ⟨⟨D₁, σ₁₁, x'⟩, hr₁, hF'⟩ := (resumeChecked hW).reach hR hr
  obtain ⟨he₁, hinv⟩ := hF'.end_inv he
  have hends : Ends M sem (E.resume M sem d fun _ => False) D σ₁ x σ₁₁ x' :=
    ⟨he₁, D₁, reach_resume_iff.2 hr₁⟩
  obtain ⟨-, D₂, hr₂⟩ := hle.ends _ _ hends
  obtain ⟨⟨D₃, σ'', q''⟩, hr₃, hB₃⟩ := (resume_merge hW hM).reach hB (reach_resume_iff.1 hr₂)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hinv D₂ _ hB₃)
  exact ⟨D₃, hr₃⟩

omit [Nominal 𝔸 Z] in
/-- An infinite run of the pool that goes on after `σ₁` is one of the pool that goes on after
`σ₁'`. -/
private theorem open_infs (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hle : PoolLe M sem (E.resume M sem d fun _ => False) D σ₁ σ₁' x)
    (hR : Forward R E d u (D, σ₁, x)) (hB : BRel sem E d (D, σ₁', x) u₂)
    (hi : (sys M sem E).Inf u) : (sys M sem E).Inf u₂ := by
  have h₁ : (W3r M sem E d).joined.Inf (D, σ₁, x) := (resumeChecked hW).inf hR hi
  have h₂ : Infs M sem (E.resume M sem d fun _ => False) D σ₁ x :=
    inf_resume_iff.2 (Sys3.inf_apart_false_iff.2 h₁)
  have h₃ := inf_resume_iff.1 (hle.infs h₂)
  exact (resume_merge hW hM).inf hB (Sys3.inf_apart_false_iff.1 h₃)

omit [Nominal 𝔸 Z] in
/-- A divergence of the pool that goes on after `σ₁`, after a run to a state of `E` in `F`, is one of the
pool that goes on after `σ₁'`: when no move of `E` is marked, and `E` has no move from a state in `F`. -/
private theorem open_div (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (F : E.Q → Prop)
    (hle : PoolLe M sem (E.resume M sem d F) D σ₁ σ₁' x)
    (hR : Forward R E d u (D, σ₁, x)) (hB : BRel sem E d (D, σ₁', x) u₂)
    (hmk : ∀ q B N l q', ¬ E.move q B N l true q')
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (hr : (sys M sem E).Reach u u') (hFu : F u'.2.2)
    (hd : (sys M sem E).Div u') :
    ∃ u₂', (sys M sem E).Reach u₂ u₂' ∧ F u₂'.2.2 ∧ (sys M sem E).Div u₂' := by
  obtain ⟨v', hr₁, hF'⟩ := (resumeChecked hW).reach hR hr
  have hd₁ : (W3r M sem E d).joined.Div v' := (resumeChecked hW).div hF' hd
  have hFv' : F v'.2.2.2.2 := by
    rw [hF'.q_eq]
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

variable {D : Finset 𝔸} {t : 𝔸} {p : Part 𝔸 W Fml} {q : E.Q}
  {σ : Cfg 𝔸 S W Fml Y} {Sp : Stops 𝔸 W Fml} {c c' : Tr 𝔸 Fml S Z}
  [MulAction (FinPerm 𝔸) E.Q]

private theorem startExchange (L : Laws M sem)
    (h : ShowsLeS M sem Sp D c c' p) (hd : FunSupports (↑D : Set 𝔸) d)
    (ht : σ.pool.val t = some (Tree.bind c d, p))
    (hK : Known E D σ q) (hG : Checked R D σ (E.part q)) (hSp : StopOk sem Sp (σ.tok.val t))
    (F : E.Q → Prop) (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) → ∀ q, F q → F (π • q)) :
    ∃ (σ₁ σ₁' : Cfg 𝔸 S W Fml Z) (x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q),
      PoolLe M sem (E.resume M sem d F) D σ₁ σ₁' x ∧ Forward R E d (D, σ, q) (D, σ₁, x) ∧
      BRel sem E d (D, σ₁', x) (D, σ.setThr t (Tree.bind c' d) p, q) := by
  obtain ⟨g, hg, hf, hrest⟩ := replace_start ht hG.fits
  obtain ⟨hid, _, hp⟩ := Cfg.supports_thr hK.pool ht
  let side := ((σ.dropThr t).dropTok t).withTbl Tbl.nil
  have hs : Supports (↑D : Set 𝔸) side :=
    Cfg.supports_withTbl (Cfg.supports_dropTok
      (Cfg.supports_dropThr hK.pool (Finset.mem_coe.2 hid)) (Finset.mem_coe.2 hid)) Tbl.supports_nil
  have hz := Cfg.supports_prod hs (supports_iff_supp.2 (hK.env.supp_part subset_rfl hK.state)) hg
  let one := fun w : Tr 𝔸 Fml S Z => Cfg.one σ.toTbl t w p (σ.tok.val t)
  have hP (w : Tr 𝔸 Fml S Z) :
      PRel (Cont d) NoRes (one w) (Cfg.one σ.toTbl t (Tree.bind w d) p (σ.tok.val t)) :=
    ⟨rfl, rfl, MRel.single t ⟨rfl, rfl⟩, MRel.empty, rfl⟩
  have hi (w : Tr 𝔸 Fml S Z) : (one w).pool.dom ∪ (one w).out.dom ⊆ D := by
    simpa only [one, Cfg.one, FMap.dom_single, FMap.dom_empty, Finset.union_empty,
      Finset.singleton_subset_iff] using hid
  have hstart : Start (E.resume M sem d F) D σ.toTbl t p (σ.tok.val t) (side, g, q) :=
    ⟨hK.env.resume L.hW L.hM L.hE L.hI L.hsem hd subset_rfl hF, hid, Cfg.supports_tbl hK.pool, hp,
     fun _ h => (Cfg.supports_tok hK.pool h).2, supports_pair hs (supports_pair hz hK.state)⟩
  have hJ (w : Tr 𝔸 Fml S Z) : JRel sem E (D, σ.setThr t (Tree.bind w d) p, q)
      (D, Cfg.one σ.toTbl t (Tree.bind w d) p (σ.tok.val t), (side, g, q)) :=
    .mk (hrest _).1 hg (hrest _).2 subset_rfl (Cfg.ids_subset hs)
  have hj := hJ c
  rw [Cfg.setThr_self ht] at hj
  exact ⟨one c, one c', (side, g, q),
    showsLeS_iff.mp h _ D _ _ _ _ subset_rfl hstart hSp ((hP c).fits_iff.mp hf),
    ⟨_, hP c, hj, subset_rfl, fun _ _ => Finset.subset_union_left, hG, hi c⟩,
    one c', _, Unret.refl _, hP c', hJ c', hi c'⟩

theorem exchange (L : Laws M sem)
    (h : ShowsLeS M sem Sp D c c' p) (hd : FunSupports (↑D : Set 𝔸) d)
    (hs : Supports (↑D : Set 𝔸) (Tree.bind c' d))
    (ht : σ.pool.val t = some (Tree.bind c d, p))
    (hK : Known E D σ q) (hG : Checked R D σ (E.part q)) (hSp : StopOk sem Sp (σ.tok.val t)) :
    PoolLe M sem E D σ (σ.setThr t (Tree.bind c' d) p) q := by
  obtain ⟨_, _, _, hl, hR, hB⟩ := startExchange L h hd ht hK hG hSp (fun _ => False) fun _ _ _ h => h
  refine ⟨?_, ?_, ?_, open_infs L.hW L.hM hl hR hB⟩
  · rintro σ' q' ⟨he, D', hr⟩
    exact ⟨he, open_ends L.hW L.hM hl hR hB hr he⟩
  · rintro q' ⟨D', σ', hr⟩
    obtain ⟨⟨D'', τ, _⟩, hr', rfl⟩ := open_reach L.hW L.hM hl hR hB hr
    exact ⟨D'', τ, hr'⟩
  · rintro q' ⟨D', σ', hr, hd'⟩
    let H : E.Q → Prop := fun x => ∃ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) ∧ x = π • q'
    have hH : ∀ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) → ∀ x, H x → H (π • x) := by
      rintro π hπ _ ⟨ρ, hρ, rfl⟩
      exact ⟨π * ρ, fun a ha => by rw [FinPerm.mul_apply, hρ a ha, hπ a ha], (mul_smul π ρ q').symm⟩
    have hq : H q' := ⟨1, fun _ _ => rfl, (one_smul _ _).symm⟩
    obtain ⟨b, _, hr₀⟩ := halt_reach (H := H) hr hq
    have hk₀ : Known (E.halt H) D σ (q, b) :=
      ⟨hK.env.halt hH, hK.pool, fun π hp => Prod.ext (hK.state π hp) rfl⟩
    let F := fun x : (E.halt H).Q => x.2 = true ∧ H x.1
    obtain ⟨_, _, _, hl, hf, hb⟩ := startExchange L h hd ht hk₀ hG hSp F
      fun π hp x hx => ⟨hx.1, hH π hp _ hx.2⟩
    obtain ⟨⟨D'', τ, q'', b'⟩, hr', hF', hv⟩ := open_div L.hW L.hM F hl hf hb
      (fun _ _ _ _ _ hm => Bool.noConfusion hm.2.1)
      (fun _ hx _ _ _ _ _ hm => Bool.noConfusion (hx.1.symm.trans hm.1))
      hr₀ ⟨rfl, hq⟩ (halt_div true hd')
    obtain ⟨rfl, π, hp, rfl⟩ : b' = true ∧ H q'' := hF'
    obtain ⟨_, hr'', rfl⟩ := (halt_sim H).reach rfl hr'
    exact DivAt.rename L.hE L.hsem (hK.setThr ht hs) hp ⟨D'', τ, hr'', (halt_sim H).div rfl hv⟩

variable {B : Finset 𝔸} {w w' : Tr 𝔸 Fml S Y} {g : Part 𝔸 W Fml}

structure OpenLe (R : Discipline M sem Y) (Sp : Stops 𝔸 W Fml) (D : Finset 𝔸)
    (w w' : Tr 𝔸 Fml S Y) (p : Part 𝔸 W Fml) : Prop where
  safe : R.ok Sp D w p
  safe' : R.ok Sp D w' p
  shows : ShowsLeS M sem Sp D w w' p

theorem checked_one (h : R.ok Sp B w p) (hd : B ⊆ D) {T : Tbl 𝔸 W Fml} {o : Option Fml}
    (ho : StopOk sem Sp o) (hf : Fits sem (Cfg.one T t w p o) g) :
    Checked R D (Cfg.one T t w p o) g := by
  refine ⟨hf, fun s c r hs => ?_⟩
  obtain rfl : s = t := Finset.mem_singleton.1 (FMap.mem_dom_of_eq_some hs)
  rw [show (Cfg.one T s w p o).pool.val s = some (w, p) from FMap.val_single_self _ _] at hs
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
  exact R.relax h hd (fun _ _ _ => subset_rfl) fun i _ _ =>
    StopOk.stopPost (σ := Cfg.one T s w p o) (by change StopOk sem Sp ((tokOne s o).val s); rw [tokOne_val_self]; exact ho) i

theorem Checked.change (h : Checked R D σ g) (ht : σ.pool.val t = some (w, p))
    (hw : R.ok Sp B w' p) (hd : B ⊆ D) (ho : StopOk sem Sp (σ.tok.val t)) :
    Checked R D (σ.setThr t w' p) g := by
  obtain ⟨_, _, _, hr⟩ := replace_start ht h.fits
  exact h.of_setThr rfl subset_rfl subset_rfl (hr w').2 (fun _ _ h => h)
    (R.relax hw hd (fun _ _ _ => subset_rfl) fun i _ _ => ho.stopPost i)

theorem OpenLe.replace (h : OpenLe R Sp B w w' p) (L : Laws M sem) (hd : B ⊆ D)
    (ht : σ.pool.val t = some (w, p)) (hk : Known E D σ q) (hg : Checked R D σ (E.part q))
    (ho : StopOk sem Sp (σ.tok.val t)) : PoolLe M sem E D σ (σ.setThr t w' p) q := by
  have hm : ShowsLeS M sem Sp D w w' p := showsLeS_iff.mpr fun _ _ _ _ _ _ _ hD =>
    showsLeS_iff.mp h.shows _ _ _ _ _ _ (hd.trans hD)
  have hs := supports_mono hd (R.advance h.safe').sup
  rw [← Tree.bind_ret w'] at hs ⊢
  rw [← Tree.bind_ret w] at ht
  exact exchange L hm (fun π _ x => Tree.smul_ret π x) hs ht hk hg ho

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in

theorem stopHere (σ : Cfg 𝔸 S W Fml Y) (t : 𝔸) : StopOk sem (σ.stopPost sem t) (σ.tok.val t) := by
  cases he : σ.tok.val t with
  | none => exact fun _ => Set.subset_empty_iff.1 fun _ ⟨_, h, _⟩ => by rw [he] at h; cases h
  | some Q => exact fun _ _ ⟨_, h, hr⟩ => by obtain rfl := Option.some.inj (he.symm.trans h); exact hr

/-- Change the finitely many live threads successively. -/
theorem replaceMany (L : Laws M sem) {τ : Cfg 𝔸 S W Fml Y}
    (hk : Known E D σ q) (hg : Checked R D σ (E.part q))
    (htbl : τ.toTbl = σ.toTbl) (hrest : τ.rest = σ.rest) (htok : τ.tok = σ.tok)
    (hout : τ.out = σ.out) (U : Finset 𝔸)
    (hsame : ∀ t ∉ U, τ.pool.val t = σ.pool.val t)
    (hchange : ∀ t ∈ U, ∃ w w' p, σ.pool.val t = some (w, p) ∧ τ.pool.val t = some (w', p) ∧
      OpenLe R (σ.stopPost sem t) D w w' p) : PoolLe M sem E D σ τ q := by
  induction U using Finset.induction generalizing σ with
  | empty =>
    have e := FMap.ext_val (funext (fun t => hsame t (Finset.notMem_empty _)))
    have : τ = σ := by cases σ; cases τ; cases e; cases htbl; cases hrest; cases htok; cases hout; rfl
    subst τ
    exact ⟨fun _ _ h => h, fun _ h => h, fun _ h => h, id⟩
  | @insert t U hn ih =>
    obtain ⟨w, w', p, ht, ht', hl⟩ := hchange t (Finset.mem_insert_self _ _)
    have ho := stopHere (sem := sem) σ t
    refine (hl.replace L subset_rfl ht hk hg ho).trans (ih (hk.setThr ht (R.advance hl.safe').sup)
      (hg.change ht hl.safe' subset_rfl ho) htbl hrest htok hout ?_ ?_)
    · intro s hs
      by_cases h : s = t
      · subst s
        exact ht'.trans (FMap.val_insert_self _ _ _).symm
      · exact (hsame s (by simpa only [Finset.mem_insert, not_or] using And.intro h hs)).trans
          (FMap.val_insert_of_ne _ h _).symm
    · intro s hs
      obtain ⟨v, v', r, hv, hv', hp⟩ := hchange s (Finset.mem_insert_of_mem hs)
      have he : s ≠ t := fun e => hn (e ▸ hs)
      exact ⟨v, v', r, (FMap.val_insert_of_ne _ he _).trans hv, hv', hp⟩

end SSA.Pool.PoolTraces.Proofs
