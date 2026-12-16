module

public import Silmaril.SSA.ContextHoles.Defs

/-!
# Tree rules for context contracts

Adapts the congruence arguments of Neel Krishnaswami’s *ssa-v2*,
`Conc/EqSem.lean` and `Conc/EqCong.lean` to the inductive program judgment.
See `docs/ssa/guides/ssa-context-holes.md` for the source pin and scope.
-/

public section

namespace SSA.Ref.ContextHoles

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ₀ : Ctx S} {l₀ : S.LTy}

namespace Proofs

variable {Γ Δ : Ctx S} {l k m : S.LTy} {L₀ : LTyR T.parts Γ₀ l₀} {P₀ : CAssn T Γ₀}
  {L : LTyR T.parts Γ l}

/-- Local postcondition weakening. Only larger name sets occur after a return. -/
private theorem post {X : Type} [Nominal 𝔸 X] {c : Filling T Γ₀ l₀ → T.Tr X} {Q Q' D p}
    (hQ : Monotone Q) (h : Program L₀ P₀ c Q (fun _ => ∅) D p)
    (hk : ∀ D' x p', D ⊆ D' → (x, p') ∈ Q D' → (x, p') ∈ Q' D') :
    Program L₀ P₀ c Q' (fun _ => ∅) D p := by
  have h' := Program.bind (d := fun _ => Tree.ret) (Q' := Q') (Sp := fun _ => ∅)
    hQ monotone_const (Finset.empty_subset D) (fun _ π _ x => Tree.smul_ret π x) h
    fun D' x p' hD hx hm => Program.tree (Machine.safeD_ret hx (hk D' x p' hD hm))
  simpa only [Tree.bind_ret] using h'

theorem bindAt {M : LTyR T.parts Γ k} {γ : I.env Γ} {D : Finset 𝔸}
    {c : Filling T Γ₀ l₀ → T.Tr (I.lab k)} {d : Filling T Γ₀ l₀ → I.lab k → T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} (hd : ∀ r, FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (d r))
    (hD : supp γ ⊆ D) (hc : At L₀ P₀ M γ D c q)
    (hk : ∀ (x : I.lab k), ∀ q' ∈ M.at γ x, ∀ D' : Finset 𝔸, supp γ ∪ supp x ⊆ D' →
      supp q'.1 ⊆ D' → At L₀ P₀ L γ D' (fun r => d r x) q') :
    At L₀ P₀ L γ D (fun r => Tree.bind (c r) (d r)) q := by
  refine Program.bind (monotone_namesPost _) monotone_const hD hd hc
    fun D' x p' hDD hx hm => ?_
  obtain ⟨⟨O, hO⟩, hp'⟩ := hm
  have := hk x (p', q.2.set O) hO D'
    (Finset.union_subset (hD.trans hDD) (supp_of_supports_ret hx)) hp'
  unfold At at this
  rwa [postD_set] at this

theorem narrow {L' : LTyR T.parts Γ l} {γ : I.env Γ} {D : Finset 𝔸}
    {c : Filling T Γ₀ l₀ → T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml}
    (h : At L₀ P₀ L γ D c q) (hL : ∀ e, L.at γ e ⊆ L'.at γ e) :
    At L₀ P₀ L' γ D c q :=
  Program.conseq h (fun _ _ ⟨⟨O, hO⟩, hp⟩ => ⟨⟨O, hL _ hO⟩, hp⟩) fun _ => subset_rfl

theorem frameAt (hW1 : NomSepAlg.W1 𝔸 W) {γ : I.env Γ} {D : Finset 𝔸}
    {c : Filling T Γ₀ l₀ → T.Tr (I.lab l)} {q f qf : LPart 𝔸 W T.Fml}
    (hqf : supp qf.1 ⊆ D) (h : At L₀ P₀ L γ D c q)
    {F : CAssn T Γ} (hf : f ∈ F.sat γ) (hj : Join q f qf) :
    At L₀ P₀ (L.star F) γ D c qf := by
  have hsup : supp (𝔸 := 𝔸) qf.1 = supp q.1 ∪ supp f.1 := part_W1 hW1 _ _ _ hj.1
  refine post (monotone_framePostD (monotone_namesPost _) f.1) (Program.frame h hj.1)
    fun D' x p' hDD hy => ?_
  obtain ⟨p, hp, ⟨O, hO⟩, hpD⟩ := hy
  have hp' : supp (𝔸 := 𝔸) p' ⊆ D' := by
    rw [part_W1 hW1 _ _ _ hp]
    exact Finset.union_subset hpD
      ((Finset.subset_union_right.trans (Finset.subset_of_eq hsup.symm)).trans (hqf.trans hDD))
  refine ⟨?_, hp'⟩
  show ∃ O', _ ∈ (L.star F).at γ x
  simp only [LTyR.at_star]
  rcases Obs.join_iff.1 hj.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨O', hO'⟩ := f.2.exists_set
    refine ⟨O', (p, q.2.set O), f, hO, hf, hp, ?_⟩
    show Join (q.2.set O) f.2 (qf.2.set O')
    rw [h1, h2, hO']
    exact Obs.join_none_left _
  · refine ⟨O, (p, q.2.set O), f, hO, hf, hp, ?_⟩
    show Join (q.2.set O) f.2 (qf.2.set O)
    rw [h1, h2]
    exact Obs.join_none_right _

theorem fixLabels {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ m}
    {s : Filling T Γ₀ l₀ → I.env Γ → I.lab k → T.Tr (I.lab l)}
    {t : Filling T Γ₀ l₀ → I.env Γ → I.lab m → T.Tr (I.lab (.prod k m))}
    (ss : ∀ r γ, FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (s r γ))
    (st : ∀ r γ, FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (t r γ))
    (hs : Labels L₀ P₀ L s K) (ht : Labels L₀ P₀ (.prod K M) t M) :
    Labels L₀ P₀ L (fun r γ e => Tree.bind (Tree.dagger (t r γ) e) (s r γ)) M := by
  intro γ e q hq D hD hqD
  have hsub : supp γ ⊆ D := Finset.subset_union_left.trans hD
  obtain ⟨O₀, hO₀⟩ := q.2.exists_set
  have hloop : At L₀ P₀ K γ D (fun r => Tree.dagger (t r γ) e) q := by
    refine Program.loop (J := Machine.namesPost (postD M γ q.2))
      (monotone_namesPost _) hsub (fun r => st r γ) (fun D' x p hsc hx hm => ?_)
      (supports_ret_of (Finset.subset_union_right.trans hD))
      ⟨⟨O₀, by rw [hO₀]; exact hq⟩, hqD⟩
    obtain ⟨⟨O, hO⟩, hp⟩ := hm
    have h1 := ht γ x (p, q.2.set O) hO D' (Finset.union_subset hsc (supp_of_supports_ret hx)) hp
    refine Program.conseq h1 (fun _ ⟨y, p'⟩ hy => ?_) (fun _ => subset_rfl)
    obtain ⟨⟨O', hO'⟩, hy2⟩ := hy
    rw [Obs.set_set] at hO'
    cases y with
    | inl a => exact ⟨⟨O', hO'⟩, hy2⟩
    | inr b => exact ⟨⟨O', hO'⟩, hy2⟩
  exact bindAt (fun r => ss r γ) hsub hloop (hs γ)

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
include hE hW1

theorem constantReg {r : CTm T Γ l .reg} {P : CAssn T Γ} (h : CValidReg L r P) :
    Regions L₀ P₀ L (fun _ => r.den) P := fun γ q hm D hD hp =>
  Program.tree ((h γ q hm D hD hp).names hE hW1 hD hp)

theorem constantLab {t : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k} (h : CValidLab L t M) :
    Labels L₀ P₀ L (fun _ => t.den) M := fun γ e q hm D hD hp =>
  Program.tree ((h γ e q hm D hD hp).names hE hW1 (Finset.subset_union_left.trans hD) hp)

theorem seq {A : S.Ty} {P' : CAssn T (A :: Γ)} {P : CAssn T Γ} {φ : Fx}
    {s : Filling T Γ₀ l₀ → I.env Γ → T.Tr (I.lab l)} {s₀ : CTm T Γ (.arr A) .reg}
    {t : Filling T Γ₀ l₀ → I.env (A :: Γ) → T.Tr (I.lab l)}
    (h₀ : CValidReg (.arr A P' φ) s₀ P)
    (ht : Regions L₀ P₀ L.wk t P')
    (hs : ∀ r γ, s r γ = Tree.bind (s₀.den γ) fun a => t r (γ, a))
    (hd : ∀ r γ, FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) fun a => t r (γ, a)) :
    Regions L₀ P₀ L s P := by
  intro γ q hq D hD hqD
  simp only [hs]
  refine bindAt (M := .arr A P' φ) (fun r => hd r γ) hD
    (constantReg hE hW1 h₀ γ q hq D hD hqD) fun x q' hq' D' hD' hqD' => ?_
  have := ht (γ, x) q' hq' D' (by rw [supp_cons]; exact hD') hqD'
  unfold At at this ⊢
  rwa [postD_wk] at this

theorem seqU {P' P : CAssn T Γ} {φ : Fx}
    {s t : Filling T Γ₀ l₀ → I.env Γ → T.Tr (I.lab l)} {s₀ : CTm T Γ (.arr .unit) .reg}
    (h₀ : CValidReg (.arr .unit (P'.wk (A := .unit)) φ) s₀ P)
    (ht : Regions L₀ P₀ L t P')
    (hs : ∀ r γ, s r γ = Tree.bind (s₀.den γ) fun _ => t r γ)
    (hd : ∀ r γ, Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (t r γ)) :
    Regions L₀ P₀ L s P := by
  intro γ q hq D hD hqD
  simp only [hs]
  exact bindAt (M := .arr .unit P'.wk φ) (fun r π hπ _ => hd r γ π hπ) hD
    (constantReg hE hW1 h₀ γ q hq D hD hqD)
    fun _ q' hq' D' hD' hqD' => ht γ q' hq' D' (Finset.subset_union_left.trans hD') hqD'

omit hE in
theorem forkRegions {P Q : FmlIn T Γ} {F : CAssn T Γ} {φ : Fx}
    {c : Filling T Γ₀ l₀ → I.env Γ → T.Tr (I.lab (.arr .unit))}
    {r : Filling T Γ₀ l₀ → I.env (.base T.tid :: Γ) → T.Tr (I.lab l)}
    {s : Filling T Γ₀ l₀ → I.env Γ → T.Tr (I.lab l)}
    (hP : ∀ γ, Precise T.sem (P.at γ))
    (hc : Regions L₀ P₀ (.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ) c
      ((obsA T Γ Q.lv ∅).star P.assn))
    (hr : Regions L₀ P₀ L.wk r ((handle (.var .z) Q.wk).star F.wk))
    (hs : ∀ w γ, s w γ = Tree.node (⟨.inr .fork, (P.at γ, Q.at γ)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)
      (Sum.elim (fun a => r w (γ, T.tidN.of a)) fun _ => Tree.bind (c w γ) fun _ => Tree.stopT))
    (hsup : ∀ w γ, Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (s w γ)) :
    Regions L₀ P₀ L s (P.assn.star F) := by
  intro γ q hq D hD hqD
  obtain ⟨q₁, f, ⟨hq₁, hn₁⟩, hf, hj⟩ := hq
  have hqD' := hqD
  rw [psupp hW1 hj.1] at hqD'
  have hq₁D : supp (𝔸 := 𝔸) q₁.1 ⊆ D := Finset.union_subset_left hqD'
  have hfD : supp (𝔸 := 𝔸) f.1 ⊆ D := Finset.union_subset_right hqD'
  have hq2 : q.2 = f.2 := by
    have := hj.2
    rw [hn₁] at this
    exact join_func this (Obs.join_none_left f.2)
  -- the split of the part is the one of the typing
  have hsplit : ∀ pc pp : Part 𝔸 W T.Fml, pc ∈ T.sem (P.at γ) → Join pc pp q.1 →
      pc = q₁.1 ∧ pp = f.1 := fun pc pp hpc hjp => by
    have e1 : pc = q₁.1 := hP γ q.1 pc q₁.1 hpc hq₁ ⟨pp, join_comm hjp⟩ ⟨f.1, join_comm hj.1⟩
    subst e1
    exact ⟨rfl, join_cancel (join_comm hjp) (join_comm hj.1)⟩
  unfold At
  simp only [hs]
  refine Program.fork (hP γ) hq₁ hj.1 (fun w => ?_)
    (fun a _ pc pp hpc hjp => ?_) (fun a _ pc pp pp' hpc hjp hpp => ?_)
  · rw [← hs]
    exact supports_mono hD (hsup w γ)
  · -- the children
    obtain ⟨rfl, -⟩ := hsplit pc pp hpc hjp
    have h0 := hc γ (q₁.1, Obs.obs Q.lv ∅) ⟨(emp, Obs.obs Q.lv ∅), (q₁.1, Obs.none),
      ⟨rfl, rfl⟩, ⟨hq₁, rfl⟩, join_obs q₁.1 _⟩ (insert a D) (hD.trans (Finset.subset_insert a D))
      (hq₁D.trans (Finset.subset_insert a D))
    refine Program.bind (s := ∅) (monotone_namesPost _) monotone_const (Finset.empty_subset _)
      (fun _ π _ _ => Tree.smul_stopT π) h0 fun D' x p' _ _ hm => ?_
    obtain ⟨O', e, pq, ⟨he, -⟩, ⟨hpq, -⟩, hj'⟩ := hm.1
    have hp' : p' = pq.1 := by
      have h2 : Join e.1 pq.1 p' := hj'.1
      rw [he] at h2
      exact join_func h2 (join_comm (join_emp pq.1))
    refine Program.tree ?_
    rw [Tree.stopT_eq]
    refine Machine.safeD_stop ?_ ?_
    · rw [← Tree.stopT_eq]
      exact Tree.supports_stopT _
    · rw [hp']
      exact hpq
  · -- the parents
    obtain ⟨rfl, rfl⟩ := hsplit pc pp hpc hjp
    have hsub : supp (𝔸 := 𝔸) ((γ, T.tidN.of a) : I.env (.base T.tid :: Γ)) ⊆ insert a D := by
      refine (Finset.subset_of_eq (supp_cons (A := .base T.tid) γ (T.tidN.of a))).trans ?_
      refine Finset.union_subset (hD.trans (Finset.subset_insert a D)) ((T.tidN.supp_of a).trans ?_)
      exact Finset.singleton_subset_iff.2 (Finset.mem_insert_self a D)
    have hppD : supp (𝔸 := 𝔸) pp' ⊆ insert a D := by
      rw [psupp hW1 hpp, supp_hdl]
      exact Finset.union_subset (hfD.trans (Finset.subset_insert a D))
        (Finset.insert_subset_insert a ((Q.supp_at γ).trans hD))
    have hh : ((hdl W a (Q.at γ), Obs.none) : LPart 𝔸 W T.Fml) ∈
        (handle (.var .z) Q.wk).sat ((γ, T.tidN.of a) : I.env (.base T.tid :: Γ)) := by
      refine ⟨?_, rfl⟩
      show hdl W a (Q.at γ) = hdl W (T.tidN.nm (I.val (.var .z)
        ((γ, T.tidN.of a) : I.env (.base T.tid :: Γ)))) (Q.at γ)
      rw [val_var_z, T.tidN.nm_of]
    have := hr (γ, T.tidN.of a) (pp', f.2)
      ⟨(hdl W a (Q.at γ), Obs.none), f, hh, hf, join_none (join_comm hpp) f.2⟩ (insert a D) hsub
      hppD
    unfold At at this
    rw [postD_wk] at this
    rw [hq2]
    exact this

end Proofs
end SSA.Ref.ContextHoles
