module

public import Silmaril.SSA.Krishnaswami9BA.RA.Atomic.Safe.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Safe.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

private theorem join_xchg' {L : Type} [SepAlg L] {a f af b w : L} (h1 : Join a f af)
    (h2 : Join af b w) : ∃ ab, Join a b ab ∧ Join ab f w := by
  obtain ⟨fb, h3, h4⟩ := join_assoc h1 h2
  exact join_assoc' h4 (join_comm h3)

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type}
  [NomSepAlg 𝔸 Mem] {MR : Machine 𝔸 (S.withView 𝔸) Mem} {Fml : Type} [Nominal 𝔸 Fml]
  {semR : RSem 𝔸 Mem Fml} {X : Type} [Nominal 𝔸 X]

section Maps

variable {R R' : RSafeRel 𝔸 S Mem Fml X} {Q Q' : RPostQ 𝔸 Mem Fml X} {Sp Sp' : RPostS 𝔸 Mem Fml}
  {D D' : Finset 𝔸} {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml}

theorem RSafeDF.proof_rel_map (r : Finset 𝔸 → Finset 𝔸 → Prop) (hsub : ∀ D₁ D₂, r D₁ D₂ → D₁ ⊆ D₂)
    (hun : ∀ D₁ D₂ s, r D₁ D₂ → r (D₁ ∪ s) (D₂ ∪ s))
    (hins : ∀ D₁ D₂ a, r D₁ D₂ → r (insert a D₁) (insert a D₂))
    (hF : RSafeDF MR semR R Q Sp D V c p) (hD : r D D') (hQ : Q D ⊆ Q' D')
    (hSp : Sp D ⊆ Sp' D')
    (hmain : ∀ D₁ D₂ V' c' p', r D₁ D₂ → R Q Sp D₁ V' c' p' → R' Q' Sp' D₂ V' c' p')
    (hchild : ∀ (Qf : Fml) D₁ D₂ V' c' p', r D₁ D₂ →
      R (fun _ => ∅) (stopPost semR Qf) D₁ V' c' p' →
      R' (fun _ => ∅) (stopPost semR Qf) D₂ V' c' p') :
    RSafeDF MR semR R' Q' Sp' D' V c p :=
  have hDD := hsub D D' hD
  { sup := supports_mono hDD hF.sup
    view := hF.view.trans hDD
    ret := fun x e => hQ (hF.ret x e)
    stop := fun κ e => hSp (hF.stop κ e)
    base := fun k v κ e g m hj => by
      obtain ⟨hnf, hst⟩ := hF.base k v κ e g m hj
      refine ⟨hnf, fun B b V' m' hstep hd => ?_⟩
      obtain ⟨p', hj', hr⟩ := hst B b V' m' hstep (hd.mono_right hDD)
      exact ⟨p', hj', hmain _ _ _ _ _ (hun _ _ _ (hun _ _ _ hD)) hr⟩
    fork := fun P Qf κ e => by
      obtain ⟨hP, pc, pp, hpc, hj, h⟩ := hF.fork P Qf κ e
      refine ⟨hP, pc, pp, hpc, hj, fun a ha => ?_⟩
      have ha' : a ∉ D := fun h' => ha (hDD h')
      exact ⟨hchild Qf _ _ _ _ _ (hins _ _ a hD) (h a ha').1,
        fun pp' hpp => hmain _ _ _ _ _ (hins _ _ a hD) ((h a ha').2 pp' hpp)⟩
    join := fun a κ e => by
      obtain ⟨Qf, p₀, hj, h⟩ := hF.join a κ e
      exact ⟨Qf, p₀, hj, fun Va pq hpq p' hp' =>
        hmain _ _ _ _ _ (hun _ _ _ (hun _ _ _ hD)) (h Va pq hpq p' hp')⟩
    detach := fun a κ e => by
      obtain ⟨Qf, p₀, hj, he, h⟩ := hF.detach a κ e
      exact ⟨Qf, p₀, hj, he, hmain _ _ _ _ _ hD h⟩
    newlock := fun Rf κ e => by
      obtain ⟨hP, pR, p₀, hm, hj, h⟩ := hF.newlock Rf κ e
      exact ⟨hP, pR, p₀, hm, hj, fun ℓ hl p' hp' =>
        hmain _ _ _ _ _ (hins _ _ ℓ hD) (h ℓ (fun h' => hl (hDD h')) p' hp')⟩
    acquire := fun ℓ κ e => by
      obtain ⟨cl, p₀, hh, hj, h⟩ := hF.acquire ℓ κ e
      exact ⟨cl, p₀, hh, hj, fun Vl pR hpR p₁ p' h1 h2 =>
        hmain _ _ _ _ _ (hun _ _ _ (hun _ _ _ hD)) (h Vl pR hpR p₁ p' h1 h2)⟩
    release := fun ℓ κ e => by
      obtain ⟨cl, p₀, pR, p₁, hh, hpr, hj, hm, hj', h⟩ := hF.release ℓ κ e
      exact ⟨cl, p₀, pR, p₁, hh, hpr, hj, hm, hj', fun p' hp' =>
        hmain _ _ _ _ _ hD (h p' hp')⟩
    destroy := fun ℓ κ e => by
      obtain ⟨Rf, p₀, hj, h⟩ := hF.destroy ℓ κ e
      exact ⟨Rf, p₀, hj, fun Vl pR hpR p' hp' =>
        hmain _ _ _ _ _ (hun _ _ _ (hun _ _ _ hD)) (h Vl pR hpR p' hp')⟩ }

theorem RSafeDF.proof_frame_map {f pf : Part 𝔸 Mem Fml} (hF : RSafeDF MR semR R Q Sp D V c p)
    (hj : Join p f pf)
    (hmain : ∀ D' V' c' p' pf', Join p' f pf' → R Q Sp D' V' c' p' →
      R' (framePostR Q f) (frameStopR Sp f) D' V' c' pf')
    (hchild : ∀ (Qf : Fml) D' V' c' p', R (fun _ => ∅) (stopPost semR Qf) D' V' c' p' →
      R' (fun _ => ∅) (stopPost semR Qf) D' V' c' p') :
    RSafeDF MR semR R' (framePostR Q f) (frameStopR Sp f) D V c pf :=
  { sup := hF.sup
    view := hF.view
    ret := fun x e => ⟨p, hj, hF.ret x e⟩
    stop := fun κ e => ⟨p, hj, hF.stop κ e⟩
    base := fun k v κ e g m hm => by
      obtain ⟨g₁, hg₁, hm₁⟩ := join_assoc hj.1 hm
      obtain ⟨hnf, hst⟩ := hF.base k v κ e g₁ m hm₁
      refine ⟨hnf, fun B b V' m' hstep hd => ?_⟩
      obtain ⟨p', hj', hr⟩ := hst B b V' m' hstep hd
      obtain ⟨p'', h1, h2⟩ := join_assoc' hj' hg₁
      exact ⟨p'', h2, hmain _ _ _ (p', p.2) _ ⟨h1, hj.2⟩ hr⟩
    fork := fun P Qf κ e => by
      obtain ⟨hP, pc, pp, hpc, hj₀, hh⟩ := hF.fork P Qf κ e
      obtain ⟨ppf, h1, h2⟩ := join_assoc hj₀ hj
      refine ⟨hP, pc, ppf, hpc, h2, fun a ha =>
        ⟨hchild Qf _ _ _ _ (hh a ha).1, fun pp' hpp => ?_⟩⟩
      obtain ⟨pp'', h3, h4⟩ := join_xchg' h1 hpp
      exact hmain _ _ _ _ _ h4 ((hh a ha).2 pp'' h3)
    join := fun a κ e => by
      obtain ⟨Qf, p₀, hj₀, hh⟩ := hF.join a κ e
      obtain ⟨p₀f, h1, h2⟩ := join_xchg' hj₀ hj
      refine ⟨Qf, p₀f, h2, fun Va pq hpq p' hp' => ?_⟩
      obtain ⟨p'', h3, h4⟩ := join_xchg' h1 hp'
      exact hmain _ _ _ _ _ h4 (hh Va pq hpq p'' h3)
    detach := fun a κ e => by
      obtain ⟨Qf, p₀, hj₀, he, hh⟩ := hF.detach a κ e
      obtain ⟨p₀f, h1, h2⟩ := join_xchg' hj₀ hj
      exact ⟨Qf, p₀f, h2, he, hmain _ _ _ _ _ h1 hh⟩
    newlock := fun Rf κ e => by
      obtain ⟨hP, pR, p₀, hm, hj₀, hh⟩ := hF.newlock Rf κ e
      obtain ⟨p₀f, h1, h2⟩ := join_assoc hj₀ hj
      refine ⟨hP, pR, p₀f, hm, h2, fun ℓ hl p' hp' => ?_⟩
      obtain ⟨p'', h3, h4⟩ := join_xchg' h1 hp'
      exact hmain _ _ _ _ _ h4 (hh ℓ hl p'' h3)
    acquire := fun ℓ κ e => by
      obtain ⟨cl, p₀, hh, hj₀, hc⟩ := hF.acquire ℓ κ e
      obtain ⟨p₀f, h1, h2⟩ := join_xchg' hj₀ hj
      refine ⟨cl, p₀f, hh, h2, fun Vl pR hpR p₁' p' hp₁ hp' => ?_⟩
      obtain ⟨p₁, h3, h4⟩ := join_xchg' h1 hp₁
      obtain ⟨p'', h5, h6⟩ := join_xchg' h4 hp'
      exact hmain _ _ _ _ _ h6 (hc Vl pR hpR p₁ p'' h3 h5)
    release := fun ℓ κ e => by
      obtain ⟨cl, p₀, pR, p₁, hh, hpr, hj₀, hm, hj₁, hc⟩ := hF.release ℓ κ e
      obtain ⟨p₀f, h1, h2⟩ := join_xchg' hj₀ hj
      obtain ⟨p₁f, h3, h4⟩ := join_assoc hj₁ h1
      refine ⟨cl, p₀f, pR, p₁f, hh, hpr, h2, hm, h4, fun p' hp' => ?_⟩
      obtain ⟨p'', h5, h6⟩ := join_xchg' h3 hp'
      exact hmain _ _ _ _ _ h6 (hc p'' h5)
    destroy := fun ℓ κ e => by
      obtain ⟨Rf, p₀, hj₀, hh⟩ := hF.destroy ℓ κ e
      obtain ⟨p₀f, h1, h2⟩ := join_xchg' hj₀ hj
      refine ⟨Rf, p₀f, h2, fun Vl pR hpR p' hp' => ?_⟩
      obtain ⟨p'', h3, h4⟩ := join_xchg' h1 hp'
      exact hmain _ _ _ _ _ h4 (hh Vl pR hpR p'' h3) }

theorem RSafeDF.proof_above_map (hmono : ViewGrows MR) {V₀ : RA.View 𝔸}
    (hF : RSafeDF MR semR R Q Sp D V c p) (hV : V₀ ≤ V)
    (hmain : ∀ D' V' c' p', V₀ ≤ V' → R Q Sp D' V' c' p' →
      R' (abovePostR Q V₀) (aboveStopR Sp V₀) D' V' c' p')
    (hchild : ∀ (Qf : Fml) D' V' c' p', R (fun _ => ∅) (stopPost semR Qf) D' V' c' p' →
      R' (fun _ => ∅) (stopPost semR Qf) D' V' c' p') :
    RSafeDF MR semR R' (abovePostR Q V₀) (aboveStopR Sp V₀) D V c p :=
  { sup := hF.sup
    view := hF.view
    ret := fun x e => ⟨hF.ret x e, hV⟩
    stop := fun κ e => ⟨hF.stop κ e, hV⟩
    base := fun k v κ e g m hj => by
      obtain ⟨hnf, hst⟩ := hF.base k v κ e g m hj
      refine ⟨hnf, fun B b V' m' hstep hd => ?_⟩
      obtain ⟨p', hj', hr⟩ := hst B b V' m' hstep hd
      exact ⟨p', hj', hmain _ _ _ _ (hV.trans (hmono k v V m B b V' m' hstep)) hr⟩
    fork := fun P Qf κ e => by
      obtain ⟨hP, pc, pp, hpc, hj, h⟩ := hF.fork P Qf κ e
      exact ⟨hP, pc, pp, hpc, hj, fun a ha =>
        ⟨hchild Qf _ _ _ _ (h a ha).1, fun pp' hpp => hmain _ _ _ _ hV ((h a ha).2 pp' hpp)⟩⟩
    join := fun a κ e => by
      obtain ⟨Qf, p₀, hj, h⟩ := hF.join a κ e
      exact ⟨Qf, p₀, hj, fun Va pq hpq p' hp' =>
        hmain _ _ _ _ (hV.trans (RA.View.le_sup_left V Va)) (h Va pq hpq p' hp')⟩
    detach := fun a κ e => by
      obtain ⟨Qf, p₀, hj, he, h⟩ := hF.detach a κ e
      exact ⟨Qf, p₀, hj, he, hmain _ _ _ _ hV h⟩
    newlock := fun Rf κ e => by
      obtain ⟨hP, pR, p₀, hm, hj, h⟩ := hF.newlock Rf κ e
      exact ⟨hP, pR, p₀, hm, hj, fun ℓ hl p' hp' => hmain _ _ _ _ hV (h ℓ hl p' hp')⟩
    acquire := fun ℓ κ e => by
      obtain ⟨cl, p₀, hh, hj, h⟩ := hF.acquire ℓ κ e
      exact ⟨cl, p₀, hh, hj, fun Vl pR hpR p₁ p' h1 h2 =>
        hmain _ _ _ _ (hV.trans (RA.View.le_sup_left V Vl)) (h Vl pR hpR p₁ p' h1 h2)⟩
    release := fun ℓ κ e => by
      obtain ⟨cl, p₀, pR, p₁, hh, hpr, hj, hm, hj', h⟩ := hF.release ℓ κ e
      exact ⟨cl, p₀, pR, p₁, hh, hpr, hj, hm, hj', fun p' hp' => hmain _ _ _ _ hV (h p' hp')⟩
    destroy := fun ℓ κ e => by
      obtain ⟨Rf, p₀, hj, h⟩ := hF.destroy ℓ κ e
      exact ⟨Rf, p₀, hj, fun Vl pR hpR p' hp' =>
        hmain _ _ _ _ (hV.trans (RA.View.le_sup_left V Vl)) (h Vl pR hpR p' hp')⟩ }

end Maps

variable (MR semR) (E : XFam 𝔸 S Mem Fml)

variable {MR semR E}

section Basic

variable {Q Q' : RPostQ 𝔸 Mem Fml X} {Sp Sp' : RPostS 𝔸 Mem Fml} {D D' : Finset 𝔸}
  {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml}

theorem RSafeXF.proof_mono {R R' : RSafeRel 𝔸 S Mem Fml X}
    (hR : ∀ Q Sp D V c p, R Q Sp D V c p → R' Q Sp D V c p)
    (hF : RSafeXF MR semR E R Q Sp D V c p) : RSafeXF MR semR E R' Q Sp D V c p where
  sup := hF.sup
  view := hF.view
  old h := (hF.old h).mono hR
  extra k v κ C e hC := C.mono (fun _ _ _ _ h => hR _ _ _ _ _ _ h) (hF.extra k v κ C e hC)

theorem RSafeX.proof_unfold (hs : RSafeX MR semR E Q Sp D V c p) :
    RSafeXF MR semR E (RSafeX MR semR E) Q Sp D V c p := by
  obtain ⟨R, hR, hstep⟩ := hs
  exact (hstep Q Sp D V c p hR).proof_mono fun Q Sp D V c p hr => ⟨R, hr, hstep⟩

theorem RSafeX.proof_fold (h : RSafeXF MR semR E (RSafeX MR semR E) Q Sp D V c p) :
    RSafeX MR semR E Q Sp D V c p :=
  ⟨fun Q Sp D V c p => RSafeXF MR semR E (RSafeX MR semR E) Q Sp D V c p, h,
    fun _ _ _ _ _ _ h => h.proof_mono fun _ _ _ _ _ _ hs => hs.proof_unfold⟩

theorem RSafeX.proof_coind {R : RSafeRel 𝔸 S Mem Fml X}
    (hstep : ∀ Q Sp D V c p, R Q Sp D V c p → RSafeXF MR semR E R Q Sp D V c p)
    (h : R Q Sp D V c p) : RSafeX MR semR E Q Sp D V c p :=
  ⟨R, h, hstep⟩

theorem RSafeX.proof_supports (hs : RSafeX MR semR E Q Sp D V c p) : Supports (↑D : Set 𝔸) c :=
  hs.proof_unfold.sup

theorem RSafeX.proof_supp_view (hs : RSafeX MR semR E Q Sp D V c p) : supp (𝔸 := 𝔸) V ⊆ D :=
  hs.proof_unfold.view

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem XOld.proof_not_extra {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X} {C : XCl 𝔸 S Mem Fml k}
    (hC : E k = some C) (h : XOld E (Tree.node ⟨.inl k, v⟩ κ)) : False := by
  have := h k v κ rfl
  rw [hC] at this
  cases this

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem proof_xOld_of_not_base {c : Tree (thrSigF 𝔸 Fml S).R X}
    (h : ∀ (k : S.Kind) (v : S.Arg k) κ, c ≠ Tree.node ⟨.inl k, v⟩ κ) : XOld E c :=
  fun k v κ e => (h k v κ e).elim

theorem RSafeXF.proof_of_old {R : RSafeRel 𝔸 S Mem Fml X} (hF : RSafeDF MR semR R Q Sp D V c p)
    (ho : XOld E c) : RSafeXF MR semR E R Q Sp D V c p where
  sup := hF.sup
  view := hF.view
  old _ := hF
  extra k v κ C e hC := by
    have := ho k v κ e
    rw [hC] at this
    cases this

theorem RSafeXF.proof_of_extra {R : RSafeRel 𝔸 S Mem Fml X} {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X} {C : XCl 𝔸 S Mem Fml k}
    (hC : E k = some C) (hsup : Supports (↑D : Set 𝔸) (Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hV : supp (𝔸 := 𝔸) V ⊆ D)
    (h : C.holds v D V p fun D' V' b p' => R Q Sp D' V' (κ b) p') :
    RSafeXF MR semR E R Q Sp D V (Tree.node ⟨.inl k, v⟩ κ) p where
  sup := hsup
  view := hV
  old ho := (ho.proof_not_extra hC).elim
  extra k₁ v₁ κ₁ C₁ e hC₁ := by
    have ha := Tree.node_act_inj e
    cases ha
    obtain rfl := Tree.node_inj e
    rw [hC] at hC₁
    obtain rfl := Option.some.inj hC₁
    exact h

end Basic

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem proof_xOld_none (c : Tree (thrSigF 𝔸 Fml S).R X) : XOld (fun _ => none : XFam 𝔸 S Mem Fml) c :=
  fun _ _ _ _ => rfl

theorem proof_rSafeX_none_iff {Q : RPostQ 𝔸 Mem Fml X} {Sp : RPostS 𝔸 Mem Fml} {D : Finset 𝔸}
    {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml} :
    RSafeX MR semR (fun _ => none) Q Sp D V c p ↔ RSafeD MR semR Q Sp D V c p := by
  constructor
  · intro hs
    exact RSafeD.coind (R := RSafeX MR semR (fun _ => none))
      (fun Q Sp D V c p h => h.proof_unfold.old (proof_xOld_none c)) hs
  · intro hs
    exact RSafeX.proof_coind (R := RSafeD MR semR)
      (fun Q Sp D V c p h => RSafeXF.proof_of_old h.unfold (proof_xOld_none c)) hs

section Leaves

variable {Q : RPostQ 𝔸 Mem Fml X} {Sp : RPostS 𝔸 Mem Fml} {D : Finset 𝔸} {V : RA.View 𝔸}
  {p : Part 𝔸 Mem Fml}

theorem proof_rSafeX_ret_iff {x : X} :
    RSafeX MR semR E Q Sp D V (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) p ↔
      Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) ∧
        supp (𝔸 := 𝔸) V ⊆ D ∧ (x, V, p) ∈ Q D := by
  have ho : XOld E (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) :=
    proof_xOld_of_not_base fun _ _ κ e => Tree.ret_ne_node _ _ κ e
  exact ⟨fun hs => ⟨hs.proof_supports, hs.proof_supp_view, (hs.proof_unfold.old ho).ret x rfl⟩,
    fun h => RSafeX.proof_fold (RSafeXF.proof_of_old (rSafeDF_ret h.1 h.2.1 h.2.2) ho)⟩

end Leaves

section Laws

variable {Q Q' : RPostQ 𝔸 Mem Fml X} {Sp Sp' : RPostS 𝔸 Mem Fml} {D D' : Finset 𝔸}
  {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml}

theorem RSafeX.proof_conseq (hs : RSafeX MR semR E Q Sp D V c p) (hQ : ∀ D, Q D ⊆ Q' D)
    (hSp : ∀ D, Sp D ⊆ Sp' D) : RSafeX MR semR E Q' Sp' D V c p := by
  refine RSafeX.proof_coind (R := fun Q' Sp' D V c p => ∃ (Q : RPostQ 𝔸 Mem Fml X)
      (Sp : RPostS 𝔸 Mem Fml), (∀ D, Q D ⊆ Q' D) ∧ (∀ D, Sp D ⊆ Sp' D) ∧
      RSafeX MR semR E Q Sp D V c p) ?_ ⟨Q, Sp, hQ, hSp, hs⟩
  rintro Q' Sp' D V c p ⟨Q, Sp, hQ, hSp, hs⟩
  have hF := hs.proof_unfold
  exact
    { sup := hF.sup
      view := hF.view
      old := fun ho => (hF.old ho).proof_rel_map (fun D₁ D₂ => D₁ = D₂) (fun _ _ e => e ▸ subset_rfl)
        (fun _ _ _ e => e ▸ rfl) (fun _ _ _ e => e ▸ rfl) rfl (hQ D) (hSp D)
        (fun _ _ _ _ _ e hr => e ▸ ⟨Q, Sp, hQ, hSp, hr⟩)
        (fun _ _ _ _ _ _ e hr => e ▸ ⟨_, _, fun _ => subset_rfl, fun _ => subset_rfl, hr⟩)
      extra := fun k v κ C e hC =>
        C.mono (fun _ _ _ _ hr => ⟨Q, Sp, hQ, hSp, hr⟩) (hF.extra k v κ C e hC) }

theorem RSafeX.proof_weaken (hs : RSafeX MR semR E Q Sp D V c p) (hD : D ⊆ D')
    (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q' D₂) (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp' D₂) :
    RSafeX MR semR E Q' Sp' D' V c p := by
  refine RSafeX.proof_coind (R := fun Q' Sp' D' V c p => ∃ (Q : RPostQ 𝔸 Mem Fml X)
      (Sp : RPostS 𝔸 Mem Fml) (D : Finset 𝔸), D ⊆ D' ∧
      (∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q' D₂) ∧ (∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp' D₂) ∧
      RSafeX MR semR E Q Sp D V c p) ?_ ⟨Q, Sp, D, hD, hQ, hSp, hs⟩
  rintro Q' Sp' D' V c p ⟨Q, Sp, D, hD, hQ, hSp, hs⟩
  have hF := hs.proof_unfold
  exact
    { sup := supports_mono hD hF.sup
      view := hF.view.trans hD
      old := fun ho => (hF.old ho).proof_rel_map (fun D₁ D₂ => D₁ ⊆ D₂) (fun _ _ h => h)
        (fun _ _ _ h => Finset.union_subset_union_left h)
        (fun _ _ a h => Finset.insert_subset_insert a h) hD (hQ D D' hD) (hSp D D' hD)
        (fun D₁ _ _ _ _ h hr => ⟨Q, Sp, D₁, h, hQ, hSp, hr⟩)
        (fun _ D₁ _ _ _ _ h hr => ⟨_, _, D₁, h, fun _ _ _ => subset_rfl,
          fun _ _ _ => subset_rfl, hr⟩)
      extra := fun k v κ C e hC =>
        C.mono (fun _ _ _ _ ⟨D₁, h, hr⟩ => ⟨Q, Sp, D₁, h, hQ, hSp, hr⟩)
          (C.weaken hD (hF.extra k v κ C e hC)) }

theorem RSafeX.proof_bind {Y : Type} [Nominal 𝔸 Y] {d : X → Tree (thrSigF 𝔸 Fml S).R Y}
    {Q' : RPostQ 𝔸 Mem Fml Y} {sd : Finset 𝔸}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D) (hc : RSafeX MR semR E Q Sp D V c p)
    (hk : ∀ D' x V' p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) →
      supp (𝔸 := 𝔸) V' ⊆ D' → (x, V', p') ∈ Q D' → RSafeX MR semR E Q' Sp D' V' (d x) p') :
    RSafeX MR semR E Q' Sp D V (Tree.bind c d) p := by
  refine RSafeX.proof_coind (R := fun Q' Sp D' V t k => RSafeX MR semR E Q' Sp D' V t k ∨
    ∃ (Q : RPostQ 𝔸 Mem Fml X) (c : Tree (thrSigF 𝔸 Fml S).R X),
      t = Tree.bind c d ∧ D ⊆ D' ∧ RSafeX MR semR E Q Sp D' V c k ∧
      ∀ D'' x V' p', D ⊆ D'' →
        Supports (↑D'' : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) →
        supp (𝔸 := 𝔸) V' ⊆ D'' → (x, V', p') ∈ Q D'' →
        RSafeX MR semR E Q' Sp D'' V' (d x) p') ?_ (Or.inr ⟨Q, c, rfl, subset_rfl, hc, hk⟩)
  rintro Q' Sp D' V t k (hs | ⟨Q, c, rfl, hDD, hc, hk⟩)
  · exact hs.proof_unfold.proof_mono fun _ _ _ _ _ _ h => Or.inl h
  · rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
    · rw [Tree.bot_bind]
      exact RSafeXF.proof_of_old (rSafeDF_bot hc.proof_supp_view)
        (proof_xOld_of_not_base fun _ _ κ e => Tree.bot_ne_node _ κ e)
    · rw [Tree.ret_bind]
      have ho : XOld E (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) :=
        proof_xOld_of_not_base fun _ _ κ e => Tree.ret_ne_node _ _ κ e
      exact (hk D' x V k hDD hc.proof_supports hc.proof_supp_view ((hc.proof_unfold.old ho).ret x rfl)).proof_unfold.proof_mono
        fun _ _ _ _ _ _ h => Or.inl h
    · have hsup := Tree.supports_bind hc.proof_supports hd
      rw [← Finset.coe_union, Tree.bind_node] at hsup
      rw [Tree.bind_node]
      have hsup' := supports_mono (Finset.union_subset subset_rfl (hsd.trans hDD)) hsup
      have hF := hc.proof_unfold
      exact
        { sup := hsup'
          view := hF.view
          old := fun ho => (hF.old fun k v κ₁ e => by
              obtain rfl := Tree.node_act_inj e
              exact ho k v _ rfl).node_map hsup' id
            (fun D'' V' r p' hD h => Or.inr ⟨Q, κ r, rfl, hDD.trans hD, h, hk⟩)
            (fun D'' V' r p' Qf hD h => Or.inr ⟨fun _ => ∅, κ r, rfl, hDD.trans hD, h,
              fun _ _ _ _ _ _ _ hm => False.elim hm⟩)
          extra := fun k v κ₁ C e hC => by
            obtain rfl := Tree.node_act_inj e
            obtain rfl := Tree.node_inj e
            exact C.mono (fun D'' V' b p' ⟨hD, h⟩ => Or.inr ⟨Q, κ b, rfl, hDD.trans hD, h, hk⟩)
              (C.grow (hF.extra k v κ C rfl hC)) }

theorem RSafeX.proof_frame {f pf : Part 𝔸 Mem Fml} (hs : RSafeX MR semR E Q Sp D V c p)
    (hj : Join p f pf) : RSafeX MR semR E (framePostR Q f) (frameStopR Sp f) D V c pf := by
  refine RSafeX.proof_coind (R := fun Q' Sp' D V c k => RSafeX MR semR E Q' Sp' D V c k ∨
    ∃ (Q : RPostQ 𝔸 Mem Fml X) (Sp : RPostS 𝔸 Mem Fml) (h : Part 𝔸 Mem Fml),
      Q' = framePostR Q f ∧ Sp' = frameStopR Sp f ∧ Join h f k ∧ RSafeX MR semR E Q Sp D V c h)
    ?_ (Or.inr ⟨Q, Sp, p, rfl, rfl, hj, hs⟩)
  rintro Q' Sp' D V c pf (hs | ⟨Q, Sp, p, rfl, rfl, hj, hs⟩)
  · exact hs.proof_unfold.proof_mono fun _ _ _ _ _ _ h => Or.inl h
  have hF := hs.proof_unfold
  exact
    { sup := hF.sup
      view := hF.view
      old := fun ho => (hF.old ho).proof_frame_map hj
        (fun _ _ _ p' _ hj' h => Or.inr ⟨Q, Sp, p', rfl, rfl, hj', h⟩)
        (fun _ _ _ _ _ h => Or.inl h)
      extra := fun k v κ C e hC =>
        C.mono (fun _ _ _ _ ⟨p', hj', h⟩ => Or.inr ⟨Q, Sp, p', rfl, rfl, hj', h⟩)
          (C.frame hj (hF.extra k v κ C e hC)) }

theorem RSafeX.proof_above (hmono : ViewGrows MR) (hs : RSafeX MR semR E Q Sp D V c p) :
    RSafeX MR semR E (abovePostR Q V) (aboveStopR Sp V) D V c p := by
  refine RSafeX.proof_coind (R := fun Q' Sp' D V c p => RSafeX MR semR E Q' Sp' D V c p ∨
    ∃ (Q : RPostQ 𝔸 Mem Fml X) (Sp : RPostS 𝔸 Mem Fml) (V₀ : RA.View 𝔸),
      Q' = abovePostR Q V₀ ∧ Sp' = aboveStopR Sp V₀ ∧ V₀ ≤ V ∧ RSafeX MR semR E Q Sp D V c p) ?_
    (Or.inr ⟨Q, Sp, V, rfl, rfl, le_rfl, hs⟩)
  rintro Q' Sp' D V c p (hs | ⟨Q, Sp, V₀, rfl, rfl, hV, hs⟩)
  · exact hs.proof_unfold.proof_mono fun _ _ _ _ _ _ h => Or.inl h
  have hF := hs.proof_unfold
  exact
    { sup := hF.sup
      view := hF.view
      old := fun ho => (hF.old ho).proof_above_map hmono hV
        (fun _ _ _ _ h hr => Or.inr ⟨Q, Sp, V₀, rfl, rfl, h, hr⟩)
        (fun _ _ _ _ _ h => Or.inl h)
      extra := fun k v κ C e hC =>
        C.mono (fun _ _ _ _ ⟨h, hr⟩ => Or.inr ⟨Q, Sp, V₀, rfl, rfl, hV.trans h, hr⟩)
          (C.above hF.view (hF.extra k v κ C e hC)) }

theorem RSafeX.proof_frame_sem (hmono : ViewGrows MR) {F : RA.View 𝔸 → Set (Part 𝔸 Mem Fml)}
    (hF : ∀ V V', V ≤ V' → F V ⊆ F V') {f pf : Part 𝔸 Mem Fml}
    (hs : RSafeX MR semR E Q Sp D V c p) (hj : Join p f pf) (hf : f ∈ F V) :
    RSafeX MR semR E
      (fun D => {y | ∃ p' f', Join p' f' y.2.2 ∧ (y.1, y.2.1, p') ∈ Q D ∧ f' ∈ F y.2.1})
      (fun D => {y | ∃ p' f', Join p' f' y.2 ∧ (y.1, p') ∈ Sp D ∧ f' ∈ F y.1}) D V c pf :=
  ((hs.proof_frame hj).proof_above hmono).proof_conseq
    (fun _ _ hy => by
      obtain ⟨⟨p', hj', hq⟩, hV⟩ := hy
      exact ⟨p', f, hj', hq, hF _ _ hV hf⟩)
    (fun _ _ hy => by
      obtain ⟨⟨p', hj', hq⟩, hV⟩ := hy
      exact ⟨p', f, hj', hq, hF _ _ hV hf⟩)

end Laws

end RAV

end SSA
