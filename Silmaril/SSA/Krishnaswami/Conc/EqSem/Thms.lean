module

public import Silmaril.SSA.Krishnaswami.Conc.EqSem.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Conc.EqSem

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqSem.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

variable {T : ThrModel I}

/-- The postcondition of the body of a loop grows with the names known. -/
theorem monotone_sumPost {X Y : Type} {Q : Finset 𝔸 → Set (Y × Part 𝔸 W T.Fml)}
    {J : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)} (hQ : Monotone Q) (hJ : Monotone J) :
    Monotone fun D => sumPost (Q D) (J D) :=
  proof_monotone_sumPost hQ hJ

namespace EqSem

variable (E : EqSem T) {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-- The second of two equal trees is safe. -/
theorem safe' {Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)} {D : Finset 𝔸} {c c' : T.Tr X}
    {p : Part 𝔸 W T.Fml} (h : E.Rel Q Sp D c c' p) : I.Mt.SafeD T.sem Q Sp D c' p :=
  E.safe (E.symm h)

/-- A weaker postcondition, where the names known have those known at the start: sequencing with
`ret`. -/
theorem post {Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)} {D : Finset 𝔸} {c c' : T.Tr X}
    {p : Part 𝔸 W T.Fml} (hQ : Monotone Q) (hQ' : Monotone Q') (hSp : Monotone Sp)
    (hp : supp p ⊆ D) (h : E.Rel Q (fun _ => ∅) D c c' p)
    (hQQ : ∀ D' x p', D ⊆ D' → (x, p') ∈ Q D' → supp p' ⊆ D' ∧ (x, p') ∈ Q' D') :
    E.Rel Q' Sp D c c' p :=
  proof_post E hQ hQ' hSp hp h hQQ

/-- Sequencing, for first trees whose postcondition has the names of the part. -/
theorem bindN {Q₀ : Set (X × Part 𝔸 W T.Fml)} {Q' : Finset 𝔸 → Set (Y × Part 𝔸 W T.Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)} {D sd : Finset 𝔸} {c c' : T.Tr X}
    {d d' : X → T.Tr Y} {p : Part 𝔸 W T.Fml} (hQ' : Monotone Q') (hSp : Monotone Sp)
    (hd : FunSupports (↑sd : Set 𝔸) d) (hd' : FunSupports (↑sd : Set 𝔸) d') (hsd : sd ⊆ D)
    (hp : supp p ⊆ D) (hc : E.Rel (Machine.namesPost Q₀) (fun _ => ∅) D c c' p)
    (hk : ∀ D' x p', D ⊆ D' → supp x ⊆ D' → supp p' ⊆ D' → (x, p') ∈ Q₀ →
      E.Rel Q' Sp D' (d x) (d' x) p') :
    E.Rel Q' Sp D (Tree.bind c d) (Tree.bind c' d') p :=
  proof_bindN E hQ' hSp hd hd' hsd hp hc hk

end EqSem

variable {Γ : Ctx S}

section Laws

variable (E : EqSem T) {l k k' : S.LTy} {L : LTyR T.parts Γ l}

/-- The first of two equal trees is safe. -/
theorem RelAt.safeAt {E : EqSem T} {γ : I.env Γ} {D : Finset 𝔸} {c c' : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} (h : RelAt E L γ D c c' q) : SafeAt L γ D c q :=
  Machine.SafeD.conseq (E.safe h) (fun _ _ hy => hy.1) fun _ => subset_rfl

theorem RelAt.symm {E : EqSem T} {γ : I.env Γ} {D : Finset 𝔸} {c c' : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} (h : RelAt E L γ D c c' q) : RelAt E L γ D c' c q :=
  E.symm h

theorem RelAt.trans {E : EqSem T} {γ : I.env Γ} {D : Finset 𝔸} {c c' c'' : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} (h : RelAt E L γ D c c' q) (h' : RelAt E L γ D c' c'' q) :
    RelAt E L γ D c c'' q :=
  RelAt.proof_trans h h'

/-- A weaker postcondition, at the parts whose names are known. -/
theorem RelAt.post {E : EqSem T} {Γ' : Ctx S} {L' : LTyR T.parts Γ' l}
    {γ : I.env Γ} {γ' : I.env Γ'} {D : Finset 𝔸} {c c' : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} {o' : Obs} (hq : supp q.1 ⊆ D) (h : RelAt E L γ D c c' q)
    (hL : ∀ x p', (x, p') ∈ postD L γ q.2 → (x, p') ∈ postD L' γ' o') :
    E.Rel (Machine.namesPost (postD L' γ' o')) (fun _ => ∅) D c c' q.1 :=
  E.post (monotone_namesPost _) (monotone_namesPost _) monotone_const hq h
    fun _ x p' _ hm => ⟨hm.2, hL x p' hm.1, hm.2⟩

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

/-- A safe tree is equal to itself. -/
theorem RelAt.refl {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml}
    (hD : supp γ ⊆ D) (hq : supp q.1 ⊆ D) (h : SafeAt L γ D c q) : RelAt E L γ D c c q :=
  RelAt.proof_refl E hE hW1 hD hq h

omit hE hW1 in
/-- Sequencing.  The continuations are equal from each part of an exit of the first trees, knowing
its names. -/
theorem RelAt.bind {M : LTyR T.parts Γ k} {γ : I.env Γ} {D : Finset 𝔸} {c c' : T.Tr (I.lab k)}
    {d d' : I.lab k → T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml}
    (hd : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) d)
    (hd' : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) d') (hD : supp γ ⊆ D)
    (hq : supp q.1 ⊆ D) (hc : RelAt E M γ D c c' q)
    (hk : ∀ (x : I.lab k), ∀ q' ∈ M.at γ x, ∀ D' : Finset 𝔸, supp γ ∪ supp x ⊆ D' →
      supp q'.1 ⊆ D' → RelAt E L γ D' (d x) (d' x) q') :
    RelAt E L γ D (Tree.bind c d) (Tree.bind c' d') q :=
  RelAt.proof_bind E hd hd' hD hq hc hk

omit hE hW1 in
/-- Names that are not names of the trees, of the environment or of the part can be forgotten. -/
theorem RelAt.forget {γ : I.env Γ} {D s : Finset 𝔸} {c c' : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} (hD : supp γ ⊆ D) (hc : Supports (↑D : Set 𝔸) c)
    (hc' : Supports (↑D : Set 𝔸) c') (hq : supp q.1 ⊆ D) (h : RelAt E L γ (D ∪ s) c c' q) :
    RelAt E L γ D c c' q :=
  RelAt.proof_forget E hD hc hc' hq h

omit hE hW1 in
/-- A stronger stoup. -/
theorem RelAt.narrow {L' : LTyR T.parts Γ l} {γ : I.env Γ} {D : Finset 𝔸}
    {c c' : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml} (hq : supp q.1 ⊆ D)
    (h : RelAt E L γ D c c' q) (hL : ∀ e, L.at γ e ⊆ L'.at γ e) : RelAt E L' γ D c c' q :=
  RelAt.post hq h fun x _ ⟨O, hO⟩ => ⟨O, hL x hO⟩

omit hE in
/-- The frame rule. -/
theorem RelAt.frame {γ : I.env Γ} {D : Finset 𝔸} {c c' : T.Tr (I.lab l)}
    {q f qf : LPart 𝔸 W T.Fml} (hqf : supp qf.1 ⊆ D) (h : RelAt E L γ D c c' q)
    {F : CAssn T Γ} (hf : f ∈ F.sat γ) (hj : Join q f qf) :
    RelAt E (L.star F) γ D c c' qf :=
  RelAt.proof_frame E hW1 hqf h hf hj

end Laws

section Rules

variable {E : EqSem T} {l k k' : S.LTy} {L : LTyR T.parts Γ l}

/-! ### Both sides are valid -/

theorem CEqReg.left {r r' : CTm T Γ l .reg} {P : CAssn T Γ} (h : CEqReg E L r r' P) :
    CValidReg L r P := fun γ q hq D hD hqD => (h γ q hq D hD hqD).safeAt

theorem CEqReg.symm {r r' : CTm T Γ l .reg} {P : CAssn T Γ} (h : CEqReg E L r r' P) :
    CEqReg E L r' r P := fun γ q hq D hD hqD => (h γ q hq D hD hqD).symm

theorem CEqReg.right {r r' : CTm T Γ l .reg} {P : CAssn T Γ} (h : CEqReg E L r r' P) :
    CValidReg L r' P := h.symm.left

theorem CEqReg.trans {r r' r'' : CTm T Γ l .reg} {P : CAssn T Γ} (h : CEqReg E L r r' P)
    (h' : CEqReg E L r' r'' P) : CEqReg E L r r'' P :=
  fun γ q hq D hD hqD => (h γ q hq D hD hqD).trans (h' γ q hq D hD hqD)

theorem CEqLab.left {t t' : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k} (h : CEqLab E L t t' M) :
    CValidLab L t M := fun γ e q hq D hD hqD => (h γ e q hq D hD hqD).safeAt

theorem CEqLab.symm {t t' : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k} (h : CEqLab E L t t' M) :
    CEqLab E L t' t M := fun γ e q hq D hD hqD => (h γ e q hq D hD hqD).symm

theorem CEqLab.right {t t' : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CEqLab E L t t' M) : CValidLab L t' M := h.symm.left

theorem CEqLab.trans {t t' t'' : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CEqLab E L t t' M) (h' : CEqLab E L t' t'' M) : CEqLab E L t t'' M :=
  fun γ e q hq D hD hqD => (h γ e q hq D hD hqD).trans (h' γ e q hq D hD hqD)

/-! ### Rules that need no field but `post` -/

/-- conseq -/
theorem CEqReg.conseq {r r' : CTm T Γ l .reg} {P P' : CAssn T Γ} (h : CEqReg E L r r' P)
    (hP : P'.Entails P) : CEqReg E L r r' P' := fun γ q hq D hD hqD => h γ q (hP γ hq) D hD hqD

/-- narrow -/
theorem CEqReg.narrow {L' : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg} {P : CAssn T Γ}
    (h : CEqReg E L r r' P) (hL : ∀ γ e, L.at γ e ⊆ L'.at γ e) : CEqReg E L' r r' P :=
  fun γ q hq D hD hqD => RelAt.narrow E hqD (h γ q hq D hD hqD) (hL γ)

/-- The rule `∨`. -/
theorem CEqReg.or {r r' : CTm T Γ l .reg} {P P' : CAssn T Γ} (h : CEqReg E L r r' P)
    (h' : CEqReg E L r r' P') : CEqReg E L r r' (P.or P') :=
  fun γ q hq D hD hqD => hq.elim (fun h1 => h γ q h1 D hD hqD) fun h1 => h' γ q h1 D hD hqD

/-- The rule `⊥`. -/
theorem CEqReg.bot {r r' : CTm T Γ l .reg} : CEqReg E L r r' .bot := fun _ _ hq => hq.elim

/-- sub -/
theorem CEqLab.sub {M M' : LTyR T.parts Γ k} {t t' : CTm T Γ l (.lab k)}
    (h : CEqLab E L t t' M) (hM : ∀ γ e, M'.at γ e ⊆ M.at γ e) : CEqLab E L t t' M' :=
  fun γ e q hq D hD hqD => h γ e q (hM γ e hq) D hD hqD

/-- narrow, for a label term -/
theorem CEqLab.narrow {L' : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
    {t t' : CTm T Γ l (.lab k)} (h : CEqLab E L t t' M) (hL : ∀ γ e, L.at γ e ⊆ L'.at γ e) :
    CEqLab E L' t t' M :=
  fun γ e q hq D hD hqD => RelAt.narrow E hqD (h γ e q hq D hD hqD) (hL γ)

/-! ### Congruence for the label formers with no tree of their own -/

theorem CEqLab.fst {M₁ : LTyR T.parts Γ k} {M₂ : LTyR T.parts Γ k'}
    {t t' : CTm T Γ l (.lab (.prod k k'))} (h : CEqLab E L t t' (.prod M₁ M₂)) :
    CEqLab E L (.fst t) (.fst t') M₁ := fun γ e q hq D hD hqD => by
  have e1 : supp (𝔸 := 𝔸) (Sum.inl e : I.lab (.prod k k')) = supp e := supp_inl e
  exact h γ (.inl e) q hq D (by rw [e1]; exact hD) hqD

theorem CEqLab.snd {M₁ : LTyR T.parts Γ k} {M₂ : LTyR T.parts Γ k'}
    {t t' : CTm T Γ l (.lab (.prod k k'))} (h : CEqLab E L t t' (.prod M₁ M₂)) :
    CEqLab E L (.snd t) (.snd t') M₂ := fun γ e q hq D hD hqD => by
  have e1 : supp (𝔸 := 𝔸) (Sum.inr e : I.lab (.prod k k')) = supp e := supp_inr e
  exact h γ (.inr e) q hq D (by rw [e1]; exact hD) hqD

theorem CEqLab.pair {M₁ : LTyR T.parts Γ k} {M₂ : LTyR T.parts Γ k'}
    {t t' : CTm T Γ l (.lab k)} {s s' : CTm T Γ l (.lab k')} (ht : CEqLab E L t t' M₁)
    (hs : CEqLab E L s s' M₂) : CEqLab E L (.pair t s) (.pair t' s') (.prod M₁ M₂) :=
  CEqLab.proof_pair ht hs

/-- cong-λ -/
theorem CEqLab.lam {A : S.Ty} {P : CAssn T (A :: Γ)} {r r' : CTm T (A :: Γ) l .reg} (φ : Fx)
    (h : CEqReg E L.wk r r' P) : CEqLab E L (.lam r) (.lam r') (.arr A P φ) :=
  CEqLab.proof_lam φ h

/-- cong-jump -/
theorem CEqReg.app {A : S.Ty} {P : CAssn T (A :: Γ)} {φ : Fx}
    {t t' : CTm T Γ l (.lab (.arr A))} (h : CEqLab E L t t' (.arr A P φ))
    (v : Tm S .pure Γ A) : CEqReg E L (.app t v) (.app t' v) (P.subst v) :=
  CEqReg.proof_app h v

/-- cong-let -/
theorem CEqReg.let_ {A : S.Ty} {P : CAssn T Γ} {v : Tm S .pure Γ A}
    {r r' : CTm T (A :: Γ) l .reg} (h : CEqReg E L.wk r r' (P.wk.and (Assn.eqTop v))) :
    CEqReg E L (.let_ v r) (.let_ v r') P :=
  CEqReg.proof_let_ h

/-- cong-let-pair -/
theorem CEqReg.letpair {A B : S.Ty} {P : CAssn T Γ} {v : Tm S .pure Γ (.prod A B)}
    {r r' : CTm T (B :: A :: Γ) l .reg}
    (h : CEqReg E L.wk.wk r r' (P.wk.wk.and (Assn.pairTop v))) :
    CEqReg E L (.letpair v r) (.letpair v r') P :=
  CEqReg.proof_letpair h

/-- cong-case -/
theorem CEqReg.case {A B : S.Ty} {P : CAssn T Γ} {v : Tm S .pure Γ (.sum A B)}
    {r₁ r₁' : CTm T (A :: Γ) l .reg} {r₂ r₂' : CTm T (B :: Γ) l .reg}
    (h₁ : CEqReg E L.wk r₁ r₁' (P.wk.and (Assn.inlTop v)))
    (h₂ : CEqReg E L.wk r₂ r₂' (P.wk.and (Assn.inrTop v))) :
    CEqReg E L (.case v r₁ r₂) (.case v r₁' r₂') P :=
  CEqReg.proof_case h₁ h₂

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

/-! ### Reflexivity, and two terms with the same trees -/

/-- refl -/
theorem CEqReg.refl {r : CTm T Γ l .reg} {P : CAssn T Γ} (h : CValidReg L r P) :
    CEqReg E L r r P := fun γ q hq D hD hqD => RelAt.refl E hE hW1 hD hqD (h γ q hq D hD hqD)

/-- Two regions with the same tree at each environment at which `P` has a part are equal at
`P`, if one is valid. -/
theorem CEqReg.of_eq {r r' : CTm T Γ l .reg} {P : CAssn T Γ} (h : CValidReg L r P)
    (he : ∀ γ, (P.sat γ).Nonempty → r.den γ = r'.den γ) : CEqReg E L r r' P :=
  fun γ q hq D hD hqD => by
    rw [← he γ ⟨q, hq⟩]
    exact CEqReg.refl hE hW1 h γ q hq D hD hqD

/-- refl, for a label term -/
theorem CEqLab.refl {t : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k} (h : CValidLab L t M) :
    CEqLab E L t t M := fun γ e q hq D hD hqD =>
  RelAt.refl E hE hW1 (Finset.subset_union_left.trans hD) hqD (h γ e q hq D hD hqD)

/-- Two label terms with the same trees are equal, if one is valid. -/
theorem CEqLab.of_eq {t t' : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k} (h : CValidLab L t M)
    (he : ∀ γ, t.den γ = t'.den γ) : CEqLab E L t t' M := fun γ e q hq D hD hqD => by
  rw [← he γ]
  exact CEqLab.refl hE hW1 h γ e q hq D hD hqD

/-! ### Frame and `∃` -/

omit hE in
/-- frame -/
theorem CEqReg.frame {P : CAssn T Γ} {r r' : CTm T Γ l .reg} (h : CEqReg E L r r' P)
    (F : CAssn T Γ) : CEqReg E (L.star F) r r' (P.star F) := fun γ q hq D hD hqD => by
  obtain ⟨q₁, f, hq₁, hf, hj⟩ := hq
  exact RelAt.frame E hW1 hqD (h γ q₁ hq₁ D hD ((supp_left_of_join hW1 hj).trans hqD)) hf hj

omit hE in
/-- frame, for a label term -/
theorem CEqLab.frame {M : LTyR T.parts Γ k} {t t' : CTm T Γ l (.lab k)}
    (h : CEqLab E L t t' M) (F : CAssn T Γ) : CEqLab E (L.star F) t t' (M.star F) :=
  CEqLab.proof_frame hW1 h F

omit hE hW1 in
/-- The rule `∃` for regions. -/
theorem CEqReg.ex {A : S.Ty} {r r' : CTm T Γ l .reg} {P : CAssn T (A :: Γ)}
    (h : CEqReg E L.wk r.wk r'.wk P) : CEqReg E L r r' P.ex :=
  CEqReg.proof_ex h

/-! ### Congruence for `stoup-let` and `fix` -/

omit hE hW1 in
/-- cong-stoup-let, for a label term -/
theorem CEqLab.slet {M : LTyR T.parts Γ k} {K : LTyR T.parts Γ k'} {t t' : CTm T Γ l (.lab k)}
    {s s' : CTm T Γ k (.lab k')} (ht : CEqLab E L t t' M) (hs : CEqLab E M s s' K) :
    CEqLab E L (.slet t s) (.slet t' s') K := fun γ e q hq D hD hqD =>
  RelAt.bind E (t.funSupports_den γ) (t'.funSupports_den γ) (Finset.subset_union_left.trans hD)
    hqD (hs γ e q hq D hD hqD) fun x q' hq' D' hD' hqD' => ht γ x q' hq' D' hD' hqD'

omit hE hW1 in
/-- cong-stoup-let, for a region -/
theorem CEqReg.slet {M : LTyR T.parts Γ k} {P : CAssn T Γ} {t t' : CTm T Γ l (.lab k)}
    {r r' : CTm T Γ k .reg} (ht : CEqLab E L t t' M) (hr : CEqReg E M r r' P) :
    CEqReg E L (.slet t r) (.slet t' r') P := fun γ q hq D hD hqD =>
  RelAt.bind E (t.funSupports_den γ) (t'.funSupports_den γ) hD hqD (hr γ q hq D hD hqD)
    fun x q' hq' D' hD' hqD' => ht γ x q' hq' D' hD' hqD'

omit hE hW1 in
/-- cong-fix: the bodies are equal at `M` assuming `M`. -/
theorem CEqLab.fix {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ k'} {s s' : CTm T Γ l (.lab k)}
    {t t' : CTm T Γ (.prod k k') (.lab k')} (hs : CEqLab E L s s' K)
    (ht : CEqLab E (.prod K M) t t' M) : CEqLab E L (.fix s t) (.fix s' t') M :=
  CEqLab.proof_fix hs ht

/-- `fix-unique`: a loop with a variant is the only solution of its unfolding equation.  By
induction on the variant: `u` is its unfolding, the unfolding of the loop is the loop, and the two
unfoldings run the body and then `s`, or `u` and the loop at a smaller variant. -/
theorem CEqLab.fixUnique {O : S.Ty} {K : LTyR T.parts Γ k} {M : LTyR T.parts (O :: Γ) k'}
    {s : CTm T Γ l (.lab k)} {t : CTm T Γ (.prod k k') (.lab k')} {u : CTm T Γ l (.lab k')}
    (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) (hwf : WellFounded ρ)
    (hs : CValidLab L s K) (ht : CValidLab (.prod K.wk (M.lower ρ hρ)) t.wk M)
    (hu : CEqLab E L u (t.ssubst (.pair s u)) M.ex) : CEqLab E L u (.fix s t) M.ex :=
  CEqLab.proof_fixUnique hE hW1 ρ hρ hwf hs ht hu

omit hE hW1 in
theorem CTm.den_retVar {A : S.Ty} (δ : I.env (A :: Γ)) :
    (CTm.retVar T Γ A).den δ = Tree.ret δ.2 :=
  CTm.proof_den_retVar δ

omit hE hW1 in
/-- It has the type that the stoup asks for. -/
theorem CValidReg.retVar {A : S.Ty} (P' : CAssn T (A :: Γ)) (φ : Fx) :
    CValidReg (LTyR.arr A P' φ).wk (CTm.retVar T Γ A) P' :=
  CValidReg.proof_retVar P' φ

omit hE hW1 in
/-- It has the type that the stoup asks for. -/
theorem CValidReg.retUnit (P' : CAssn T Γ) (φ : Fx) :
    CValidReg (LTyR.arr .unit (P'.wk (A := .unit)) φ) (CTm.retUnit T Γ) P' :=
  CValidReg.proof_retUnit P' φ

omit hE hW1 in
/-- A node that returns the newest variable, and then a continuation. -/
theorem bind_retVar {X Y : Type} {A : S.Ty} (c : T.Tr X) (j : X → I.ty A) (γ : I.env Γ)
    (d : I.ty A → T.Tr Y) :
    Tree.bind (Tree.bind c fun x => (CTm.retVar T Γ A).den (γ, j x)) d =
      Tree.bind c fun x => d (j x) :=
  proof_bind_retVar c j γ d

omit hE hW1 in
/-- A node that returns `()`, and then a continuation. -/
theorem bind_retUnit {X Y : Type} (c : T.Tr X) (γ : I.env Γ) (d : T.Tr Y) :
    Tree.bind (Tree.bind c fun _ => (CTm.retUnit T Γ).den γ) (fun _ => d) =
      Tree.bind c fun _ => d :=
  proof_bind_retUnit c γ d

/-- A region `s₀` whose exit binds a variable, and then a region: the continuations are equal
at the assertion of the exit. -/
theorem CEqReg.seq {A : S.Ty} {P' : CAssn T (A :: Γ)} {P : CAssn T Γ} {φ : Fx}
    {s s' : CTm T Γ l .reg} {s₀ : CTm T Γ (.arr A) .reg} {r r' : CTm T (A :: Γ) l .reg}
    (h₀ : CValidReg (.arr A P' φ) s₀ P)
    (hs : ∀ γ, s.den γ = Tree.bind (s₀.den γ) fun a => r.den (γ, a))
    (hs' : ∀ γ, s'.den γ = Tree.bind (s₀.den γ) fun a => r'.den (γ, a))
    (hr : CEqReg E L.wk r r' P') : CEqReg E L s s' P :=
  CEqReg.proof_seq hE hW1 h₀ hs hs' hr

/-- A region `s₀` whose exit binds nothing, and then a region. -/
theorem CEqReg.seqU {P' P : CAssn T Γ} {φ : Fx} {s s' : CTm T Γ l .reg}
    {s₀ : CTm T Γ (.arr .unit) .reg} {r r' : CTm T Γ l .reg}
    (h₀ : CValidReg (.arr .unit (P'.wk (A := .unit)) φ) s₀ P)
    (hs : ∀ γ, s.den γ = Tree.bind (s₀.den γ) fun _ => r.den γ)
    (hs' : ∀ γ, s'.den γ = Tree.bind (s₀.den γ) fun _ => r'.den γ)
    (hr : CEqReg E L r r' P') : CEqReg E L s s' P :=
  CEqReg.proof_seqU hE hW1 h₀ hs hs' hr

end Rules

end Ref

end SSA
