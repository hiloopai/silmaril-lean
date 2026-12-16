module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqSem.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.EqSem

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqSem.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

variable {T : ThrModelD16 I}

/-- The postcondition of the body of a loop grows with the names known. -/
theorem monotone_sumPostD16 {X Y : Type} {Q : Finset 𝔸 → Set (Y × Part 𝔸 W T.Fml)}
    {J : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)} (hQ : Monotone Q) (hJ : Monotone J) :
    Monotone fun D => sumPost (Q D) (J D) :=
  proof_monotone_sumPostD16 hQ hJ

namespace EqSemD16

variable (E : EqSemD16 T) {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-- The second of two equal trees is safe. -/
theorem safe' {Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)} {D : Finset 𝔸} {c c' : T.Tr X}
    {p : Part 𝔸 W T.Fml} (h : E.Rel Q Sp D c c' p) : I.Mt.SafeDRev T.sem Q Sp D c' p :=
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

end EqSemD16

variable {Γ : Ctx S}

section Laws

variable (E : EqSemD16 T) {l k k' : S.LTy} {L : LTyRD16 T.parts Γ l}

/-- The first of two equal trees is safe. -/
theorem RelAtD16.safeAt {E : EqSemD16 T} {γ : I.env Γ} {D : Finset 𝔸} {c c' : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} (h : RelAtD16 E L γ D c c' q) : SafeAtD16 L γ D c q :=
  Machine.SafeDRev.conseq (E.safe h) (fun _ _ hy => hy.1) fun _ => subset_rfl

theorem RelAtD16.symm {E : EqSemD16 T} {γ : I.env Γ} {D : Finset 𝔸} {c c' : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} (h : RelAtD16 E L γ D c c' q) : RelAtD16 E L γ D c' c q :=
  E.symm h

theorem RelAtD16.trans {E : EqSemD16 T} {γ : I.env Γ} {D : Finset 𝔸} {c c' c'' : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} (h : RelAtD16 E L γ D c c' q) (h' : RelAtD16 E L γ D c' c'' q) :
    RelAtD16 E L γ D c c'' q :=
  RelAtD16.proof_trans h h'

/-- A weaker postcondition, at the parts whose names are known. -/
theorem RelAtD16.post {E : EqSemD16 T} {Γ' : Ctx S} {L' : LTyRD16 T.parts Γ' l}
    {γ : I.env Γ} {γ' : I.env Γ'} {D : Finset 𝔸} {c c' : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} {o' : Obs} (hq : supp q.1 ⊆ D) (h : RelAtD16 E L γ D c c' q)
    (hL : ∀ x p', (x, p') ∈ postDD16 L γ q.2 → (x, p') ∈ postDD16 L' γ' o') :
    E.Rel (Machine.namesPost (postDD16 L' γ' o')) (fun _ => ∅) D c c' q.1 :=
  E.post (monotone_namesPostD16 _) (monotone_namesPostD16 _) monotone_const hq h
    fun _ x p' _ hm => ⟨hm.2, hL x p' hm.1, hm.2⟩

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

/-- A safe tree is equal to itself. -/
theorem RelAtD16.refl {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml}
    (hD : supp γ ⊆ D) (hq : supp q.1 ⊆ D) (h : SafeAtD16 L γ D c q) : RelAtD16 E L γ D c c q :=
  RelAtD16.proof_refl E hE hW1 hD hq h

omit hE hW1 in
/-- Sequencing.  The continuations are equal from each part of an exit of the first trees, knowing
its names. -/
theorem RelAtD16.bind {M : LTyRD16 T.parts Γ k} {γ : I.env Γ} {D : Finset 𝔸} {c c' : T.Tr (I.lab k)}
    {d d' : I.lab k → T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml}
    (hd : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) d)
    (hd' : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) d') (hD : supp γ ⊆ D)
    (hq : supp q.1 ⊆ D) (hc : RelAtD16 E M γ D c c' q)
    (hk : ∀ (x : I.lab k), ∀ q' ∈ M.at γ x, ∀ D' : Finset 𝔸, supp γ ∪ supp x ⊆ D' →
      supp q'.1 ⊆ D' → RelAtD16 E L γ D' (d x) (d' x) q') :
    RelAtD16 E L γ D (Tree.bind c d) (Tree.bind c' d') q :=
  RelAtD16.proof_bind E hd hd' hD hq hc hk

omit hE hW1 in
/-- Names that are not names of the trees, of the environment or of the part can be forgotten. -/
theorem RelAtD16.forget {γ : I.env Γ} {D s : Finset 𝔸} {c c' : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} (hD : supp γ ⊆ D) (hc : Supports (↑D : Set 𝔸) c)
    (hc' : Supports (↑D : Set 𝔸) c') (hq : supp q.1 ⊆ D) (h : RelAtD16 E L γ (D ∪ s) c c' q) :
    RelAtD16 E L γ D c c' q :=
  RelAtD16.proof_forget E hD hc hc' hq h

omit hE hW1 in
/-- A stronger stoup. -/
theorem RelAtD16.narrow {L' : LTyRD16 T.parts Γ l} {γ : I.env Γ} {D : Finset 𝔸}
    {c c' : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml} (hq : supp q.1 ⊆ D)
    (h : RelAtD16 E L γ D c c' q) (hL : ∀ e, L.at γ e ⊆ L'.at γ e) : RelAtD16 E L' γ D c c' q :=
  RelAtD16.post hq h fun x _ ⟨O, hO⟩ => ⟨O, hL x hO⟩

omit hE in
/-- The frame rule. -/
theorem RelAtD16.frame {γ : I.env Γ} {D : Finset 𝔸} {c c' : T.Tr (I.lab l)}
    {q f qf : LPart 𝔸 W T.Fml} (hqf : supp qf.1 ⊆ D) (h : RelAtD16 E L γ D c c' q)
    {F : CAssnD16 T Γ} (hf : f ∈ F.sat γ) (hj : Join q f qf) :
    RelAtD16 E (L.star F) γ D c c' qf :=
  RelAtD16.proof_frame E hW1 hqf h hf hj

end Laws

section Rules

variable {E : EqSemD16 T} {l k k' : S.LTy} {L : LTyRD16 T.parts Γ l}

/-! ### Both sides are valid -/

theorem CEqRegD16.left {r r' : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ} (h : CEqRegD16 E L r r' P) :
    CValidRegD16 L r P := fun γ q hq D hD hqD => (h γ q hq D hD hqD).safeAt

theorem CEqRegD16.symm {r r' : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ} (h : CEqRegD16 E L r r' P) :
    CEqRegD16 E L r' r P := fun γ q hq D hD hqD => (h γ q hq D hD hqD).symm

theorem CEqRegD16.right {r r' : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ} (h : CEqRegD16 E L r r' P) :
    CValidRegD16 L r' P := h.symm.left

theorem CEqRegD16.trans {r r' r'' : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ} (h : CEqRegD16 E L r r' P)
    (h' : CEqRegD16 E L r' r'' P) : CEqRegD16 E L r r'' P :=
  fun γ q hq D hD hqD => (h γ q hq D hD hqD).trans (h' γ q hq D hD hqD)

theorem CEqLabD16.left {t t' : CTmD16 T Γ l (.lab k)} {M : LTyRD16 T.parts Γ k} (h : CEqLabD16 E L t t' M) :
    CValidLabD16 L t M := fun γ e q hq D hD hqD => (h γ e q hq D hD hqD).safeAt

theorem CEqLabD16.symm {t t' : CTmD16 T Γ l (.lab k)} {M : LTyRD16 T.parts Γ k} (h : CEqLabD16 E L t t' M) :
    CEqLabD16 E L t' t M := fun γ e q hq D hD hqD => (h γ e q hq D hD hqD).symm

theorem CEqLabD16.right {t t' : CTmD16 T Γ l (.lab k)} {M : LTyRD16 T.parts Γ k}
    (h : CEqLabD16 E L t t' M) : CValidLabD16 L t' M := h.symm.left

theorem CEqLabD16.trans {t t' t'' : CTmD16 T Γ l (.lab k)} {M : LTyRD16 T.parts Γ k}
    (h : CEqLabD16 E L t t' M) (h' : CEqLabD16 E L t' t'' M) : CEqLabD16 E L t t'' M :=
  fun γ e q hq D hD hqD => (h γ e q hq D hD hqD).trans (h' γ e q hq D hD hqD)

/-! ### Rules that need no field but `post` -/

/-- conseq -/
theorem CEqRegD16.conseq {r r' : CTmD16 T Γ l .reg} {P P' : CAssnD16 T Γ} (h : CEqRegD16 E L r r' P)
    (hP : P'.Entails P) : CEqRegD16 E L r r' P' := fun γ q hq D hD hqD => h γ q (hP γ hq) D hD hqD

/-- narrow -/
theorem CEqRegD16.narrow {L' : LTyRD16 T.parts Γ l} {r r' : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ}
    (h : CEqRegD16 E L r r' P) (hL : ∀ γ e, L.at γ e ⊆ L'.at γ e) : CEqRegD16 E L' r r' P :=
  fun γ q hq D hD hqD => RelAtD16.narrow E hqD (h γ q hq D hD hqD) (hL γ)

/-- The rule `∨`. -/
theorem CEqRegD16.or {r r' : CTmD16 T Γ l .reg} {P P' : CAssnD16 T Γ} (h : CEqRegD16 E L r r' P)
    (h' : CEqRegD16 E L r r' P') : CEqRegD16 E L r r' (P.or P') :=
  fun γ q hq D hD hqD => hq.elim (fun h1 => h γ q h1 D hD hqD) fun h1 => h' γ q h1 D hD hqD

/-- The rule `⊥`. -/
theorem CEqRegD16.bot {r r' : CTmD16 T Γ l .reg} : CEqRegD16 E L r r' .bot := fun _ _ hq => hq.elim

/-- sub -/
theorem CEqLabD16.sub {M M' : LTyRD16 T.parts Γ k} {t t' : CTmD16 T Γ l (.lab k)}
    (h : CEqLabD16 E L t t' M) (hM : ∀ γ e, M'.at γ e ⊆ M.at γ e) : CEqLabD16 E L t t' M' :=
  fun γ e q hq D hD hqD => h γ e q (hM γ e hq) D hD hqD

/-- narrow, for a label term -/
theorem CEqLabD16.narrow {L' : LTyRD16 T.parts Γ l} {M : LTyRD16 T.parts Γ k}
    {t t' : CTmD16 T Γ l (.lab k)} (h : CEqLabD16 E L t t' M) (hL : ∀ γ e, L.at γ e ⊆ L'.at γ e) :
    CEqLabD16 E L' t t' M :=
  fun γ e q hq D hD hqD => RelAtD16.narrow E hqD (h γ e q hq D hD hqD) (hL γ)

/-! ### Congruence for the label formers with no tree of their own -/

theorem CEqLabD16.fst {M₁ : LTyRD16 T.parts Γ k} {M₂ : LTyRD16 T.parts Γ k'}
    {t t' : CTmD16 T Γ l (.lab (.prod k k'))} (h : CEqLabD16 E L t t' (.prod M₁ M₂)) :
    CEqLabD16 E L (.fst t) (.fst t') M₁ := fun γ e q hq D hD hqD => by
  have e1 : supp (𝔸 := 𝔸) (Sum.inl e : I.lab (.prod k k')) = supp e := supp_inl e
  exact h γ (.inl e) q hq D (by rw [e1]; exact hD) hqD

theorem CEqLabD16.snd {M₁ : LTyRD16 T.parts Γ k} {M₂ : LTyRD16 T.parts Γ k'}
    {t t' : CTmD16 T Γ l (.lab (.prod k k'))} (h : CEqLabD16 E L t t' (.prod M₁ M₂)) :
    CEqLabD16 E L (.snd t) (.snd t') M₂ := fun γ e q hq D hD hqD => by
  have e1 : supp (𝔸 := 𝔸) (Sum.inr e : I.lab (.prod k k')) = supp e := supp_inr e
  exact h γ (.inr e) q hq D (by rw [e1]; exact hD) hqD

theorem CEqLabD16.pair {M₁ : LTyRD16 T.parts Γ k} {M₂ : LTyRD16 T.parts Γ k'}
    {t t' : CTmD16 T Γ l (.lab k)} {s s' : CTmD16 T Γ l (.lab k')} (ht : CEqLabD16 E L t t' M₁)
    (hs : CEqLabD16 E L s s' M₂) : CEqLabD16 E L (.pair t s) (.pair t' s') (.prod M₁ M₂) :=
  CEqLabD16.proof_pair ht hs

/-- cong-λ -/
theorem CEqLabD16.lam {A : S.Ty} {P : CAssnD16 T (A :: Γ)} {r r' : CTmD16 T (A :: Γ) l .reg} (φ : Fx)
    (h : CEqRegD16 E L.wk r r' P) : CEqLabD16 E L (.lam r) (.lam r') (.arr A P φ) :=
  CEqLabD16.proof_lam φ h

/-- cong-jump -/
theorem CEqRegD16.app {A : S.Ty} {P : CAssnD16 T (A :: Γ)} {φ : Fx}
    {t t' : CTmD16 T Γ l (.lab (.arr A))} (h : CEqLabD16 E L t t' (.arr A P φ))
    (v : Tm S .pure Γ A) : CEqRegD16 E L (.app t v) (.app t' v) (P.subst v) :=
  CEqRegD16.proof_app h v

/-- cong-let -/
theorem CEqRegD16.let_ {A : S.Ty} {P : CAssnD16 T Γ} {v : Tm S .pure Γ A}
    {r r' : CTmD16 T (A :: Γ) l .reg} (h : CEqRegD16 E L.wk r r' (P.wk.and (AssnD16.eqTop v))) :
    CEqRegD16 E L (.let_ v r) (.let_ v r') P :=
  CEqRegD16.proof_let_ h

/-- cong-let-pair -/
theorem CEqRegD16.letpair {A B : S.Ty} {P : CAssnD16 T Γ} {v : Tm S .pure Γ (.prod A B)}
    {r r' : CTmD16 T (B :: A :: Γ) l .reg}
    (h : CEqRegD16 E L.wk.wk r r' (P.wk.wk.and (AssnD16.pairTop v))) :
    CEqRegD16 E L (.letpair v r) (.letpair v r') P :=
  CEqRegD16.proof_letpair h

/-- cong-case -/
theorem CEqRegD16.case {A B : S.Ty} {P : CAssnD16 T Γ} {v : Tm S .pure Γ (.sum A B)}
    {r₁ r₁' : CTmD16 T (A :: Γ) l .reg} {r₂ r₂' : CTmD16 T (B :: Γ) l .reg}
    (h₁ : CEqRegD16 E L.wk r₁ r₁' (P.wk.and (AssnD16.inlTop v)))
    (h₂ : CEqRegD16 E L.wk r₂ r₂' (P.wk.and (AssnD16.inrTop v))) :
    CEqRegD16 E L (.case v r₁ r₂) (.case v r₁' r₂') P :=
  CEqRegD16.proof_case h₁ h₂

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

/-! ### Reflexivity, and two terms with the same trees -/

/-- refl -/
theorem CEqRegD16.refl {r : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ} (h : CValidRegD16 L r P) :
    CEqRegD16 E L r r P := fun γ q hq D hD hqD => RelAtD16.refl E hE hW1 hD hqD (h γ q hq D hD hqD)

/-- Two regions with the same tree at each environment at which `P` has a part are equal at
`P`, if one is valid. -/
theorem CEqRegD16.of_eq {r r' : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ} (h : CValidRegD16 L r P)
    (he : ∀ γ, (P.sat γ).Nonempty → r.den γ = r'.den γ) : CEqRegD16 E L r r' P :=
  fun γ q hq D hD hqD => by
    rw [← he γ ⟨q, hq⟩]
    exact CEqRegD16.refl hE hW1 h γ q hq D hD hqD

/-- refl, for a label term -/
theorem CEqLabD16.refl {t : CTmD16 T Γ l (.lab k)} {M : LTyRD16 T.parts Γ k} (h : CValidLabD16 L t M) :
    CEqLabD16 E L t t M := fun γ e q hq D hD hqD =>
  RelAtD16.refl E hE hW1 (Finset.subset_union_left.trans hD) hqD (h γ e q hq D hD hqD)

/-- Two label terms with the same trees are equal, if one is valid. -/
theorem CEqLabD16.of_eq {t t' : CTmD16 T Γ l (.lab k)} {M : LTyRD16 T.parts Γ k} (h : CValidLabD16 L t M)
    (he : ∀ γ, t.den γ = t'.den γ) : CEqLabD16 E L t t' M := fun γ e q hq D hD hqD => by
  rw [← he γ]
  exact CEqLabD16.refl hE hW1 h γ e q hq D hD hqD

/-! ### Frame and `∃` -/

omit hE in
/-- frame -/
theorem CEqRegD16.frame {P : CAssnD16 T Γ} {r r' : CTmD16 T Γ l .reg} (h : CEqRegD16 E L r r' P)
    (F : CAssnD16 T Γ) : CEqRegD16 E (L.star F) r r' (P.star F) := fun γ q hq D hD hqD => by
  obtain ⟨q₁, f, hq₁, hf, hj⟩ := hq
  exact RelAtD16.frame E hW1 hqD (h γ q₁ hq₁ D hD ((supp_left_of_joinD16 hW1 hj).trans hqD)) hf hj

omit hE in
/-- frame, for a label term -/
theorem CEqLabD16.frame {M : LTyRD16 T.parts Γ k} {t t' : CTmD16 T Γ l (.lab k)}
    (h : CEqLabD16 E L t t' M) (F : CAssnD16 T Γ) : CEqLabD16 E (L.star F) t t' (M.star F) :=
  CEqLabD16.proof_frame hW1 h F

omit hE hW1 in
/-- The rule `∃` for regions. -/
theorem CEqRegD16.ex {A : S.Ty} {r r' : CTmD16 T Γ l .reg} {P : CAssnD16 T (A :: Γ)}
    (h : CEqRegD16 E L.wk r.wk r'.wk P) : CEqRegD16 E L r r' P.ex :=
  CEqRegD16.proof_ex h

/-! ### Congruence for `stoup-let` and `fix` -/

omit hE hW1 in
/-- cong-stoup-let, for a label term -/
theorem CEqLabD16.slet {M : LTyRD16 T.parts Γ k} {K : LTyRD16 T.parts Γ k'} {t t' : CTmD16 T Γ l (.lab k)}
    {s s' : CTmD16 T Γ k (.lab k')} (ht : CEqLabD16 E L t t' M) (hs : CEqLabD16 E M s s' K) :
    CEqLabD16 E L (.slet t s) (.slet t' s') K := fun γ e q hq D hD hqD =>
  RelAtD16.bind E (t.funSupports_den γ) (t'.funSupports_den γ) (Finset.subset_union_left.trans hD)
    hqD (hs γ e q hq D hD hqD) fun x q' hq' D' hD' hqD' => ht γ x q' hq' D' hD' hqD'

omit hE hW1 in
/-- cong-stoup-let, for a region -/
theorem CEqRegD16.slet {M : LTyRD16 T.parts Γ k} {P : CAssnD16 T Γ} {t t' : CTmD16 T Γ l (.lab k)}
    {r r' : CTmD16 T Γ k .reg} (ht : CEqLabD16 E L t t' M) (hr : CEqRegD16 E M r r' P) :
    CEqRegD16 E L (.slet t r) (.slet t' r') P := fun γ q hq D hD hqD =>
  RelAtD16.bind E (t.funSupports_den γ) (t'.funSupports_den γ) hD hqD (hr γ q hq D hD hqD)
    fun x q' hq' D' hD' hqD' => ht γ x q' hq' D' hD' hqD'

omit hE hW1 in
/-- cong-fix: the bodies are equal at `M` assuming `M`. -/
theorem CEqLabD16.fix {K : LTyRD16 T.parts Γ k} {M : LTyRD16 T.parts Γ k'} {s s' : CTmD16 T Γ l (.lab k)}
    {t t' : CTmD16 T Γ (.prod k k') (.lab k')} (hs : CEqLabD16 E L s s' K)
    (ht : CEqLabD16 E (.prod K M) t t' M) : CEqLabD16 E L (.fix s t) (.fix s' t') M :=
  CEqLabD16.proof_fix hs ht

/-- `fix-unique`: a loop with a variant is the only solution of its unfolding equation.  By
induction on the variant: `u` is its unfolding, the unfolding of the loop is the loop, and the two
unfoldings run the body and then `s`, or `u` and the loop at a smaller variant. -/
theorem CEqLabD16.fixUnique {O : S.Ty} {K : LTyRD16 T.parts Γ k} {M : LTyRD16 T.parts (O :: Γ) k'}
    {s : CTmD16 T Γ l (.lab k)} {t : CTmD16 T Γ (.prod k k') (.lab k')} {u : CTmD16 T Γ l (.lab k')}
    (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) (hwf : WellFounded ρ)
    (hs : CValidLabD16 L s K) (ht : CValidLabD16 (.prod K.wk (M.lower ρ hρ)) t.wk M)
    (hu : CEqLabD16 E L u (t.ssubst (.pair s u)) M.ex) : CEqLabD16 E L u (.fix s t) M.ex :=
  CEqLabD16.proof_fixUnique hE hW1 ρ hρ hwf hs ht hu

omit hE hW1 in
theorem CTmD16.den_retVar {A : S.Ty} (δ : I.env (A :: Γ)) :
    (CTmD16.retVar T Γ A).den δ = Tree.ret δ.2 :=
  CTmD16.proof_den_retVar δ

omit hE hW1 in
/-- It has the type that the stoup asks for. -/
theorem CValidRegD16.retVar {A : S.Ty} (P' : CAssnD16 T (A :: Γ)) (φ : Fx) :
    CValidRegD16 (LTyRD16.arr A P' φ).wk (CTmD16.retVar T Γ A) P' :=
  CValidRegD16.proof_retVar P' φ

omit hE hW1 in
/-- It has the type that the stoup asks for. -/
theorem CValidRegD16.retUnit (P' : CAssnD16 T Γ) (φ : Fx) :
    CValidRegD16 (LTyRD16.arr .unit (P'.wk (A := .unit)) φ) (CTmD16.retUnit T Γ) P' :=
  CValidRegD16.proof_retUnit P' φ

omit hE hW1 in
/-- A node that returns the newest variable, and then a continuation. -/
theorem bind_retVarD16 {X Y : Type} {A : S.Ty} (c : T.Tr X) (j : X → I.ty A) (γ : I.env Γ)
    (d : I.ty A → T.Tr Y) :
    Tree.bind (Tree.bind c fun x => (CTmD16.retVar T Γ A).den (γ, j x)) d =
      Tree.bind c fun x => d (j x) :=
  proof_bind_retVarD16 c j γ d

omit hE hW1 in
/-- A node that returns `()`, and then a continuation. -/
theorem bind_retUnitD16 {X Y : Type} (c : T.Tr X) (γ : I.env Γ) (d : T.Tr Y) :
    Tree.bind (Tree.bind c fun _ => (CTmD16.retUnit T Γ).den γ) (fun _ => d) =
      Tree.bind c fun _ => d :=
  proof_bind_retUnitD16 c γ d

/-- A region `s₀` whose exit binds a variable, and then a region: the continuations are equal
at the assertion of the exit. -/
theorem CEqRegD16.seq {A : S.Ty} {P' : CAssnD16 T (A :: Γ)} {P : CAssnD16 T Γ} {φ : Fx}
    {s s' : CTmD16 T Γ l .reg} {s₀ : CTmD16 T Γ (.arr A) .reg} {r r' : CTmD16 T (A :: Γ) l .reg}
    (h₀ : CValidRegD16 (.arr A P' φ) s₀ P)
    (hs : ∀ γ, s.den γ = Tree.bind (s₀.den γ) fun a => r.den (γ, a))
    (hs' : ∀ γ, s'.den γ = Tree.bind (s₀.den γ) fun a => r'.den (γ, a))
    (hr : CEqRegD16 E L.wk r r' P') : CEqRegD16 E L s s' P :=
  CEqRegD16.proof_seq hE hW1 h₀ hs hs' hr

/-- A region `s₀` whose exit binds nothing, and then a region. -/
theorem CEqRegD16.seqU {P' P : CAssnD16 T Γ} {φ : Fx} {s s' : CTmD16 T Γ l .reg}
    {s₀ : CTmD16 T Γ (.arr .unit) .reg} {r r' : CTmD16 T Γ l .reg}
    (h₀ : CValidRegD16 (.arr .unit (P'.wk (A := .unit)) φ) s₀ P)
    (hs : ∀ γ, s.den γ = Tree.bind (s₀.den γ) fun _ => r.den γ)
    (hs' : ∀ γ, s'.den γ = Tree.bind (s₀.den γ) fun _ => r'.den γ)
    (hr : CEqRegD16 E L r r' P') : CEqRegD16 E L s s' P :=
  CEqRegD16.proof_seqU hE hW1 h₀ hs hs' hr

end Rules

end Ref

end SSA
