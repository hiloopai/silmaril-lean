module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqSem.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.EqSem

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqSem.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W}

variable {T : ThrModel I.toInterpretation 𝒩}

/-- The postcondition of the body of a loop grows with the names known. -/
theorem monotone_sumPost {X Y : Type} {Q : Finset 𝔸 → Set (Y × Part 𝔸 W T.Fml)}
    {J : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)} (hQ : Monotone Q) (hJ : Monotone J) :
    Monotone fun D => sumPost (Q D) (J D) :=
  proof_monotone_sumPost hQ hJ

section EqSem

open SC.EqSem

variable (E : EqSem T) {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-- The second of two equal trees is safe. -/
theorem _root_.SSA.Designated.SC.EqSem.safe' {Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)} {D : Finset 𝔸} {c c' : T.Tr X}
    {p : Part 𝔸 W T.Fml} (h : E.Rel Q Sp D c c' p) : I.Mt.SafeDRev T.sem Q Sp D c' p :=
  E.safe (E.symm h)

/-- A weaker postcondition, where the names known have those known at the start: sequencing with
`ret`. -/
theorem _root_.SSA.Designated.SC.EqSem.post {Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)} {D : Finset 𝔸} {c c' : T.Tr X}
    {p : Part 𝔸 W T.Fml} (hQ : Monotone Q) (hQ' : Monotone Q') (hSp : Monotone Sp)
    (hp : supp p ⊆ D) (h : E.Rel Q (fun _ => ∅) D c c' p)
    (hQQ : ∀ D' x p', D ⊆ D' → (x, p') ∈ Q D' → supp p' ⊆ D' ∧ (x, p') ∈ Q' D') :
    E.Rel Q' Sp D c c' p :=
  _root_.SSA.Designated.SC.EqSem.proof_post E hQ hQ' hSp hp h hQQ

/-- Sequencing, for first trees whose postcondition has the names of the part. -/
theorem _root_.SSA.Designated.SC.EqSem.bindN {Q₀ : Set (X × Part 𝔸 W T.Fml)}
    {Q' : Finset 𝔸 → Set (Y × Part 𝔸 W T.Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)} {D sd : Finset 𝔸} {c c' : T.Tr X}
    {d d' : X → T.Tr Y} {p : Part 𝔸 W T.Fml} (hQ' : Monotone Q') (hSp : Monotone Sp)
    (hd : FunSupports (↑sd : Set 𝔸) d) (hd' : FunSupports (↑sd : Set 𝔸) d') (hsd : sd ⊆ D)
    (hp : supp p ⊆ D) (hc : E.Rel (Machine.namesPost Q₀) (fun _ => ∅) D c c' p)
    (hk : ∀ D' x p', D ⊆ D' → supp x ⊆ D' → supp p' ⊆ D' → (x, p') ∈ Q₀ →
      E.Rel Q' Sp D' (d x) (d' x) p') :
    E.Rel Q' Sp D (Tree.bind c d) (Tree.bind c' d') p :=
  _root_.SSA.Designated.SC.EqSem.proof_bindN E hQ' hSp hd hd' hsd hp hc hk

end EqSem

variable {Γ : Ctx S} {ξ : Comp Γ}

section Laws

variable (E : EqSem T) {l k k' : S.LTy} {L : LTyR T.parts Γ l}

/-- The first of two equal trees is safe. -/
theorem _root_.SSA.Designated.SC.RelAt.safeAt {E : EqSem T} {γ : I.env Γ} {D : Finset 𝔸}
    {c c' : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} (h : RelAt E L γ D c c' q) : SafeAt L γ D c q :=
  Machine.SafeDRev.conseq (E.safe h) (fun _ _ hy => hy.1) fun _ => subset_rfl

theorem _root_.SSA.Designated.SC.RelAt.symm {E : EqSem T} {γ : I.env Γ} {D : Finset 𝔸} {c c' : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} (h : RelAt E L γ D c c' q) : RelAt E L γ D c' c q :=
  E.symm h

theorem _root_.SSA.Designated.SC.RelAt.trans {E : EqSem T} {γ : I.env Γ} {D : Finset 𝔸}
    {c c' c'' : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} (h : RelAt E L γ D c c' q) (h' : RelAt E L γ D c' c'' q) :
    RelAt E L γ D c c'' q :=
  _root_.SSA.Designated.SC.RelAt.proof_trans h h'

/-- A weaker postcondition, at the parts whose names are known. -/
theorem _root_.SSA.Designated.SC.RelAt.post {E : EqSem T} {Γ' : Ctx S} {L' : LTyR T.parts Γ' l}
    {γ : I.env Γ} {γ' : I.env Γ'} {D : Finset 𝔸} {c c' : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} {o' : Obs} (hq : supp q.1 ⊆ D) (h : RelAt E L γ D c c' q)
    (hL : ∀ x p', (x, p') ∈ postD L γ q.2 → (x, p') ∈ postD L' γ' o') :
    E.Rel (Machine.namesPost (postD L' γ' o')) (fun _ => ∅) D c c' q.1 :=
  E.post (monotone_namesPost _) (monotone_namesPost _) monotone_const hq h
    fun _ x p' _ hm => ⟨hm.2, hL x p' hm.1, hm.2⟩

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

/-- A safe tree is equal to itself. -/
theorem _root_.SSA.Designated.SC.RelAt.refl {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml}
    (hD : supp γ ⊆ D) (hq : supp q.1 ⊆ D) (h : SafeAt L γ D c q) : RelAt E L γ D c c q :=
  _root_.SSA.Designated.SC.RelAt.proof_refl E hE hW1 hD hq h

omit hE hW1 in
/-- Sequencing.  The continuations are equal from each part of an exit of the first trees, knowing
its names. -/
theorem _root_.SSA.Designated.SC.RelAt.bind {M : LTyR T.parts Γ k} {γ : I.env Γ} {D : Finset 𝔸}
    {c c' : T.Tr (I.lab k)}
    {d d' : I.lab k → T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml}
    (hd : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) d)
    (hd' : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) d') (hD : supp γ ⊆ D)
    (hq : supp q.1 ⊆ D) (hc : RelAt E M γ D c c' q)
    (hk : ∀ (x : I.lab k), ∀ q' ∈ M.at γ x, ∀ D' : Finset 𝔸, supp γ ∪ supp x ⊆ D' →
      supp q'.1 ⊆ D' → RelAt E L γ D' (d x) (d' x) q') :
    RelAt E L γ D (Tree.bind c d) (Tree.bind c' d') q :=
  _root_.SSA.Designated.SC.RelAt.proof_bind E hd hd' hD hq hc hk

omit hE hW1 in
/-- Names that are not names of the trees, of the environment or of the part can be forgotten. -/
theorem _root_.SSA.Designated.SC.RelAt.forget {γ : I.env Γ} {D s : Finset 𝔸} {c c' : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} (hD : supp γ ⊆ D) (hc : Supports (↑D : Set 𝔸) c)
    (hc' : Supports (↑D : Set 𝔸) c') (hq : supp q.1 ⊆ D) (h : RelAt E L γ (D ∪ s) c c' q) :
    RelAt E L γ D c c' q :=
  _root_.SSA.Designated.SC.RelAt.proof_forget E hD hc hc' hq h

omit hE hW1 in
/-- A stronger stoup. -/
theorem _root_.SSA.Designated.SC.RelAt.narrow {L' : LTyR T.parts Γ l} {γ : I.env Γ} {D : Finset 𝔸}
    {c c' : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml} (hq : supp q.1 ⊆ D)
    (h : RelAt E L γ D c c' q) (hL : ∀ e, L.at γ e ⊆ L'.at γ e) : RelAt E L' γ D c c' q :=
  RelAt.post hq h fun x _ ⟨O, hO⟩ => ⟨O, hL x hO⟩

omit hE in
/-- The frame rule. -/
theorem _root_.SSA.Designated.SC.RelAt.frame {γ : I.env Γ} {D : Finset 𝔸} {c c' : T.Tr (I.lab l)}
    {q f qf : LPart 𝔸 W T.Fml} (hqf : supp qf.1 ⊆ D) (h : RelAt E L γ D c c' q)
    {F : CAssn T Γ} (hf : f ∈ F.sat γ) (hj : Join q f qf) :
    RelAt E (L.star F) γ D c c' qf :=
  _root_.SSA.Designated.SC.RelAt.proof_frame E hW1 hqf h hf hj

end Laws

section Rules

variable {E : EqSem T} {l k k' : S.LTy} {L : LTyR T.parts Γ l}

/-! ### Both sides are valid -/

theorem _root_.SSA.Designated.SC.CEqReg.left {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ} (h : CEqReg E L r r' P)
    :
    CValidReg L r P := fun γ q hq D hD hqD => (h γ q hq D hD hqD).safeAt

theorem _root_.SSA.Designated.SC.CEqReg.symm {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ} (h : CEqReg E L r r' P)
    :
    CEqReg E L r' r P := fun γ q hq D hD hqD => (h γ q hq D hD hqD).symm

theorem _root_.SSA.Designated.SC.CEqReg.right {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ} (h : CEqReg E L r r' P)
    :
    CValidReg L r' P := h.symm.left

theorem _root_.SSA.Designated.SC.CEqReg.trans {r r' r'' : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (h : CEqReg E L r r' P)
    (h' : CEqReg E L r' r'' P) : CEqReg E L r r'' P :=
  fun γ q hq D hD hqD => (h γ q hq D hD hqD).trans (h' γ q hq D hD hqD)

theorem _root_.SSA.Designated.SC.CEqLab.left {t t' : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CEqLab E L t t' M) :
    CValidLab L t M := fun γ e q hq D hD hqD => (h γ e q hq D hD hqD).safeAt

theorem _root_.SSA.Designated.SC.CEqLab.symm {t t' : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CEqLab E L t t' M) :
    CEqLab E L t' t M := fun γ e q hq D hD hqD => (h γ e q hq D hD hqD).symm

theorem _root_.SSA.Designated.SC.CEqLab.right {t t' : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CEqLab E L t t' M) : CValidLab L t' M := h.symm.left

theorem _root_.SSA.Designated.SC.CEqLab.trans {t t' t'' : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CEqLab E L t t' M) (h' : CEqLab E L t' t'' M) : CEqLab E L t t'' M :=
  fun γ e q hq D hD hqD => (h γ e q hq D hD hqD).trans (h' γ e q hq D hD hqD)

/-! ### Rules that need no field but `post` -/

/-- conseq -/
theorem _root_.SSA.Designated.SC.CEqReg.conseq {r r' : CTm T Γ ξ l .reg} {P P' : CAssn T Γ}
    (h : CEqReg E L r r' P)
    (hP : P'.Entails P) : CEqReg E L r r' P' := fun γ q hq D hD hqD => h γ q (hP γ hq) D hD hqD

/-- narrow -/
theorem _root_.SSA.Designated.SC.CEqReg.narrow {L' : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}
    (h : CEqReg E L r r' P) (hL : ∀ γ e, L.at γ e ⊆ L'.at γ e) : CEqReg E L' r r' P :=
  fun γ q hq D hD hqD => RelAt.narrow E hqD (h γ q hq D hD hqD) (hL γ)

/-- The rule `∨`. -/
theorem _root_.SSA.Designated.SC.CEqReg.or {r r' : CTm T Γ ξ l .reg} {P P' : CAssn T Γ} (h : CEqReg E L r r' P)
    (h' : CEqReg E L r r' P') : CEqReg E L r r' (P.or P') :=
  fun γ q hq D hD hqD => hq.elim (fun h1 => h γ q h1 D hD hqD) fun h1 => h' γ q h1 D hD hqD

/-- The rule `⊥`. -/
theorem _root_.SSA.Designated.SC.CEqReg.bot {r r' : CTm T Γ ξ l .reg} : CEqReg E L r r' .bot := fun _ _ hq =>
    hq.elim

/-- sub -/
theorem _root_.SSA.Designated.SC.CEqLab.sub {M M' : LTyR T.parts Γ k} {t t' : CTm T Γ ξ l (.lab k)}
    (h : CEqLab E L t t' M) (hM : ∀ γ e, M'.at γ e ⊆ M.at γ e) : CEqLab E L t t' M' :=
  fun γ e q hq D hD hqD => h γ e q (hM γ e hq) D hD hqD

/-- narrow, for a label term -/
theorem _root_.SSA.Designated.SC.CEqLab.narrow {L' : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
    {t t' : CTm T Γ ξ l (.lab k)} (h : CEqLab E L t t' M) (hL : ∀ γ e, L.at γ e ⊆ L'.at γ e) :
    CEqLab E L' t t' M :=
  fun γ e q hq D hD hqD => RelAt.narrow E hqD (h γ e q hq D hD hqD) (hL γ)

/-! ### Congruence for the label formers with no tree of their own -/

theorem _root_.SSA.Designated.SC.CEqLab.fst {M₁ : LTyR T.parts Γ k} {M₂ : LTyR T.parts Γ k'}
    {t t' : CTm T Γ ξ l (.lab (.prod k k'))} (h : CEqLab E L t t' (.prod M₁ M₂)) :
    CEqLab E L (.fst t) (.fst t') M₁ := fun γ e q hq D hD hqD => by
  have e1 : supp (𝔸 := 𝔸) (Sum.inl e : I.lab (.prod k k')) = supp e := supp_inl e
  exact h γ (.inl e) q hq D (by rw [e1]; exact hD) hqD

theorem _root_.SSA.Designated.SC.CEqLab.snd {M₁ : LTyR T.parts Γ k} {M₂ : LTyR T.parts Γ k'}
    {t t' : CTm T Γ ξ l (.lab (.prod k k'))} (h : CEqLab E L t t' (.prod M₁ M₂)) :
    CEqLab E L (.snd t) (.snd t') M₂ := fun γ e q hq D hD hqD => by
  have e1 : supp (𝔸 := 𝔸) (Sum.inr e : I.lab (.prod k k')) = supp e := supp_inr e
  exact h γ (.inr e) q hq D (by rw [e1]; exact hD) hqD

theorem _root_.SSA.Designated.SC.CEqLab.pair {M₁ : LTyR T.parts Γ k} {M₂ : LTyR T.parts Γ k'}
    {t t' : CTm T Γ ξ l (.lab k)} {s s' : CTm T Γ ξ l (.lab k')} (ht : CEqLab E L t t' M₁)
    (hs : CEqLab E L s s' M₂) : CEqLab E L (.pair t s) (.pair t' s') (.prod M₁ M₂) :=
  _root_.SSA.Designated.SC.CEqLab.proof_pair ht hs

/-- cong-λ -/
theorem _root_.SSA.Designated.SC.CEqLab.lam {A : S.Ty} {P : CAssn T (A :: Γ)}
    {r r' : CTm T (A :: Γ) ξ.c l .reg} (φ : Fx)
    (h : CEqReg E L.wk r r' P) : CEqLab E L (.lam r) (.lam r') (.arr A P φ) :=
  _root_.SSA.Designated.SC.CEqLab.proof_lam φ h

/-- cong-jump -/
theorem _root_.SSA.Designated.SC.CEqReg.app {A : S.Ty} {P : CAssn T (A :: Γ)} {φ : Fx}
    {t t' : CTm T Γ ξ l (.lab (.arr A))} (h : CEqLab E L t t' (.arr A P φ))
    (v : Tm S .pure ξ.ctx A) : CEqReg E L (.app t v) (.app t' v) (P.subst v.lg) :=
  _root_.SSA.Designated.SC.CEqReg.proof_app h v

/-- cong-let -/
theorem _root_.SSA.Designated.SC.CEqReg.let_ {A : S.Ty} {P : CAssn T Γ} {v : Tm S .pure ξ.ctx A}
    {r r' : CTm T (A :: Γ) ξ.c l .reg} (h : CEqReg E L.wk r r' (P.wk.and (Assn.eqTop v.lg))) :
    CEqReg E L (.let_ v r) (.let_ v r') P :=
  _root_.SSA.Designated.SC.CEqReg.proof_let_ h

/-- cong-let-pair -/
theorem _root_.SSA.Designated.SC.CEqReg.letpair {A B : S.Ty} {P : CAssn T Γ} {v : Tm S .pure ξ.ctx (.prod A B)}
    {r r' : CTm T (B :: A :: Γ) ξ.c.c l .reg}
    (h : CEqReg E L.wk.wk r r' (P.wk.wk.and (Assn.pairTop v.lg))) :
    CEqReg E L (.letpair v r) (.letpair v r') P :=
  _root_.SSA.Designated.SC.CEqReg.proof_letpair h

/-- cong-case -/
theorem _root_.SSA.Designated.SC.CEqReg.case {A B : S.Ty} {P : CAssn T Γ} {v : Tm S .pure ξ.ctx (.sum A B)}
    {r₁ r₁' : CTm T (A :: Γ) ξ.c l .reg} {r₂ r₂' : CTm T (B :: Γ) ξ.c l .reg}
    (h₁ : CEqReg E L.wk r₁ r₁' (P.wk.and (Assn.inlTop v.lg)))
    (h₂ : CEqReg E L.wk r₂ r₂' (P.wk.and (Assn.inrTop v.lg))) :
    CEqReg E L (.case v r₁ r₂) (.case v r₁' r₂') P :=
  _root_.SSA.Designated.SC.CEqReg.proof_case h₁ h₂

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

/-! ### Reflexivity, and two terms with the same trees -/

/-- refl -/
theorem _root_.SSA.Designated.SC.CEqReg.refl {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} (h : CValidReg L r P) :
    CEqReg E L r r P := fun γ q hq D hD hqD => RelAt.refl E hE hW1 hD hqD (h γ q hq D hD hqD)

/-- Two regions with the same tree at each environment at which `P` has a part are equal at
`P`, if one is valid. -/
theorem _root_.SSA.Designated.SC.CEqReg.of_eq {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ} (h : CValidReg L r P)
    (he : ∀ γ, (P.sat γ).Nonempty → r.den γ = r'.den γ) : CEqReg E L r r' P :=
  fun γ q hq D hD hqD => by
    rw [← he γ ⟨q, hq⟩]
    exact CEqReg.refl hE hW1 h γ q hq D hD hqD

/-- refl, for a label term -/
theorem _root_.SSA.Designated.SC.CEqLab.refl {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CValidLab L t M) :
    CEqLab E L t t M := fun γ e q hq D hD hqD =>
  RelAt.refl E hE hW1 (Finset.subset_union_left.trans hD) hqD (h γ e q hq D hD hqD)

/-- Two label terms with the same trees are equal, if one is valid. -/
theorem _root_.SSA.Designated.SC.CEqLab.of_eq {t t' : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CValidLab L t M)
    (he : ∀ γ, t.den γ = t'.den γ) : CEqLab E L t t' M := fun γ e q hq D hD hqD => by
  rw [← he γ]
  exact CEqLab.refl hE hW1 h γ e q hq D hD hqD

/-! ### Frame and `∃` -/

omit hE in
/-- frame -/
theorem _root_.SSA.Designated.SC.CEqReg.frame {P : CAssn T Γ} {r r' : CTm T Γ ξ l .reg} (h : CEqReg E L r r' P)
    (F : CAssn T Γ) : CEqReg E (L.star F) r r' (P.star F) := fun γ q hq D hD hqD => by
  obtain ⟨q₁, f, hq₁, hf, hj⟩ := hq
  exact RelAt.frame E hW1 hqD (h γ q₁ hq₁ D hD ((supp_left_of_join hW1 hj).trans hqD)) hf hj

omit hE in
/-- frame, for a label term -/
theorem _root_.SSA.Designated.SC.CEqLab.frame {M : LTyR T.parts Γ k} {t t' : CTm T Γ ξ l (.lab k)}
    (h : CEqLab E L t t' M) (F : CAssn T Γ) : CEqLab E (L.star F) t t' (M.star F) :=
  _root_.SSA.Designated.SC.CEqLab.proof_frame hW1 h F

omit hE hW1 in
/-- The rule `∃` for regions. -/
theorem _root_.SSA.Designated.SC.CEqReg.ex {A : S.Ty} {r r' : CTm T Γ ξ l .reg} {P : CAssn T (A :: Γ)}
    (h : CEqReg E L.wk r.wkG r'.wkG P) : CEqReg E L r r' P.ex :=
  _root_.SSA.Designated.SC.CEqReg.proof_ex h

/-! ### Congruence for `stoup-let` and `fix` -/

omit hE hW1 in
/-- cong-stoup-let, for a label term -/
theorem _root_.SSA.Designated.SC.CEqLab.slet {M : LTyR T.parts Γ k} {K : LTyR T.parts Γ k'}
    {t t' : CTm T Γ ξ l (.lab k)}
    {s s' : CTm T Γ ξ k (.lab k')} (ht : CEqLab E L t t' M) (hs : CEqLab E M s s' K) :
    CEqLab E L (.slet t s) (.slet t' s') K := fun γ e q hq D hD hqD =>
  RelAt.bind E (t.funSupports_den γ) (t'.funSupports_den γ) (Finset.subset_union_left.trans hD)
    hqD (hs γ e q hq D hD hqD) fun x q' hq' D' hD' hqD' => ht γ x q' hq' D' hD' hqD'

omit hE hW1 in
/-- cong-stoup-let, for a region -/
theorem _root_.SSA.Designated.SC.CEqReg.slet {M : LTyR T.parts Γ k} {P : CAssn T Γ}
    {t t' : CTm T Γ ξ l (.lab k)}
    {r r' : CTm T Γ ξ k .reg} (ht : CEqLab E L t t' M) (hr : CEqReg E M r r' P) :
    CEqReg E L (.slet t r) (.slet t' r') P := fun γ q hq D hD hqD =>
  RelAt.bind E (t.funSupports_den γ) (t'.funSupports_den γ) hD hqD (hr γ q hq D hD hqD)
    fun x q' hq' D' hD' hqD' => ht γ x q' hq' D' hD' hqD'

omit hE hW1 in
/-- cong-fix: the bodies are equal at `M` assuming `M`. -/
theorem _root_.SSA.Designated.SC.CEqLab.fix {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ k'}
    {s s' : CTm T Γ ξ l (.lab k)}
    {t t' : CTm T Γ ξ (.prod k k') (.lab k')} (hs : CEqLab E L s s' K)
    (ht : CEqLab E (.prod K M) t t' M) : CEqLab E L (.fix s t) (.fix s' t') M :=
  _root_.SSA.Designated.SC.CEqLab.proof_fix hs ht

/-- `fix-unique`: a loop with a variant is the only solution of its unfolding equation.  By
induction on the variant: `u` is its unfolding, the unfolding of the loop is the loop, and the two
unfoldings run the body and then `s`, or `u` and the loop at a smaller variant. -/
theorem _root_.SSA.Designated.SC.CEqLab.fixUnique {O : S.Ty} {K : LTyR T.parts Γ k}
    {M : LTyR T.parts (O :: Γ) k'}
    {s : CTm T Γ ξ l (.lab k)} {t : CTm T Γ ξ (.prod k k') (.lab k')} {u : CTm T Γ ξ l (.lab k')}
    (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) (hwf : WellFounded ρ)
    (hs : CValidLab L s K) (ht : CValidLab (.prod K.wk (M.lower ρ hρ)) t.wkG M)
    (hu : CEqLab E L u (t.ssubst (.pair s u)) M.ex) : CEqLab E L u (.fix s t) M.ex :=
  _root_.SSA.Designated.SC.CEqLab.proof_fixUnique hE hW1 ρ hρ hwf hs ht hu

omit hE hW1 in
theorem CTm.den_retVar {A : S.Ty} (δ : I.env (A :: Γ)) :
    (CTm.retVar T Γ ξ A).den δ = Tree.ret δ.2 :=
  CTm.proof_den_retVar δ

omit hE hW1 in
/-- It has the type that the stoup asks for. -/
theorem _root_.SSA.Designated.SC.CValidReg.retVar {A : S.Ty} (P' : CAssn T (A :: Γ)) (φ : Fx) :
    CValidReg (LTyR.arr A P' φ).wk (CTm.retVar T Γ ξ A) P' :=
  _root_.SSA.Designated.SC.CValidReg.proof_retVar P' φ

omit hE hW1 in
/-- The tree that returns a value to the stoup, at a part of the assertion of the value. -/
theorem safeAt_ret {A : S.Ty} (P' : CAssn T (A :: Γ)) (φ : Fx) (γ : I.env Γ) (x : I.ty A)
    {q : LPart 𝔸 W T.Fml} (hq : q ∈ P'.sat (γ, x)) {D : Finset 𝔸}
    (hD : supp ((γ, x) : I.env (A :: Γ)) ⊆ D) (hqD : supp q.1 ⊆ D) :
    SafeAt (LTyR.arr A P' φ).wk ((γ, x) : I.env (A :: Γ)) D (Tree.ret x) q := by
  have h := CValidReg.retVar (ξ := Comp.all9BA Γ) P' φ (γ, x) q hq D hD hqD
  rwa [CTm.den_retVar] at h

omit hE hW1 in
/-- It has the type that the stoup asks for. -/
theorem _root_.SSA.Designated.SC.CValidReg.retUnit (P' : CAssn T Γ) (φ : Fx) :
    CValidReg (LTyR.arr .unit (P'.wk (A := .unit)) φ) (CTm.retUnit T Γ ξ) P' :=
  _root_.SSA.Designated.SC.CValidReg.proof_retUnit P' φ

omit hE hW1 in
/-- A node that returns the newest variable, and then a continuation. -/
theorem bind_retVar {X Y : Type} {A : S.Ty} (c : T.Tr X) (j : X → I.ty A) (γ : I.env Γ)
    (d : I.ty A → T.Tr Y) :
    Tree.bind (Tree.bind c fun x => (CTm.retVar T Γ ξ A).den (γ, j x)) d =
      Tree.bind c fun x => d (j x) :=
  proof_bind_retVar c j γ d

omit hE hW1 in
/-- A node that returns `()`, and then a continuation. -/
theorem bind_retUnit {X Y : Type} (c : T.Tr X) (γ : I.env Γ) (d : T.Tr Y) :
    Tree.bind (Tree.bind c fun _ => (CTm.retUnit T Γ ξ).den γ) (fun _ => d) =
      Tree.bind c fun _ => d :=
  proof_bind_retUnit c γ d

/-- A family of trees `c₀` whose exit binds a variable, and then a region: the continuations are
equal at the assertion of the exit.  The variable may be a ghost variable of the two regions: the
trees need not be the meaning of a region. -/
theorem _root_.SSA.Designated.SC.CEqReg.seqT {A : S.Ty} {P' : CAssn T (A :: Γ)} {P : CAssn T Γ} {φ : Fx}
    {s s' : CTm T Γ ξ l .reg} {c₀ : I.env Γ → T.Tr (I.ty A)} {ξ' : Comp (A :: Γ)}
    {r r' : CTm T (A :: Γ) ξ' l .reg}
    (h₀ : ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
      SafeAt (.arr A P' φ) γ D (c₀ γ) q)
    (hs : ∀ γ, s.den γ = Tree.bind (c₀ γ) fun a => r.den (γ, a))
    (hs' : ∀ γ, s'.den γ = Tree.bind (c₀ γ) fun a => r'.den (γ, a))
    (hr : CEqReg E L.wk r r' P') : CEqReg E L s s' P :=
  _root_.SSA.Designated.SC.CEqReg.proof_seqT hE hW1 h₀ hs hs' hr

/-- A region `s₀` whose exit binds a variable, and then a region: the continuations are equal
at the assertion of the exit. -/
theorem _root_.SSA.Designated.SC.CEqReg.seq {A : S.Ty} {P' : CAssn T (A :: Γ)} {P : CAssn T Γ} {φ : Fx}
    {s s' : CTm T Γ ξ l .reg} {s₀ : CTm T Γ ξ (.arr A) .reg} {r r' : CTm T (A :: Γ) ξ.c l .reg}
    (h₀ : CValidReg (.arr A P' φ) s₀ P)
    (hs : ∀ γ, s.den γ = Tree.bind (s₀.den γ) fun a => r.den (γ, a))
    (hs' : ∀ γ, s'.den γ = Tree.bind (s₀.den γ) fun a => r'.den (γ, a))
    (hr : CEqReg E L.wk r r' P') : CEqReg E L s s' P :=
  CEqReg.seqT hE hW1 h₀ hs hs' hr

/-- A region `s₀` whose exit binds nothing, and then a region. -/
theorem _root_.SSA.Designated.SC.CEqReg.seqU {P' P : CAssn T Γ} {φ : Fx} {s s' : CTm T Γ ξ l .reg}
    {s₀ : CTm T Γ ξ (.arr .unit) .reg} {r r' : CTm T Γ ξ l .reg}
    (h₀ : CValidReg (.arr .unit (P'.wk (A := .unit)) φ) s₀ P)
    (hs : ∀ γ, s.den γ = Tree.bind (s₀.den γ) fun _ => r.den γ)
    (hs' : ∀ γ, s'.den γ = Tree.bind (s₀.den γ) fun _ => r'.den γ)
    (hr : CEqReg E L r r' P') : CEqReg E L s s' P :=
  _root_.SSA.Designated.SC.CEqReg.proof_seqU hE hW1 h₀ hs hs' hr

end Rules

end Ref

end SSA.Designated
