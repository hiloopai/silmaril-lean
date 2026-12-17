module

public import Silmaril.SSA.RunCong.EqSemRunsRules.Defs
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.SafetyRuns.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolValidNames.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolValidSeq.Thms
public import Silmaril.SSA.RunCong.Interface.Defs
import Silmaril.Proofs.SSA.RunCong.EqSemRunsRules.Rules

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqSemRunsRules.lean
   Revision dd6c851bb38845ae472ca052188a7c475d60ca92.
   See docs/ssa/ssa-v2/comparisons/eqsem-runs-rules.md. -/

@[expose] public section
namespace SSA.Designated.Ref
open _root_.SSA.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W}

variable {T : ThrModel I.toInterpretation 𝒩}

section EqSemRuns

variable (E : EqSemRuns T) {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-- A weaker postcondition, where the names known have those known at the start: sequencing with
`ret`. -/
theorem _root_.SSA.SC.EqSemRuns.post {Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)} {D : Finset 𝔸} {c c' : T.Tr X}
    {p : Part 𝔸 W T.Fml} (hQ : Monotone Q) (hQ' : Monotone Q') (hSp : Monotone Sp)
    (hp : supp p ⊆ D) (h : E.Rel Q (fun _ => ∅) D c c' p)
    (hQQ : ∀ D' x p', D ⊆ D' → (x, p') ∈ Q D' → supp p' ⊆ D' ∧ (x, p') ∈ Q' D') :
    E.Rel Q' Sp D c c' p :=
  RuleProofs.EqSemRuns.post E hQ hQ' hSp hp h hQQ

/-- Sequencing, for first trees whose postcondition has the names of the part. -/
theorem _root_.SSA.SC.EqSemRuns.bindN {Q₀ : Set (X × Part 𝔸 W T.Fml)}
    {Q' : Finset 𝔸 → Set (Y × Part 𝔸 W T.Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)} {D sd : Finset 𝔸} {c c' : T.Tr X}
    {d d' : X → T.Tr Y} {p : Part 𝔸 W T.Fml} (hQ' : Monotone Q') (hSp : Monotone Sp)
    (hd : FunSupports (↑sd : Set 𝔸) d) (hd' : FunSupports (↑sd : Set 𝔸) d') (hsd : sd ⊆ D)
    (hp : supp p ⊆ D) (hc : E.Rel (Machine.namesPost Q₀) (fun _ => ∅) D c c' p)
    (hk : ∀ D' x p', D ⊆ D' → supp x ⊆ D' → supp p' ⊆ D' → (x, p') ∈ Q₀ →
      E.Rel Q' Sp D' (d x) (d' x) p') :
    E.Rel Q' Sp D (Tree.bind c d) (Tree.bind c' d') p :=
  RuleProofs.EqSemRuns.bindN E hQ' hSp hd hd' hsd hp hc hk

end EqSemRuns

variable {Γ : Ctx S} {ξ : Comp Γ}

section Laws

variable (E : EqSemRuns T) {l k k' : S.LTy} {L : LTyR T.parts Γ l}

/-- The first of two equal trees is safe. -/
theorem _root_.SSA.SC.RelAtRuns.validAt {E : EqSemRuns T} {γ : I.env Γ} {D : Finset 𝔸}
    {c c' : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} (h : RelAtRuns E L γ D c c' q) : ValidAtRuns L γ D c q :=
  Pool.ValidRuns.conseq (E.safe h) (fun _ _ hy => hy.1) fun _ => subset_rfl

theorem _root_.SSA.SC.RelAtRuns.symm {E : EqSemRuns T} {γ : I.env Γ} {D : Finset 𝔸} {c c' : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} (h : RelAtRuns E L γ D c c' q) : RelAtRuns E L γ D c' c q :=
  E.symm h

theorem _root_.SSA.SC.RelAtRuns.trans {E : EqSemRuns T} {γ : I.env Γ} {D : Finset 𝔸}
    {c c' c'' : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} (h : RelAtRuns E L γ D c c' q) (h' : RelAtRuns E L γ D c' c'' q) :
    RelAtRuns E L γ D c c'' q :=
  RuleProofs.RelAtRuns.trans h h'

/-- A weaker postcondition, at the parts whose names are known. -/
theorem _root_.SSA.SC.RelAtRuns.post {E : EqSemRuns T} {Γ' : Ctx S} {L' : LTyR T.parts Γ' l}
    {γ : I.env Γ} {γ' : I.env Γ'} {D : Finset 𝔸} {c c' : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} {o' : Obs} (hq : supp q.1 ⊆ D) (h : RelAtRuns E L γ D c c' q)
    (hL : ∀ x p', (x, p') ∈ postD L γ q.2 → (x, p') ∈ postD L' γ' o') :
    E.Rel (Machine.namesPost (postD L' γ' o')) (fun _ => ∅) D c c' q.1 :=
  E.post (monotone_namesPost _) (monotone_namesPost _) monotone_const hq h
    fun _ x p' _ hm => ⟨hm.2, hL x p' hm.1, hm.2⟩

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
include hE hW1

omit hE in
/-- A safe tree is equal to itself. -/
theorem _root_.SSA.SC.RelAtRuns.refl {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml}
    (hq : supp q.1 ⊆ D) (h : ValidAtRuns L γ D c q) : RelAtRuns E L γ D c c q :=
  RuleProofs.RelAtRuns.refl E hW1 hq h

omit hE hW1 in
/-- Sequencing.  The continuations are equal from each part of an exit of the first trees, knowing
its names. -/
theorem _root_.SSA.SC.RelAtRuns.bind {M : LTyR T.parts Γ k} {γ : I.env Γ} {D : Finset 𝔸}
    {c c' : T.Tr (I.lab k)}
    {d d' : I.lab k → T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml}
    (hd : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) d)
    (hd' : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) d') (hD : supp γ ⊆ D)
    (hq : supp q.1 ⊆ D) (hc : RelAtRuns E M γ D c c' q)
    (hk : ∀ (x : I.lab k), ∀ q' ∈ M.at γ x, ∀ D' : Finset 𝔸, supp γ ∪ supp x ⊆ D' →
      supp q'.1 ⊆ D' → RelAtRuns E L γ D' (d x) (d' x) q') :
    RelAtRuns E L γ D (Tree.bind c d) (Tree.bind c' d') q :=
  RuleProofs.RelAtRuns.bind E hd hd' hD hq hc hk

omit hE hW1 in
/-- Names that are not names of the trees, of the environment or of the part can be forgotten. -/
theorem _root_.SSA.SC.RelAtRuns.forget {γ : I.env Γ} {D s : Finset 𝔸} {c c' : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} (hD : supp γ ⊆ D) (hc : Supports (↑D : Set 𝔸) c)
    (hc' : Supports (↑D : Set 𝔸) c') (hq : supp q.1 ⊆ D) (h : RelAtRuns E L γ (D ∪ s) c c' q) :
    RelAtRuns E L γ D c c' q :=
  RuleProofs.RelAtRuns.forget E hD hc hc' hq h

omit hE hW1 in
/-- A stronger stoup. -/
theorem _root_.SSA.SC.RelAtRuns.narrow {L' : LTyR T.parts Γ l} {γ : I.env Γ} {D : Finset 𝔸}
    {c c' : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml} (hq : supp q.1 ⊆ D)
    (h : RelAtRuns E L γ D c c' q) (hL : ∀ e, L.at γ e ⊆ L'.at γ e) : RelAtRuns E L' γ D c c' q :=
  _root_.SSA.SC.RelAtRuns.post hq h fun x _ ⟨O, hO⟩ => ⟨O, hL x hO⟩

omit hE in
/-- The frame rule. -/
theorem _root_.SSA.SC.RelAtRuns.frame {γ : I.env Γ} {D : Finset 𝔸} {c c' : T.Tr (I.lab l)}
    {q f qf : LPart 𝔸 W T.Fml} (hqf : supp qf.1 ⊆ D) (h : RelAtRuns E L γ D c c' q)
    {F : CAssn T Γ} (hf : f ∈ F.sat γ) (hj : Join q f qf) :
    RelAtRuns E (L.star F) γ D c c' qf :=
  RuleProofs.RelAtRuns.frame E hW1 hqf h hf hj

end Laws

section Rules

variable {E : EqSemRuns T} {l k k' : S.LTy} {L : LTyR T.parts Γ l}

/-! ### Both sides are valid -/

theorem _root_.SSA.SC.CEqRegRuns.left {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ} (h : CEqRegRuns E L r r' P)
    :
    (scRuns T).ValidReg L r P := fun γ q hq D hD hqD => (h γ q hq D hD hqD).validAt

theorem _root_.SSA.SC.CEqRegRuns.symm {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ} (h : CEqRegRuns E L r r' P)
    :
    CEqRegRuns E L r' r P := fun γ q hq D hD hqD => (h γ q hq D hD hqD).symm

theorem _root_.SSA.SC.CEqRegRuns.right {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ} (h : CEqRegRuns E L r r' P)
    :
    (scRuns T).ValidReg L r' P := h.symm.left

theorem _root_.SSA.SC.CEqRegRuns.trans {r r' r'' : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (h : CEqRegRuns E L r r' P)
    (h' : CEqRegRuns E L r' r'' P) : CEqRegRuns E L r r'' P :=
  fun γ q hq D hD hqD => (h γ q hq D hD hqD).trans (h' γ q hq D hD hqD)

theorem _root_.SSA.SC.CEqLabRuns.left {t t' : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CEqLabRuns E L t t' M) :
    (scRuns T).ValidLab L t M := fun γ e q hq D hD hqD => (h γ e q hq D hD hqD).validAt

theorem _root_.SSA.SC.CEqLabRuns.symm {t t' : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CEqLabRuns E L t t' M) :
    CEqLabRuns E L t' t M := fun γ e q hq D hD hqD => (h γ e q hq D hD hqD).symm

theorem _root_.SSA.SC.CEqLabRuns.right {t t' : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CEqLabRuns E L t t' M) : (scRuns T).ValidLab L t' M := h.symm.left

theorem _root_.SSA.SC.CEqLabRuns.trans {t t' t'' : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CEqLabRuns E L t t' M) (h' : CEqLabRuns E L t' t'' M) : CEqLabRuns E L t t'' M :=
  fun γ e q hq D hD hqD => (h γ e q hq D hD hqD).trans (h' γ e q hq D hD hqD)

/-! ### Rules that need no field but `post` -/

/-- conseq -/
theorem _root_.SSA.SC.CEqRegRuns.conseq {r r' : CTm T Γ ξ l .reg} {P P' : CAssn T Γ}
    (h : CEqRegRuns E L r r' P)
    (hP : P'.Entails P) : CEqRegRuns E L r r' P' := fun γ q hq D hD hqD => h γ q (hP γ hq) D hD hqD

/-- narrow -/
theorem _root_.SSA.SC.CEqRegRuns.narrow {L' : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}
    (h : CEqRegRuns E L r r' P) (hL : ∀ γ e, L.at γ e ⊆ L'.at γ e) : CEqRegRuns E L' r r' P :=
  fun γ q hq D hD hqD => _root_.SSA.SC.RelAtRuns.narrow E hqD (h γ q hq D hD hqD) (hL γ)

/-- The rule `∨`. -/
theorem _root_.SSA.SC.CEqRegRuns.or {r r' : CTm T Γ ξ l .reg} {P P' : CAssn T Γ} (h : CEqRegRuns E L r r' P)
    (h' : CEqRegRuns E L r r' P') : CEqRegRuns E L r r' (P.or P') :=
  fun γ q hq D hD hqD => hq.elim (fun h1 => h γ q h1 D hD hqD) fun h1 => h' γ q h1 D hD hqD

/-- The rule `⊥`. -/
theorem _root_.SSA.SC.CEqRegRuns.bot {r r' : CTm T Γ ξ l .reg} : CEqRegRuns E L r r' .bot := fun _ _ hq =>
    hq.elim

/-- sub -/
theorem _root_.SSA.SC.CEqLabRuns.sub {M M' : LTyR T.parts Γ k} {t t' : CTm T Γ ξ l (.lab k)}
    (h : CEqLabRuns E L t t' M) (hM : ∀ γ e, M'.at γ e ⊆ M.at γ e) : CEqLabRuns E L t t' M' :=
  fun γ e q hq D hD hqD => h γ e q (hM γ e hq) D hD hqD

/-- narrow, for a label term -/
theorem _root_.SSA.SC.CEqLabRuns.narrow {L' : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
    {t t' : CTm T Γ ξ l (.lab k)} (h : CEqLabRuns E L t t' M) (hL : ∀ γ e, L.at γ e ⊆ L'.at γ e) :
    CEqLabRuns E L' t t' M :=
  fun γ e q hq D hD hqD => _root_.SSA.SC.RelAtRuns.narrow E hqD (h γ e q hq D hD hqD) (hL γ)

/-! ### Congruence for the label formers with no tree of their own -/

theorem _root_.SSA.SC.CEqLabRuns.fst {M₁ : LTyR T.parts Γ k} {M₂ : LTyR T.parts Γ k'}
    {t t' : CTm T Γ ξ l (.lab (.prod k k'))} (h : CEqLabRuns E L t t' (.prod M₁ M₂)) :
    CEqLabRuns E L (.fst t) (.fst t') M₁ := fun γ e q hq D hD hqD => by
  have e1 : supp (𝔸 := 𝔸) (Sum.inl e : I.lab (.prod k k')) = supp e := supp_inl e
  exact h γ (.inl e) q hq D (by rw [e1]; exact hD) hqD

theorem _root_.SSA.SC.CEqLabRuns.snd {M₁ : LTyR T.parts Γ k} {M₂ : LTyR T.parts Γ k'}
    {t t' : CTm T Γ ξ l (.lab (.prod k k'))} (h : CEqLabRuns E L t t' (.prod M₁ M₂)) :
    CEqLabRuns E L (.snd t) (.snd t') M₂ := fun γ e q hq D hD hqD => by
  have e1 : supp (𝔸 := 𝔸) (Sum.inr e : I.lab (.prod k k')) = supp e := supp_inr e
  exact h γ (.inr e) q hq D (by rw [e1]; exact hD) hqD

theorem _root_.SSA.SC.CEqLabRuns.pair {M₁ : LTyR T.parts Γ k} {M₂ : LTyR T.parts Γ k'}
    {t t' : CTm T Γ ξ l (.lab k)} {s s' : CTm T Γ ξ l (.lab k')} (ht : CEqLabRuns E L t t' M₁)
    (hs : CEqLabRuns E L s s' M₂) : CEqLabRuns E L (.pair t s) (.pair t' s') (.prod M₁ M₂) :=
  RuleProofs.CEqLabRuns.pair ht hs

/-- cong-λ -/
theorem _root_.SSA.SC.CEqLabRuns.lam {A : S.Ty} {P : CAssn T (A :: Γ)}
    {r r' : CTm T (A :: Γ) ξ.c l .reg} (φ : Fx)
    (h : CEqRegRuns E L.wk r r' P) : CEqLabRuns E L (.lam r) (.lam r') (.arr A P φ) :=
  RuleProofs.CEqLabRuns.lam φ h

/-- cong-jump -/
theorem _root_.SSA.SC.CEqRegRuns.app {A : S.Ty} {P : CAssn T (A :: Γ)} {φ : Fx}
    {t t' : CTm T Γ ξ l (.lab (.arr A))} (h : CEqLabRuns E L t t' (.arr A P φ))
    (v : Tm S .pure ξ.ctx A) : CEqRegRuns E L (.app t v) (.app t' v) (P.subst v.lg) :=
  RuleProofs.CEqRegRuns.app h v

/-- cong-let -/
theorem _root_.SSA.SC.CEqRegRuns.let_ {A : S.Ty} {P : CAssn T Γ} {v : Tm S .pure ξ.ctx A}
    {r r' : CTm T (A :: Γ) ξ.c l .reg} (h : CEqRegRuns E L.wk r r' (P.wk.and (Assn.eqTop v.lg))) :
    CEqRegRuns E L (.let_ v r) (.let_ v r') P :=
  RuleProofs.CEqRegRuns.let_ h

/-- cong-let-pair -/
theorem _root_.SSA.SC.CEqRegRuns.letpair {A B : S.Ty} {P : CAssn T Γ} {v : Tm S .pure ξ.ctx (.prod A B)}
    {r r' : CTm T (B :: A :: Γ) ξ.c.c l .reg}
    (h : CEqRegRuns E L.wk.wk r r' (P.wk.wk.and (Assn.pairTop v.lg))) :
    CEqRegRuns E L (.letpair v r) (.letpair v r') P :=
  RuleProofs.CEqRegRuns.letpair h

/-- cong-case -/
theorem _root_.SSA.SC.CEqRegRuns.case {A B : S.Ty} {P : CAssn T Γ} {v : Tm S .pure ξ.ctx (.sum A B)}
    {r₁ r₁' : CTm T (A :: Γ) ξ.c l .reg} {r₂ r₂' : CTm T (B :: Γ) ξ.c l .reg}
    (h₁ : CEqRegRuns E L.wk r₁ r₁' (P.wk.and (Assn.inlTop v.lg)))
    (h₂ : CEqRegRuns E L.wk r₂ r₂' (P.wk.and (Assn.inrTop v.lg))) :
    CEqRegRuns E L (.case v r₁ r₂) (.case v r₁' r₂') P :=
  RuleProofs.CEqRegRuns.case h₁ h₂

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
include hE hW1

/-! ### Reflexivity, and two terms with the same trees -/

omit hE in
/-- refl -/
theorem _root_.SSA.SC.CEqRegRuns.refl {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} (h : (scRuns T).ValidReg L r P) :
    CEqRegRuns E L r r P := fun γ q hq D hD hqD => _root_.SSA.SC.RelAtRuns.refl E hW1 hqD (h γ q hq D hD hqD)

omit hE in
/-- Two regions with the same tree at each environment at which `P` has a part are equal at
`P`, if one is valid. -/
theorem _root_.SSA.SC.CEqRegRuns.of_eq {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ} (h : (scRuns T).ValidReg L r P)
    (he : ∀ γ, (P.sat γ).Nonempty → r.den γ = r'.den γ) : CEqRegRuns E L r r' P :=
  fun γ q hq D hD hqD => by
    rw [← he γ ⟨q, hq⟩]
    exact _root_.SSA.SC.CEqRegRuns.refl hW1 h γ q hq D hD hqD

omit hE in
/-- refl, for a label term -/
theorem _root_.SSA.SC.CEqLabRuns.refl {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : (scRuns T).ValidLab L t M) :
    CEqLabRuns E L t t M := fun γ e q hq D hD hqD =>
  _root_.SSA.SC.RelAtRuns.refl E hW1 hqD (h γ e q hq D hD hqD)

omit hE in
/-- Two label terms with the same trees are equal, if one is valid. -/
theorem _root_.SSA.SC.CEqLabRuns.of_eq {t t' : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : (scRuns T).ValidLab L t M)
    (he : ∀ γ, t.den γ = t'.den γ) : CEqLabRuns E L t t' M := fun γ e q hq D hD hqD => by
  rw [← he γ]
  exact _root_.SSA.SC.CEqLabRuns.refl hW1 h γ e q hq D hD hqD

/-! ### Frame and `∃` -/

omit hE in
/-- frame -/
theorem _root_.SSA.SC.CEqRegRuns.frame {P : CAssn T Γ} {r r' : CTm T Γ ξ l .reg} (h : CEqRegRuns E L r r' P)
    (F : CAssn T Γ) : CEqRegRuns E (L.star F) r r' (P.star F) := fun γ q hq D hD hqD => by
  obtain ⟨q₁, f, hq₁, hf, hj⟩ := hq
  exact _root_.SSA.SC.RelAtRuns.frame E hW1 hqD (h γ q₁ hq₁ D hD ((supp_left_of_join hW1 hj).trans hqD)) hf hj

omit hE in
/-- frame, for a label term -/
theorem _root_.SSA.SC.CEqLabRuns.frame {M : LTyR T.parts Γ k} {t t' : CTm T Γ ξ l (.lab k)}
    (h : CEqLabRuns E L t t' M) (F : CAssn T Γ) : CEqLabRuns E (L.star F) t t' (M.star F) :=
  RuleProofs.CEqLabRuns.frame hW1 h F

omit hE hW1 in
/-- The rule `∃` for regions. -/
theorem _root_.SSA.SC.CEqRegRuns.ex {A : S.Ty} {r r' : CTm T Γ ξ l .reg} {P : CAssn T (A :: Γ)}
    (h : CEqRegRuns E L.wk r.wkG r'.wkG P) : CEqRegRuns E L r r' P.ex :=
  RuleProofs.CEqRegRuns.ex h

/-! ### Congruence for `stoup-let` and `fix` -/

omit hE hW1 in
/-- cong-stoup-let, for a label term -/
theorem _root_.SSA.SC.CEqLabRuns.slet {M : LTyR T.parts Γ k} {K : LTyR T.parts Γ k'}
    {t t' : CTm T Γ ξ l (.lab k)}
    {s s' : CTm T Γ ξ k (.lab k')} (ht : CEqLabRuns E L t t' M) (hs : CEqLabRuns E M s s' K) :
    CEqLabRuns E L (.slet t s) (.slet t' s') K := fun γ e q hq D hD hqD =>
  _root_.SSA.SC.RelAtRuns.bind E (t.funSupports_den γ) (t'.funSupports_den γ) (Finset.subset_union_left.trans hD)
    hqD (hs γ e q hq D hD hqD) fun x q' hq' D' hD' hqD' => ht γ x q' hq' D' hD' hqD'

omit hE hW1 in
/-- cong-stoup-let, for a region -/
theorem _root_.SSA.SC.CEqRegRuns.slet {M : LTyR T.parts Γ k} {P : CAssn T Γ}
    {t t' : CTm T Γ ξ l (.lab k)}
    {r r' : CTm T Γ ξ k .reg} (ht : CEqLabRuns E L t t' M) (hr : CEqRegRuns E M r r' P) :
    CEqRegRuns E L (.slet t r) (.slet t' r') P := fun γ q hq D hD hqD =>
  _root_.SSA.SC.RelAtRuns.bind E (t.funSupports_den γ) (t'.funSupports_den γ) hD hqD (hr γ q hq D hD hqD)
    fun x q' hq' D' hD' hqD' => ht γ x q' hq' D' hD' hqD'

omit hE hW1 in
/-- cong-fix: the bodies are equal at `M` assuming `M`. -/
theorem _root_.SSA.SC.CEqLabRuns.fix {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ k'}
    {s s' : CTm T Γ ξ l (.lab k)}
    {t t' : CTm T Γ ξ (.prod k k') (.lab k')} (hs : CEqLabRuns E L s s' K)
    (ht : CEqLabRuns E (.prod K M) t t' M) : CEqLabRuns E L (.fix s t) (.fix s' t') M :=
  RuleProofs.CEqLabRuns.fix hs ht

omit hE in
/-- `fix-unique`: a loop with a variant is the only solution of its unfolding equation.  By
induction on the variant: `u` is its unfolding, the unfolding of the loop is the loop, and the two
unfoldings run the body and then `s`, or `u` and the loop at a smaller variant. -/
theorem _root_.SSA.SC.CEqLabRuns.fixUnique {O : S.Ty} {K : LTyR T.parts Γ k}
    {M : LTyR T.parts (O :: Γ) k'}
    {s : CTm T Γ ξ l (.lab k)} {t : CTm T Γ ξ (.prod k k') (.lab k')} {u : CTm T Γ ξ l (.lab k')}
    (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) (hwf : WellFounded ρ)
    (hs : (scRuns T).ValidLab L s K) (ht : (scRuns T).ValidLab (.prod K.wk (M.lower ρ hρ)) t.wkG M)
    (hu : CEqLabRuns E L u (t.ssubst (.pair s u)) M.ex) : CEqLabRuns E L u (.fix s t) M.ex :=
  RuleProofs.CEqLabRuns.fixUnique hW1 ρ hρ hwf hs ht hu

/-! ### A former that is a node and then a continuation -/

omit hE hW1 in
/-- It has the type that the stoup asks for. -/
theorem _root_.SSA.Ref.validRegRuns_retVar {A : S.Ty} (P' : CAssn T (A :: Γ)) (φ : Fx) :
    (scRuns T).ValidReg (LTyR.arr A P' φ).wk (CTm.retVar T Γ ξ A) P' :=
  RuleProofs.validRegRuns_retVar P' φ

omit hE hW1 in
/-- The tree that returns a value to the stoup, at a part of the assertion of the value. -/
theorem _root_.SSA.Ref.validAtRuns_ret {A : S.Ty} (P' : CAssn T (A :: Γ)) (φ : Fx) (γ : I.env Γ) (x : I.ty A)
    {q : LPart 𝔸 W T.Fml} (hq : q ∈ P'.sat (γ, x)) {D : Finset 𝔸}
    (hD : supp ((γ, x) : I.env (A :: Γ)) ⊆ D) (hqD : supp q.1 ⊆ D) :
    ValidAtRuns (LTyR.arr A P' φ).wk ((γ, x) : I.env (A :: Γ)) D (Tree.ret x) q := by
  have h : ValidAtRuns _ _ _ _ _ := _root_.SSA.Ref.validRegRuns_retVar (ξ := Comp.all Γ) P' φ (γ, x) q hq D hD hqD
  rwa [CTm.den_retVar] at h

omit hE hW1 in
/-- It has the type that the stoup asks for. -/
theorem _root_.SSA.Ref.validRegRuns_retUnit (P' : CAssn T Γ) (φ : Fx) :
    (scRuns T).ValidReg (LTyR.arr .unit (P'.wk (A := .unit)) φ) (CTm.retUnit T Γ ξ) P' :=
  RuleProofs.validRegRuns_retUnit P' φ

omit hE in
/-- A family of trees `c₀` whose exit binds a variable, and then a region: the continuations are
equal at the assertion of the exit.  The variable may be a ghost variable of the two regions: the
trees need not be the meaning of a region. -/
theorem _root_.SSA.SC.CEqRegRuns.seqT {A : S.Ty} {P' : CAssn T (A :: Γ)} {P : CAssn T Γ} {φ : Fx}
    {s s' : CTm T Γ ξ l .reg} {c₀ : I.env Γ → T.Tr (I.ty A)} {ξ' : Comp (A :: Γ)}
    {r r' : CTm T (A :: Γ) ξ' l .reg}
    (h₀ : ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
      ValidAtRuns (.arr A P' φ) γ D (c₀ γ) q)
    (hs : ∀ γ, s.den γ = Tree.bind (c₀ γ) fun a => r.den (γ, a))
    (hs' : ∀ γ, s'.den γ = Tree.bind (c₀ γ) fun a => r'.den (γ, a))
    (hr : CEqRegRuns E L.wk r r' P') : CEqRegRuns E L s s' P :=
  RuleProofs.CEqRegRuns.seqT hW1 h₀ hs hs' hr

omit hE in
/-- A region `s₀` whose exit binds a variable, and then a region: the continuations are equal
at the assertion of the exit. -/
theorem _root_.SSA.SC.CEqRegRuns.seq {A : S.Ty} {P' : CAssn T (A :: Γ)} {P : CAssn T Γ} {φ : Fx}
    {s s' : CTm T Γ ξ l .reg} {s₀ : CTm T Γ ξ (.arr A) .reg} {r r' : CTm T (A :: Γ) ξ.c l .reg}
    (h₀ : (scRuns T).ValidReg (.arr A P' φ) s₀ P)
    (hs : ∀ γ, s.den γ = Tree.bind (s₀.den γ) fun a => r.den (γ, a))
    (hs' : ∀ γ, s'.den γ = Tree.bind (s₀.den γ) fun a => r'.den (γ, a))
    (hr : CEqRegRuns E L.wk r r' P') : CEqRegRuns E L s s' P :=
  _root_.SSA.SC.CEqRegRuns.seqT hW1 h₀ hs hs' hr

omit hE in
/-- A region `s₀` whose exit binds nothing, and then a region. -/
theorem _root_.SSA.SC.CEqRegRuns.seqU {P' P : CAssn T Γ} {φ : Fx} {s s' : CTm T Γ ξ l .reg}
    {s₀ : CTm T Γ ξ (.arr .unit) .reg} {r r' : CTm T Γ ξ l .reg}
    (h₀ : (scRuns T).ValidReg (.arr .unit (P'.wk (A := .unit)) φ) s₀ P)
    (hs : ∀ γ, s.den γ = Tree.bind (s₀.den γ) fun _ => r.den γ)
    (hs' : ∀ γ, s'.den γ = Tree.bind (s₀.den γ) fun _ => r'.den γ)
    (hr : CEqRegRuns E L r r' P') : CEqRegRuns E L s s' P :=
  RuleProofs.CEqRegRuns.seqU hW1 h₀ hs hs' hr

end Rules

/-! ### Silmaril compatibility, 2026-12-17 -/

variable (E : EqSemRuns T) {l k : S.LTy} (L : LTyR T.parts Γ l)

/-- Both forms use the same names post and the same reservations. -/
theorem _root_.SSA.SC.CEqRegRuns.iff_reg (r r' : CTm T Γ ξ l .reg) (P : CAssn T Γ) :
    CEqRegRuns E L r r' P ↔ E.Reg L r r' P := Iff.rfl

/-- Both forms reserve the names of the incoming label argument. -/
theorem _root_.SSA.SC.CEqLabRuns.iff_lab (t t' : CTm T Γ ξ l (.lab k)) (K : LTyR T.parts Γ k) :
    CEqLabRuns E L t t' K ↔ E.Lab L t t' K := Iff.rfl

export _root_.SSA.Ref (validRegRuns_retVar validAtRuns_ret validRegRuns_retUnit)
end SSA.Designated.Ref

namespace SSA.Designated.SC.EqSemRuns
export _root_.SSA.SC.EqSemRuns
  (post bindN)
end SSA.Designated.SC.EqSemRuns

-- Register the rooted source namespaces for designated exports.
namespace SSA.SC.RelAtRuns
end SSA.SC.RelAtRuns

namespace SSA.Designated.SC.RelAtRuns
export _root_.SSA.SC.RelAtRuns
  (validAt symm trans post refl bind forget narrow frame)
end SSA.Designated.SC.RelAtRuns

namespace SSA.SC.CEqRegRuns
end SSA.SC.CEqRegRuns

namespace SSA.Designated.SC.CEqRegRuns
export _root_.SSA.SC.CEqRegRuns
  (left symm right trans conseq narrow or bot app let_ letpair case refl of_eq frame ex
   slet seqT seq seqU iff_reg)
end SSA.Designated.SC.CEqRegRuns

namespace SSA.SC.CEqLabRuns
end SSA.SC.CEqLabRuns

namespace SSA.Designated.SC.CEqLabRuns
export _root_.SSA.SC.CEqLabRuns
  (left symm right trans sub narrow fst snd pair lam refl of_eq frame slet fix fixUnique
   iff_lab)
end SSA.Designated.SC.CEqLabRuns
