module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqSem.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.Step.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.Thread.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.SafetySC.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.SameTree.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqSem.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

noncomputable section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

variable {T : ThrModelD16 I}

variable {Γ : Ctx S} {ξ : Comp Γ}

/-- `Γ | k : L ⊨ r = r' : P`: the denotations are equal at each part of `P`.  The names known have
those of the environment and of the part. -/
def CEqReg9BA (E : EqSemD16 T) {l : S.LTy} (L : LTyRD16 T.parts Γ l) (r r' : CTm9BA T Γ ξ l .reg)
    (P : CAssnD16 T Γ) : Prop :=
  ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
    RelAtD16 E L γ D (r.den γ) (r'.den γ) q

/-- `Γ | k : L ⊨ t = t' : M`: at each exit of `M` the denotations are equal at each part of the
assertion of the exit. -/
def CEqLab9BA (E : EqSemD16 T) {l k : S.LTy} (L : LTyRD16 T.parts Γ l) (t t' : CTm9BA T Γ ξ l (.lab k))
    (M : LTyRD16 T.parts Γ k) : Prop :=
  ∀ (γ : I.env Γ) (e : I.lab k), ∀ q ∈ M.at γ e, ∀ D : Finset 𝔸, supp γ ∪ supp e ⊆ D →
    supp q.1 ⊆ D → RelAtD16 E L γ D (t.den γ e) (t'.den γ e) q

section Rules

variable {E : EqSemD16 T} {l k k' : S.LTy} {L : LTyRD16 T.parts Γ l}

/-! ### Both sides are valid -/

theorem CEqReg9BA.left {r r' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} (h : CEqReg9BA E L r r' P) :
    CValidReg9BA L r P := fun γ q hq D hD hqD => (h γ q hq D hD hqD).safeAt

theorem CEqReg9BA.symm {r r' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} (h : CEqReg9BA E L r r' P) :
    CEqReg9BA E L r' r P := fun γ q hq D hD hqD => (h γ q hq D hD hqD).symm

theorem CEqReg9BA.right {r r' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} (h : CEqReg9BA E L r r' P) :
    CValidReg9BA L r' P := h.symm.left

theorem CEqReg9BA.trans {r r' r'' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} (h : CEqReg9BA E L r r' P)
    (h' : CEqReg9BA E L r' r'' P) : CEqReg9BA E L r r'' P :=
  fun γ q hq D hD hqD => (h γ q hq D hD hqD).trans (h' γ q hq D hD hqD)

theorem CEqLab9BA.left {t t' : CTm9BA T Γ ξ l (.lab k)} {M : LTyRD16 T.parts Γ k} (h : CEqLab9BA E L t t' M) :
    CValidLab9BA L t M := fun γ e q hq D hD hqD => (h γ e q hq D hD hqD).safeAt

theorem CEqLab9BA.symm {t t' : CTm9BA T Γ ξ l (.lab k)} {M : LTyRD16 T.parts Γ k} (h : CEqLab9BA E L t t' M) :
    CEqLab9BA E L t' t M := fun γ e q hq D hD hqD => (h γ e q hq D hD hqD).symm

theorem CEqLab9BA.right {t t' : CTm9BA T Γ ξ l (.lab k)} {M : LTyRD16 T.parts Γ k}
    (h : CEqLab9BA E L t t' M) : CValidLab9BA L t' M := h.symm.left

theorem CEqLab9BA.trans {t t' t'' : CTm9BA T Γ ξ l (.lab k)} {M : LTyRD16 T.parts Γ k}
    (h : CEqLab9BA E L t t' M) (h' : CEqLab9BA E L t' t'' M) : CEqLab9BA E L t t'' M :=
  fun γ e q hq D hD hqD => (h γ e q hq D hD hqD).trans (h' γ e q hq D hD hqD)

/-! ### Rules that need no field but `post` -/

/-- conseq -/
theorem CEqReg9BA.conseq {r r' : CTm9BA T Γ ξ l .reg} {P P' : CAssnD16 T Γ} (h : CEqReg9BA E L r r' P)
    (hP : P'.Entails P) : CEqReg9BA E L r r' P' := fun γ q hq D hD hqD => h γ q (hP γ hq) D hD hqD

/-- narrow -/
theorem CEqReg9BA.narrow {L' : LTyRD16 T.parts Γ l} {r r' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ}
    (h : CEqReg9BA E L r r' P) (hL : ∀ γ e, L.at γ e ⊆ L'.at γ e) : CEqReg9BA E L' r r' P :=
  fun γ q hq D hD hqD => RelAtD16.narrow E hqD (h γ q hq D hD hqD) (hL γ)

/-- The rule `∨`. -/
theorem CEqReg9BA.or {r r' : CTm9BA T Γ ξ l .reg} {P P' : CAssnD16 T Γ} (h : CEqReg9BA E L r r' P)
    (h' : CEqReg9BA E L r r' P') : CEqReg9BA E L r r' (P.or P') :=
  fun γ q hq D hD hqD => hq.elim (fun h1 => h γ q h1 D hD hqD) fun h1 => h' γ q h1 D hD hqD

/-- The rule `⊥`. -/
theorem CEqReg9BA.bot {r r' : CTm9BA T Γ ξ l .reg} : CEqReg9BA E L r r' .bot := fun _ _ hq => hq.elim

/-- sub -/
theorem CEqLab9BA.sub {M M' : LTyRD16 T.parts Γ k} {t t' : CTm9BA T Γ ξ l (.lab k)}
    (h : CEqLab9BA E L t t' M) (hM : ∀ γ e, M'.at γ e ⊆ M.at γ e) : CEqLab9BA E L t t' M' :=
  fun γ e q hq D hD hqD => h γ e q (hM γ e hq) D hD hqD

/-- narrow, for a label term -/
theorem CEqLab9BA.narrow {L' : LTyRD16 T.parts Γ l} {M : LTyRD16 T.parts Γ k}
    {t t' : CTm9BA T Γ ξ l (.lab k)} (h : CEqLab9BA E L t t' M) (hL : ∀ γ e, L.at γ e ⊆ L'.at γ e) :
    CEqLab9BA E L' t t' M :=
  fun γ e q hq D hD hqD => RelAtD16.narrow E hqD (h γ e q hq D hD hqD) (hL γ)

/-! ### Congruence for the label formers with no tree of their own -/

theorem CEqLab9BA.fst {M₁ : LTyRD16 T.parts Γ k} {M₂ : LTyRD16 T.parts Γ k'}
    {t t' : CTm9BA T Γ ξ l (.lab (.prod k k'))} (h : CEqLab9BA E L t t' (.prod M₁ M₂)) :
    CEqLab9BA E L (.fst t) (.fst t') M₁ := fun γ e q hq D hD hqD => by
  have e1 : supp (𝔸 := 𝔸) (Sum.inl e : I.lab (.prod k k')) = supp e := supp_inl e
  exact h γ (.inl e) q hq D (by rw [e1]; exact hD) hqD

theorem CEqLab9BA.snd {M₁ : LTyRD16 T.parts Γ k} {M₂ : LTyRD16 T.parts Γ k'}
    {t t' : CTm9BA T Γ ξ l (.lab (.prod k k'))} (h : CEqLab9BA E L t t' (.prod M₁ M₂)) :
    CEqLab9BA E L (.snd t) (.snd t') M₂ := fun γ e q hq D hD hqD => by
  have e1 : supp (𝔸 := 𝔸) (Sum.inr e : I.lab (.prod k k')) = supp e := supp_inr e
  exact h γ (.inr e) q hq D (by rw [e1]; exact hD) hqD

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

/-! ### A former that is a node and then a continuation -/

/-- The region that returns the newest variable to the stoup. -/
def CTm9BA.retVar (T : ThrModelD16 I) (Γ : Ctx S) (ξ : Comp Γ) (A : S.Ty) : CTm9BA T (A :: Γ) ξ.c
    (.arr A) .reg :=
  .app .stoup (.var .z)

/-- The region that returns `()` to the stoup. -/
def CTm9BA.retUnit (T : ThrModelD16 I) (Γ : Ctx S) (ξ : Comp Γ) : CTm9BA T Γ ξ
    (.arr .unit) .reg := .app .stoup .unit

end Rules

end Ref

end SSA
