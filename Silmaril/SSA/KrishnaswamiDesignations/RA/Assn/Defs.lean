module

public import Silmaril.SSA.Krishnaswami9BA.RA.Assn.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.RA.Typed.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Assn.lean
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
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {Mem : Type} [NomSepAlg 𝔸 Mem]
  (R : RAV.Over I.Mt Mem)

/-- The reading at a view of a set of SC parts: the RA parts whose erasure is in the set and for
which the view is current. -/
def upL (A : Set (LPart 𝔸 W T.Fml)) (V : RA.View 𝔸) : Set (LPart 𝔸 Mem T.Fml) :=
  {q | eraseL R q ∈ A ∧ R.Cur V q.1.1}

/-- `⟦P⟧_RA,γ(V)`: **the meaning of an assertion at a view**. -/
def CAssn.satR (P : CAssn T Γ) (γ : I.env Γ) (V : RA.View 𝔸) : Set (LPart 𝔸 Mem T.Fml) :=
  upL R (P.sat γ) V

variable {R}

theorem mem_upL {A : Set (LPart 𝔸 W T.Fml)} {V : RA.View 𝔸} {q : LPart 𝔸 Mem T.Fml} :
    q ∈ upL R A V ↔ eraseL R q ∈ A ∧ R.Cur V q.1.1 := Iff.rfl

theorem mem_satR {P : CAssn T Γ} {γ : I.env Γ} {V : RA.View 𝔸} {q : LPart 𝔸 Mem T.Fml} :
    q ∈ CAssn.satR R P γ V ↔ eraseL R q ∈ P.sat γ ∧ R.Cur V q.1.1 := Iff.rfl

/-- The lift of a part of a set is in its reading, at the view of the lift. -/
theorem liftL_mem_upL {A : Set (LPart 𝔸 W T.Fml)} {q : LPart 𝔸 W T.Fml} (hq : q ∈ A) :
    liftL R q ∈ upL R A (R.vlift q.1.1) :=
  ⟨(eraseL_liftL R q).symm ▸ hq, R.cur_lift q.1.1⟩

/-! ## RA validity, through the reading -/

section Valid

variable {l k : S.LTy} {L : LTyR T.parts Γ l}

/-- RA validity of a region is a statement of the parts of the reading of the assertion before. -/
theorem rValidReg_iff_upL {den : I.env Γ → T.Tr (I.lab l)}
    {Pre : I.env Γ → Set (LPart 𝔸 W T.Fml)} :
    RValidReg R L den Pre ↔ ∀ (γ : I.env Γ) (D : Finset 𝔸), supp γ ⊆ D → ∀ (V : RA.View 𝔸),
      ∀ q ∈ upL R (Pre γ) V, supp (𝔸 := 𝔸) V ⊆ D → supp (𝔸 := 𝔸) q.1 ⊆ D →
      RSafeAt R L γ D V (den γ) q :=
  ⟨fun h γ D hγ V q hq => h γ D hγ V q hq.1 hq.2,
    fun h γ D hγ V q h1 h2 => h γ D hγ V q ⟨h1, h2⟩⟩

theorem rValidLab_iff_upL {den : I.env Γ → I.lab k → T.Tr (I.lab l)}
    {Pre : I.env Γ → I.lab k → Set (LPart 𝔸 W T.Fml)} :
    RValidLab R L den Pre ↔ ∀ (γ : I.env Γ) (e : I.lab k) (D : Finset 𝔸),
      supp γ ∪ supp e ⊆ D → ∀ (V : RA.View 𝔸), ∀ q ∈ upL R (Pre γ e) V,
      supp (𝔸 := 𝔸) V ⊆ D → supp (𝔸 := 𝔸) q.1 ⊆ D → RSafeAt R L γ D V (den γ e) q :=
  ⟨fun h γ e D hγ V q hq => h γ e D hγ V q hq.1 hq.2,
    fun h γ e D hγ V q h1 h2 => h γ e D hγ V q ⟨h1, h2⟩⟩

theorem rValidRegT_iff_upL {den : I.env Γ → T.Tr (I.lab l)}
    {Pre : I.env Γ → Set (LPart 𝔸 W T.Fml)} :
    RValidRegT R L den Pre ↔ ∀ (γ : I.env Γ) (D : Finset 𝔸), supp γ ⊆ D → ∀ (V : RA.View 𝔸),
      ∀ q ∈ upL R (Pre γ) V, supp (𝔸 := 𝔸) V ⊆ D → supp (𝔸 := 𝔸) q.1 ⊆ D →
      ∀ (m : WithTop ℕ) (O : Finset ℕ), q.2.Allows m O → RSafeAtT R L γ D V (den γ) q m O :=
  ⟨fun h γ D hγ V q hq => h γ D hγ V q hq.1 hq.2,
    fun h γ D hγ V q h1 h2 => h γ D hγ V q ⟨h1, h2⟩⟩

theorem rValidLabT_iff_upL {den : I.env Γ → I.lab k → T.Tr (I.lab l)}
    {Pre : I.env Γ → I.lab k → Set (LPart 𝔸 W T.Fml)} :
    RValidLabT R L den Pre ↔ ∀ (γ : I.env Γ) (e : I.lab k) (D : Finset 𝔸),
      supp γ ∪ supp e ⊆ D → ∀ (V : RA.View 𝔸), ∀ q ∈ upL R (Pre γ e) V,
      supp (𝔸 := 𝔸) V ⊆ D → supp (𝔸 := 𝔸) q.1 ⊆ D →
      ∀ (m : WithTop ℕ) (O : Finset ℕ), q.2.Allows m O → RSafeAtT R L γ D V (den γ e) q m O :=
  ⟨fun h γ e D hγ V q hq => h γ e D hγ V q hq.1 hq.2,
    fun h γ e D hγ V q h1 h2 => h γ e D hγ V q ⟨h1, h2⟩⟩

end Valid

/-! ## (RA-N) (a), (b): entailment, and the view -/

variable (R) in
/-- **(RA-N) (a)**, for sets: an inclusion of sets of SC parts is the inclusion of their readings
at every view. -/
theorem upL_subset_iff {A B : Set (LPart 𝔸 W T.Fml)} :
    A ⊆ B ↔ ∀ V : RA.View 𝔸, upL R A V ⊆ upL R B V :=
  ⟨fun h _ _ hq => ⟨h hq.1, hq.2⟩, fun h q hq => by
    have := (h (R.vlift q.1.1) (liftL_mem_upL hq)).1
    rwa [eraseL_liftL] at this⟩

variable (R) in
/-- **(RA-N) (a)**: `Γ ; P ⊨ Q` in the SC model exactly if `⟦P⟧_RA,γ(V) ⊆ ⟦Q⟧_RA,γ(V)` for all
`γ` and `V`. -/
theorem CAssn.entails_iff_satR {P Q : CAssn T Γ} :
    P.Entails Q ↔ ∀ (γ : I.env Γ) (V : RA.View 𝔸), CAssn.satR R P γ V ⊆ CAssn.satR R Q γ V :=
  ⟨fun h γ => (upL_subset_iff R).1 (h γ), fun h γ => (upL_subset_iff R).2 (h γ)⟩

/-- **(RA-N) (b)**, for sets: the reading is monotone in the view. -/
theorem upL_mono (A : Set (LPart 𝔸 W T.Fml)) {V V' : RA.View 𝔸} (hV : V ≤ V') :
    upL R A V ⊆ upL R A V' :=
  fun _ hq => ⟨hq.1, R.cur_mono hq.2 hV⟩

/-- **(RA-N) (b)**: the meaning of an assertion is monotone in the view. -/
theorem CAssn.satR_mono (P : CAssn T Γ) (γ : I.env Γ) {V V' : RA.View 𝔸} (hV : V ≤ V') :
    CAssn.satR R P γ V ⊆ CAssn.satR R P γ V' :=
  upL_mono _ hV

end Ref

end SSA.Designated
