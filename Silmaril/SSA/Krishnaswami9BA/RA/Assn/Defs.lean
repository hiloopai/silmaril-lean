module

public import Silmaril.SSA.Krishnaswami9BA.RA.Typed.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Assn.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

/-!
# The meaning of an assertion at a view (notes/concurrent/ra/logic.md L1, ra/proofs.md (RA-N))

An assertion of the calculus is semantic in Lean: `CAssn T Γ` is a family of sets of SC parts,
one for each environment, that the permutations respect (`Ref.Assn`, `Conc/Model.lean`).  So the
clauses of L1 are about the combinators that build assertions.

* `upL R A V`: the reading at the view `V` of a set `A` of SC parts: the RA parts whose erasure is
  in `A` and for which `V` is current.
* `CAssn.satR R P γ V`: `⟦P⟧_RA,γ(V)`, the reading of `P.sat γ`.
* `rValidReg_iff_upL` and its three companions: RA validity (`RA/Typed.lean`) is a statement of the
  parts of the reading of the assertion before.
* (RA-N) (a): `upL_subset_iff`, `CAssn.entails_iff_satR`: an entailment holds in the SC model
  exactly if it holds at every view.  From right to left by the lift of a part, at the view of the
  lift (`liftL_mem_upL`).
* (RA-N) (b): `upL_mono`, `CAssn.satR_mono`: monotone in the view.
* (RA-N) (d): `upL_sub_unique_iff`: a part that the view is current for has at most one sub-part
  in the reading of a set exactly if its erasure has at most one in the set.
  `CAssn.isPure_iff_satR`: the side condition "pure" is the same statement in the two models.
* (RA-N) (c), the clauses: `satR_top`, `satR_bot`, `satR_and`, `satR_or`, `mem_satR_ex`,
  `satR_map`, `satR_pure`, `mem_satR_eq`, `satR_emp`, `satR_star` (`upL_star`), `mem_satR_assn` (the meaning
  of a formula is `Over.semUp`), `mem_satR_liftA` (an assertion about the state),
  `mem_satR_handle`, `mem_satR_cellA`, `satR_obsA`, `mem_satR_obsAny`.
* At the standard model, for the RA machine `overT 𝔸`: `RAV.mem_satR_pt`, the clause of `l ↦ v`:
  the memory is one history at `l`, whose last entry has the value `v`, a view below `V` and a
  timestamp that `V` has seen.  `RAV.erase_eq_single`, `RAV.cur_single`.

Precision is a statement of formulas in Lean (`Over.rPrecise_semUp`, `RA/Cons.lean`): there is
no precision of an assertion, and (d) here is of a set of parts.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {Mem : Type} [NomSepAlg 𝔸 Mem]
  (R : RAV.Over I.Mt Mem)

/-- The reading at a view of a set of SC parts: the RA parts whose erasure is in the set and for
which the view is current. -/
def upL (A : Set (LPart 𝔸 W T.Fml)) (V : RA.View 𝔸) : Set (LPart 𝔸 Mem T.Fml) :=
  {q | eraseL R q ∈ A ∧ R.Cur V q.1.1}

/-- `⟦P⟧_RA,γ(V)`: **the meaning of an assertion at a view**. -/
def CAssnD16.satR (P : CAssnD16 T Γ) (γ : I.env Γ) (V : RA.View 𝔸) : Set (LPart 𝔸 Mem T.Fml) :=
  upL R (P.sat γ) V

variable {R}

theorem mem_upL {A : Set (LPart 𝔸 W T.Fml)} {V : RA.View 𝔸} {q : LPart 𝔸 Mem T.Fml} :
    q ∈ upL R A V ↔ eraseL R q ∈ A ∧ R.Cur V q.1.1 := Iff.rfl

theorem mem_satR {P : CAssnD16 T Γ} {γ : I.env Γ} {V : RA.View 𝔸} {q : LPart 𝔸 Mem T.Fml} :
    q ∈ CAssnD16.satR R P γ V ↔ eraseL R q ∈ P.sat γ ∧ R.Cur V q.1.1 := Iff.rfl

/-- The lift of a part of a set is in its reading, at the view of the lift. -/
theorem liftL_mem_upL {A : Set (LPart 𝔸 W T.Fml)} {q : LPart 𝔸 W T.Fml} (hq : q ∈ A) :
    liftL R q ∈ upL R A (R.vlift q.1.1) :=
  ⟨(eraseL_liftL R q).symm ▸ hq, R.cur_lift q.1.1⟩

/-! ## RA validity, through the reading -/

section Valid

variable {l k : S.LTy} {L : LTyRD16 T.parts Γ l}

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
theorem CAssnD16.entails_iff_satR {P Q : CAssnD16 T Γ} :
    P.Entails Q ↔ ∀ (γ : I.env Γ) (V : RA.View 𝔸), CAssnD16.satR R P γ V ⊆ CAssnD16.satR R Q γ V :=
  ⟨fun h γ => (upL_subset_iff R).1 (h γ), fun h γ => (upL_subset_iff R).2 (h γ)⟩

/-- **(RA-N) (b)**, for sets: the reading is monotone in the view. -/
theorem upL_mono (A : Set (LPart 𝔸 W T.Fml)) {V V' : RA.View 𝔸} (hV : V ≤ V') :
    upL R A V ⊆ upL R A V' :=
  fun _ hq => ⟨hq.1, R.cur_mono hq.2 hV⟩

/-- **(RA-N) (b)**: the meaning of an assertion is monotone in the view. -/
theorem CAssnD16.satR_mono (P : CAssnD16 T Γ) (γ : I.env Γ) {V V' : RA.View 𝔸} (hV : V ≤ V') :
    CAssnD16.satR R P γ V ⊆ CAssnD16.satR R P γ V' :=
  upL_mono _ hV

end Ref

end SSA
