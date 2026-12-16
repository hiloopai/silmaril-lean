module

public import Silmaril.SSA.KrishnaswamiDec16.RA.ConsTot.Thms
public import Silmaril.SSA.KrishnaswamiDec16.RA.GhostBase.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.Sound.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.Specs.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.Thr.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Typed.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# The typings in the RA model (notes/concurrent/ra/proofs.md (RA-T1))

The validity of a typing in the RA model, for an RA machine over the machine of threads of a model
(`R : Over I.Mt Mem`), and its equivalence with validity in the SC model.  So every typing rule is
sound in the RA model: a derivable typing is RA-valid.

The definitions are semantic: they are about a denotation (a family of thread trees) and the SC
meaning of the assertion before, not about a term.

* `eraseL`, `liftL`: the erasure of an RA part of the calculus, and an RA part over an SC one; the
  obligation token stays.
* `RSafeAt R L γ D V c q`, `RSafeAtT R L γ D V c q m O`: the tree `c` is RA-safe at the view `V` with
  the RA part `q`, for the lift of the postcondition of `L`: `RSafeD`, and `RSafeDTot` in the total
  mode.  `rSafeAt_iff`, `rSafeAtT_iff`: (RA-C) for them.
* `RValidReg`, `RValidLab`, `RValidRegT`, `RValidLabT`: RA validity.  For every view `V` and every RA
  part `q` whose erasure is in the assertion and for which `V` is current, the denotation is RA-safe
  at `V` with `q`, knowing the names of the environment, of the view and of the part.
* `rValidReg_iff_sem` and its three companions: RA validity is SC validity, for any denotation.
  `rValidReg_iff`, `rValidLab_iff`, `rValidRegT_iff`, `rValidLabT_iff`: for a term.
* `CJudg.RSafe R j`: the safety clause of a judgement in the RA model.  `CJudg.rSafe_iff`.
* `CJudg.Sem.rSafe`: a judgement that has its meaning in the SC model is RA-valid.
  `CDerOn.sound_ra`: **(RA-T1)**, a derivable judgement is RA-valid.
* `RAV.rSafe_overT`, `RAV.sound_ra_std`: at the standard model, with the RA machine `overT 𝔸`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {Mem : Type} [NomSepAlg 𝔸 Mem]
  (R : RAV.Over I.Mt Mem)

/-- The erasure of an RA part of the calculus: the obligation token stays. -/
noncomputable def eraseL (q : LPart 𝔸 Mem T.Fml) : LPart 𝔸 W T.Fml := (R.eraseP q.1, q.2)

/-- An RA part of the calculus over an SC one. -/
noncomputable def liftL (q : LPart 𝔸 W T.Fml) : LPart 𝔸 Mem T.Fml := (R.liftP q.1, q.2)

theorem eraseL_liftL (q : LPart 𝔸 W T.Fml) : eraseL R (liftL R q) = q :=
  Prod.ext (R.eraseP_liftP q.1) rfl

/-- The tree `c` is RA-safe at the view `V` with the RA part `q` of the calculus, knowing `D`, for
the lift of the postcondition of `L` and the empty postcondition of `stop`. -/
def RSafeAt {l : S.LTy} (L : LTyRD16 T.parts Γ l) (γ : I.env Γ) (D : Finset 𝔸) (V : RA.View 𝔸)
    (c : T.Tr (I.lab l)) (q : LPart 𝔸 Mem T.Fml) : Prop :=
  RAV.RSafeD R.MR (R.semUp T.sem) (R.upQ fun _ => postDD16 L γ q.2)
    (R.upS fun _ => (∅ : Set (Part 𝔸 W T.Fml))) D V c q.1

/-- The same with no infinite run, at the level `m` and with the lockset `O`. -/
def RSafeAtT {l : S.LTy} (L : LTyRD16 T.parts Γ l) (γ : I.env Γ) (D : Finset 𝔸) (V : RA.View 𝔸)
    (c : T.Tr (I.lab l)) (q : LPart 𝔸 Mem T.Fml) (m : WithTop ℕ) (O : Finset ℕ) : Prop :=
  RAV.RSafeDTot R.MR True (R.semUp T.sem) T.lvl (R.upQT fun O' _ => postTD16 L γ q.2 O O')
    (R.upST fun _ _ => (∅ : Set (Part 𝔸 W T.Fml))) D V c q.1 m O

/-- (RA-C) for a tree of the calculus: at a current view, with the names of the view and of the
memory known, RA-safe exactly if SC-safe with the erased part. -/
theorem rSafeAt_iff {l : S.LTy} {L : LTyRD16 T.parts Γ l} {γ : I.env Γ} {D : Finset 𝔸}
    {V : RA.View 𝔸} {c : T.Tr (I.lab l)} {q : LPart 𝔸 Mem T.Fml} (hc : R.Cur V q.1.1)
    (hV : supp (𝔸 := 𝔸) V ⊆ D) (hp : supp (𝔸 := 𝔸) q.1.1 ⊆ D) :
    RSafeAt R L γ D V c q ↔ SafeAtD16 L γ D c (eraseL R q) :=
  R.rSafeD_iff_const hc hV hp

/-- (RA-C) for a tree of the calculus, in the total mode. -/
theorem rSafeAtT_iff {l : S.LTy} {L : LTyRD16 T.parts Γ l} {γ : I.env Γ} {D : Finset 𝔸}
    {V : RA.View 𝔸} {c : T.Tr (I.lab l)} {q : LPart 𝔸 Mem T.Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hc : R.Cur V q.1.1) (hV : supp (𝔸 := 𝔸) V ⊆ D) (hp : supp (𝔸 := 𝔸) q.1.1 ⊆ D) :
    RSafeAtT R L γ D V c q m O ↔ SafeAtTD16 L γ D c (eraseL R q) m O :=
  R.rSafeDTot_iff (fun _ _ _ _ => subset_rfl) (fun _ _ _ _ => subset_rfl) hc hV hp

/-! ## RA validity -/

/-- **RA validity of a region**, in the partial mode: for every view and every RA part whose
erasure is in the assertion and for which the view is current, the tree is RA-safe at the view with
the part, knowing the names of the environment, of the view and of the part. -/
def RValidReg {l : S.LTy} (L : LTyRD16 T.parts Γ l) (den : I.env Γ → T.Tr (I.lab l))
    (Pre : I.env Γ → Set (LPart 𝔸 W T.Fml)) : Prop :=
  ∀ (γ : I.env Γ) (D : Finset 𝔸), supp γ ⊆ D → ∀ (V : RA.View 𝔸) (q : LPart 𝔸 Mem T.Fml),
    eraseL R q ∈ Pre γ → R.Cur V q.1.1 → supp (𝔸 := 𝔸) V ⊆ D → supp (𝔸 := 𝔸) q.1 ⊆ D →
    RSafeAt R L γ D V (den γ) q

/-- **RA validity of a term with an exit**, in the partial mode. -/
def RValidLab {l k : S.LTy} (L : LTyRD16 T.parts Γ l) (den : I.env Γ → I.lab k → T.Tr (I.lab l))
    (Pre : I.env Γ → I.lab k → Set (LPart 𝔸 W T.Fml)) : Prop :=
  ∀ (γ : I.env Γ) (e : I.lab k) (D : Finset 𝔸), supp γ ∪ supp e ⊆ D →
    ∀ (V : RA.View 𝔸) (q : LPart 𝔸 Mem T.Fml),
    eraseL R q ∈ Pre γ e → R.Cur V q.1.1 → supp (𝔸 := 𝔸) V ⊆ D → supp (𝔸 := 𝔸) q.1 ⊆ D →
    RSafeAt R L γ D V (den γ e) q

/-- **RA validity of a region**, in the total mode: at each level and lockset that the token of
the part allows. -/
def RValidRegT {l : S.LTy} (L : LTyRD16 T.parts Γ l) (den : I.env Γ → T.Tr (I.lab l))
    (Pre : I.env Γ → Set (LPart 𝔸 W T.Fml)) : Prop :=
  ∀ (γ : I.env Γ) (D : Finset 𝔸), supp γ ⊆ D → ∀ (V : RA.View 𝔸) (q : LPart 𝔸 Mem T.Fml),
    eraseL R q ∈ Pre γ → R.Cur V q.1.1 → supp (𝔸 := 𝔸) V ⊆ D → supp (𝔸 := 𝔸) q.1 ⊆ D →
    ∀ (m : WithTop ℕ) (O : Finset ℕ), q.2.Allows m O → RSafeAtT R L γ D V (den γ) q m O

/-- **RA validity of a term with an exit**, in the total mode. -/
def RValidLabT {l k : S.LTy} (L : LTyRD16 T.parts Γ l) (den : I.env Γ → I.lab k → T.Tr (I.lab l))
    (Pre : I.env Γ → I.lab k → Set (LPart 𝔸 W T.Fml)) : Prop :=
  ∀ (γ : I.env Γ) (e : I.lab k) (D : Finset 𝔸), supp γ ∪ supp e ⊆ D →
    ∀ (V : RA.View 𝔸) (q : LPart 𝔸 Mem T.Fml),
    eraseL R q ∈ Pre γ e → R.Cur V q.1.1 → supp (𝔸 := 𝔸) V ⊆ D → supp (𝔸 := 𝔸) q.1 ⊆ D →
    ∀ (m : WithTop ℕ) (O : Finset ℕ), q.2.Allows m O → RSafeAtT R L γ D V (den γ e) q m O

/-! ## Judgements -/

variable {𝓔 : CEffAlgD16 T}

/-- The safety clause of a judgement in the RA model: `CJudg.Safe` with RA validity. -/
def CJudgD16.RSafe : CJudgD16 T 𝓔 → Prop
  | .reg .part L r P _ => RValidReg R L (fun γ => r.den γ) (fun γ => P.sat γ)
  | .reg .tot L r P _ => RValidRegT R L (fun γ => r.den γ) (fun γ => P.sat γ)
  | .lab .part L t M => RValidLab R L (fun γ e => t.den γ e) (fun γ e => M.at γ e)
  | .lab .tot L t M => RValidLabT R L (fun γ e => t.den γ e) (fun γ e => M.at γ e)
  | .eqReg _ L r r' P => RValidReg R L (fun γ => r.den γ) (fun γ => P.sat γ) ∧
      RValidReg R L (fun γ => r'.den γ) (fun γ => P.sat γ)
  | .eqLab _ L t t' M => RValidLab R L (fun γ e => t.den γ e) (fun γ e => M.at γ e) ∧
      RValidLab R L (fun γ e => t'.den γ e) (fun γ e => M.at γ e)

end Ref

end SSA
