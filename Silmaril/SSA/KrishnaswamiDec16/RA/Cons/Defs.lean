module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Safe.Thms
public import Silmaril.SSA.KrishnaswamiDec16.RA.Over.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDNames.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Cons.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# Conservativity: RA-safety and SC-safety (notes/concurrent/ra/proofs.md (RA-C))

For an RA machine over an SC machine (`Over M Mem`), the reading of a formula at a view through the
erasure and currency, and the two directions of (RA-C): a thread tree is RA-safe at a current view,
for postconditions that are lifts of SC postconditions, exactly if it is SC-safe with the erased
part.

* `Over.eraseP`, `Over.liftP`: the erasure of an RA part, and an RA part over an SC part; the tokens
  stay.  `eraseP_join`, `join_of_eraseP`, `eraseP_split`, `eraseP_inj_of_sub`.
* `Over.semUp sem`: `⟦Q⟧_RA(V) = { q | eraseP q ∈ ⟦Q⟧, Cur V q }`, an `RSem`; it is monotone in the
  view (`semUp_mono`), and precise exactly if `sem` is (`rPrecise_semUp`).
* `Over.upQ`, `Over.upS`: the lifts `𝒬↑`, `𝒮↑` of SC postconditions.
* `Over.rSafeD_of_safeD`: SC-safe ⇒ RA-safe, at a current view whose names are known, for
  postconditions that are monotone in the names known.
* `Over.safeD_of_rSafeD`: RA-safe ⇒ SC-safe, at a current view, if the names of the memory are
  known.  (W1) of the SC states is used; an `Over` has it (`Over.sc_w1`).
* `Over.rSafeD_iff`: **(RA-C)**.  `Over.rSafeD_iff_const`: for postconditions that do not read the
  names known.  `Over.rSafeD_iff_names`: the form with SC-safety knowing fewer names.
* `Over.rSafeD_view`: RA-safety for lifted postconditions is the same at all current views whose
  names are known; `not_rSafeD_view_mono`: for other postconditions RA-safety is not monotone in
  the view.
* `std_rSafeD_iff`: (RA-C) at the standard model.
* `Over.rSafeD_frame`, `Over.rSafeD_bind`: the frame rule and sequencing for lifted postconditions,
  from the SC rules.  `Over.mem_upQ_frame`: what the lifted postcondition beside a frame says.  (The rule of consequence is `RSafeD.conseq`, for all postconditions, with
  `upQ_mono`, `upS_mono`.)

The partial mode only.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- The names of the first component of a pair are names of the pair. -/
theorem supp_fst_subset {A B : Type} [Nominal 𝔸 A] [Nominal 𝔸 B] (q : A × B) :
    supp (𝔸 := 𝔸) q.1 ⊆ supp q := by
  have e : supp (𝔸 := 𝔸) q = supp q.1 ∪ supp q.2 := supp_prod q.1 q.2
  rw [e]
  exact Finset.subset_union_left

/-- A part beside a part with tokens only has the same first component. -/
theorem fst_of_join_tok {L : Type} [NomSepAlg 𝔸 L] {Fml : Type} [Nominal 𝔸 Fml]
    {p q r : Part 𝔸 L Fml} (hq : q.1 = emp) (h : Join p q r) : r.1 = p.1 := by
  have h1 : Join p.1 q.1 r.1 := h.1
  rw [hq] at h1
  exact join_func h1 (join_emp p.1)

namespace Over

variable {S : ActSig.{0}} {W : Type} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {Mem : Type} [NomSepAlg 𝔸 Mem] (R : Over M Mem)
  {Fml : Type} [Nominal 𝔸 Fml]

/-! ## The erasure of a part -/

/-- The erasure of an RA part: the memory is erased, the tokens stay. -/
def eraseP (p : Part 𝔸 Mem Fml) : Part 𝔸 W Fml := (R.erase p.1, p.2)

/-- An RA part over an SC part: the memory over the state, with the same tokens. -/
def liftP (q : Part 𝔸 W Fml) : Part 𝔸 Mem Fml := (R.lift q.1, q.2)

omit [Nominal 𝔸 Fml] in
theorem eraseP_liftP (q : Part 𝔸 W Fml) : R.eraseP (R.liftP q) = q :=
  Prod.ext (R.erase_lift q.1) rfl

theorem eraseP_join {p q r : Part 𝔸 Mem Fml} (h : Join p q r) :
    Join (R.eraseP p) (R.eraseP q) (R.eraseP r) :=
  ⟨R.erase_join h.1, h.2⟩

/-- Two RA parts have a product if their erasures have. -/
theorem join_of_eraseP {p q : Part 𝔸 Mem Fml} {h : Part 𝔸 W Fml}
    (hj : Join (R.eraseP p) (R.eraseP q) h) : ∃ r, Join p q r ∧ R.eraseP r = h := by
  obtain ⟨m, hm, e⟩ := R.join_of_erase (m₁ := p.1) (m₂ := q.1) hj.1
  exact ⟨(m, h.2), ⟨hm, hj.2⟩, Prod.ext e rfl⟩

/-- An RA part over a product is a product of RA parts over the factors. -/
theorem eraseP_split {r : Part 𝔸 Mem Fml} {h₁ h₂ : Part 𝔸 W Fml}
    (hj : Join h₁ h₂ (R.eraseP r)) :
    ∃ r₁ r₂, Join r₁ r₂ r ∧ R.eraseP r₁ = h₁ ∧ R.eraseP r₂ = h₂ := by
  obtain ⟨m₁, m₂, hm, e₁, e₂⟩ := R.erase_split (m := r.1) hj.1
  exact ⟨(m₁, h₁.2), (m₂, h₂.2), ⟨hm, hj.2⟩, Prod.ext e₁ rfl, Prod.ext e₂ rfl⟩

theorem eraseP_emp : R.eraseP (emp : Part 𝔸 Mem Fml) = emp :=
  Prod.ext R.erase_emp rfl

omit [Nominal 𝔸 Fml] in
theorem eraseP_hdl (a : 𝔸) (Q : Fml) : R.eraseP (hdl Mem a Q) = hdl W a Q :=
  Prod.ext R.erase_emp rfl

omit [Nominal 𝔸 Fml] in
theorem eraseP_cell (ℓ : 𝔸) (c : LCell Fml) : R.eraseP (cell Mem ℓ c) = cell W ℓ c :=
  Prod.ext R.erase_emp rfl

/-- Only the empty memory has the empty erasure. -/
theorem eq_emp_of_erase {m : Mem} (e : R.erase m = emp) : m = emp :=
  R.erase_split_unique (join_emp m) (join_comm (join_emp m)) (e.trans R.erase_emp.symm)

omit [Nominal 𝔸 Fml] in
/-- An RA part whose erasure has tokens only has tokens only. -/
theorem eq_of_eraseP_tok {r : Part 𝔸 Mem Fml} {t : Part 𝔸 W Fml} {t' : Part 𝔸 Mem Fml}
    (ht : t.1 = emp) (ht' : t'.1 = emp) (ht2 : t'.2 = t.2) (e : R.eraseP r = t) : r = t' :=
  Prod.ext ((R.eq_emp_of_erase ((congrArg Prod.fst e).trans ht)).trans ht'.symm)
    ((congrArg Prod.snd e).trans ht2.symm)

omit [Nominal 𝔸 Fml] in
theorem eq_hdl_of_eraseP {r : Part 𝔸 Mem Fml} {a : 𝔸} {Q : Fml}
    (e : R.eraseP r = hdl W a Q) : r = hdl Mem a Q :=
  R.eq_of_eraseP_tok rfl rfl rfl e

omit [Nominal 𝔸 Fml] in
theorem eq_cell_of_eraseP {r : Part 𝔸 Mem Fml} {ℓ : 𝔸} {c : LCell Fml}
    (e : R.eraseP r = cell W ℓ c) : r = cell Mem ℓ c :=
  R.eq_of_eraseP_tok rfl rfl rfl e

theorem eq_emp_of_eraseP {r : Part 𝔸 Mem Fml} (e : R.eraseP r = emp) : r = emp :=
  R.eq_of_eraseP_tok rfl rfl rfl e

/-- Two sub-parts of an RA part with the same erasure are the same. -/
theorem eraseP_inj_of_sub {z p p' : Part 𝔸 Mem Fml} (h : Sub p z) (h' : Sub p' z)
    (e : R.eraseP p = R.eraseP p') : p = p' := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨r', hr'⟩ := h'
  exact Prod.ext (R.erase_split_unique_right hr.1 hr'.1 (Prod.ext_iff.1 e).1) (Prod.ext_iff.1 e).2

/-! ## A current part whose names are known -/

/-- The view is current for the memory of the part, and the names of that memory are known. -/
def CurIn (V : RA.View 𝔸) (D : Finset 𝔸) (p : Part 𝔸 Mem Fml) : Prop :=
  R.Cur V p.1 ∧ supp (𝔸 := 𝔸) p.1 ⊆ D

variable {R}

variable (R)

/-! ## The meaning of a formula at a view, and the lifts of postconditions -/

variable (sem : Fml → Set (Part 𝔸 W Fml)) {X : Type} [Nominal 𝔸 X]

/-- `⟦Q⟧_RA(V)`: the RA parts whose erasure is in the meaning of `Q`, and for which `V` is current.
The reading of step 1. -/
def semUp : RSem 𝔸 Mem Fml := fun Q V => {q | R.eraseP q ∈ sem Q ∧ R.Cur V q.1}

/-- `𝒬↑`: the lift of a postcondition at `ret`. -/
def upQ (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)) : RPostQ 𝔸 Mem Fml X :=
  fun D => {y | (y.1, R.eraseP y.2.2) ∈ Q D ∧ R.Cur y.2.1 y.2.2.1}

/-- `𝒮↑`: the lift of a postcondition at `stop`. -/
def upS (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) : RPostS 𝔸 Mem Fml :=
  fun D => {y | R.eraseP y.2 ∈ Sp D ∧ R.Cur y.1 y.2.1}

end Over

end RAV

end SSA
