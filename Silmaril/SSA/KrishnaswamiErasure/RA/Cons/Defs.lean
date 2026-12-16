module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Cons.Thms
public import Silmaril.SSA.Krishnaswami599.RA.Safe.Thms
public import Silmaril.SSA.KrishnaswamiErasure.RA.Over.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDNames.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Cons.lean
   Revision 38a3f6c3eb04c11840c4aebe570a09fdc1219ede. See docs/ssa/ssa-v2/krishnaswami-erasure.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

namespace Erasure

variable {W : Type} [NomSepAlg 𝔸 W] {Mem : Type} [NomSepAlg 𝔸 Mem] (R : Erasure 𝔸 W Mem)
  {Fml : Type} [Nominal 𝔸 Fml]

/-! ## The erasure of a part -/

/-- The erasure of an RA part: the memory is erased, the tokens stay. -/
def eraseP (p : Part 𝔸 Mem Fml) : Part 𝔸 W Fml := (R.erase p.1, p.2)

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

end Erasure

end RAV

end SSA
