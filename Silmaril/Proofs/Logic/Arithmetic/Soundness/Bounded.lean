module

public import Silmaril.Logic.Arithmetic.Hierarchy.Thms
public import Silmaril.Logic.Arithmetic.Soundness.Defs
import Silmaril.Proofs.Logic.Arithmetic.Soundness.Substitution

@[expose] public section

namespace Silmaril.Proofs.Logic.Arithmetic.Soundness

open Silmaril.Logic.Arithmetic
open Silmaril.Logic.Arithmetic.Completeness
open Silmaril.Logic.Arithmetic.Hierarchy
open Silmaril.Logic.Arithmetic.Soundness

variable {m n : ℕ} {Γ : Context n}

private abbrev numerals (e : Assignment m) : Fin m → Term n := fun i => Term.numeral (e i)

private def normalizeAt (t : Term m) (e : Assignment m) :
    QProof Γ (.equal (t.subst (numerals e)) (.numeral (t.eval e))) :=
  match t with
  | .var i => .eqRefl (.numeral (e i))
  | .zero => .eqRefl .zero
  | .succ t => succCongr (normalizeAt t e)
  | .add s t => eqTrans (addCongrLeft (normalizeAt s e) _)
      (eqTrans (addCongrRight _ (normalizeAt t e)) (numeralAdd _ _))
  | .mul s t => eqTrans (mulCongrLeft (normalizeAt s e) _)
      (eqTrans (mulCongrRight _ (normalizeAt t e)) (numeralMul _ _))

private abbrev order (s t : Term n) := Formula.strictOrder s t

private def orderLeft {s s' t : Term n} (d : QProof Γ (.equal s s'))
    (h : QProof Γ (order s t)) : QProof Γ (order s' t) := by
  let p := order (.var 0) t.shift
  have hi (u : Term n) : p.inst u = order u t := by
    simp [p, Formula.inst, strictOrder_subst, Term.subst, subst_shift]
  exact hi s' ▸ Derivation.eqElim p d ((hi s).symm ▸ h)

private def orderRight {s t t' : Term n} (d : QProof Γ (.equal t t'))
    (h : QProof Γ (order s t)) : QProof Γ (order s t') := by
  let p := order s.shift (.var 0)
  have hi (u : Term n) : p.inst u = order s u := by
    simp [p, Formula.inst, strictOrder_subst, Term.subst, subst_shift]
  exact hi t' ▸ Derivation.eqElim p d ((hi t).symm ▸ h)

private def proveOrder (a b : ℕ) (h : a < b) : QProof Γ (order (.numeral a) (.numeral b)) := by
  apply Derivation.exIntro (Term.numeral (b - (a + 1)))
  simp only [Formula.inst, Formula.subst, Term.subst, Fin.cases_zero, subst_shift]
  have hb : a + 1 + (b - (a + 1)) = b := by omega
  change QProof Γ (.equal (.add (.numeral (a + 1)) (.numeral (b - (a + 1)))) (.numeral b))
  conv in (Term.numeral b) => rw [← hb]
  exact numeralAdd (a + 1) (b - (a + 1))

private def refuteOrder (a b : ℕ) (h : ¬ a < b) : QProof Γ (order (.numeral a) (.numeral b)).neg := by
  apply Derivation.impIntro
  let body : Formula (n + 1) := .equal (.add (.succ (Term.numeral a).shift) (.var 0))
    (Term.numeral (n := n) b).shift
  apply Derivation.exElim (φ := body) (.hyp (by simp [body, Formula.strictOrder]))
  let Δ : Context (n + 1) := body :: (order (.numeral a) (.numeral b) :: Γ).map Formula.shift
  have d : QProof Δ (.equal (.add (.numeral (a + 1)) (.var 0)) (.numeral b)) := by
    have hb : body = .equal (.add (.numeral (a + 1)) (.var 0)) (.numeral b) := by
      simp only [body, numeral_rename]
    exact .hyp (hb ▸ List.mem_cons_self)
  have db : QProof Δ (enumeration 0 b (.numeral (a + 1))) :=
    .impElim (finiteFirstSumBound b _ _) d
  change QProof Δ .bot
  apply enumerationElim b Δ 0 (.numeral (a + 1)) .bot db
  intro j _ hj
  exact .impElim (numeralNe (a + 1) j (by omega) _) (.hyp (by simp))

private abbrev openBody (p : Formula (m + 1)) (e : Assignment m) : Formula (n + 1) :=
  p.subst (Term.liftSubst (numerals e))

private theorem inst_openBody (p : Formula (m + 1)) (e : Assignment m) (t : Term n) :
    (openBody p e).inst t = p.subst (Fin.cases t (numerals e)) :=
  inst_subst_lift p _ t

private theorem openBody_atVar (p : Formula (m + 1)) (e : Assignment m) :
    (openBody (n := n + 1) p e).inst (.var 0) = openBody (n := n) p e := by
  rw [inst_openBody, ← numeral_assignment_lift]

private theorem openBody_atNumeral (p : Formula (m + 1)) (e : Assignment m) (a : ℕ) :
    (openBody (n := n) p e).inst (.numeral a) = p.subst (numerals (extend e a)) := by
  rw [inst_openBody]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

private theorem term_numerals_shift (t : Term m) (e : Assignment m) :
    (t.subst (numerals (n := n) e)).shift = t.subst (numerals (n := n + 1) e) := by
  simp [term_rename_subst, numeral_rename]

private theorem inst_guard (t u : Term n) :
    (order (.var 0) t.shift).inst u = order u t := by
  simp [Formula.inst, strictOrder_subst, Term.subst, subst_shift]

private theorem subst_guard (t : Term m) (e : Assignment m) :
    (order (.var 0) t.shift).subst (Term.liftSubst (numerals (n := n) e)) =
      order (.var 0) (t.subst (numerals (n := n) e)).shift := by
  have h : t.shift.subst (Term.liftSubst (numerals (n := n) e)) =
      (t.subst (numerals (n := n) e)).shift := by
    change (t.rename Fin.succ).subst (Term.liftSubst (numerals (n := n) e)) =
      (t.subst (numerals (n := n) e)).rename Fin.succ
    rw [term_subst_rename, term_rename_subst]
    congr 1
  rw [strictOrder_subst, h]
  rfl

/-- Under a bounded variable hypothesis, reduce the goal to the cases strictly below
the interpreted bound. Q's finite enumeration also contains the endpoint, discharged
by the refutation of the numeral order atom. -/
private theorem boundedCases (p : Formula (m + 1)) (e : Assignment m) (t : Term m)
    {Δ : Context (n + 1)} (guard : QProof Δ (order (.var 0) (t.subst (numerals e))))
    (h : ∀ a, a < t.eval e → Nonempty (QProof [] (p.subst (numerals (n := n + 1) (extend e a))))) :
    Nonempty (QProof Δ (openBody (n := n) p e)) := by
  let k := t.eval e
  have dh : QProof Δ (order (.var 0) (.numeral k)) := orderRight (normalizeAt t e) guard
  have db : QProof Δ (enumeration 0 k (.var 0)) := .impElim (belowFinite k _) dh
  refine ⟨enumerationElim k Δ 0 (.var 0) (openBody p e) db (fun a _ _ => ?_)⟩
  let Ω : Context (n + 1) := .equal (.var 0) (.numeral a) :: Δ
  have da : QProof Ω (.equal (.var 0) (.numeral a)) := .hyp (by simp [Ω])
  by_cases hlt : a < k
  · have d := Classical.choice (h a hlt)
    have di : QProof Ω ((openBody (n := n + 1) p e).inst (.numeral a)) :=
      (openBody_atNumeral p e a).symm ▸ .weaken (by simp) d
    exact openBody_atVar p e ▸ Derivation.eqElim _ (eqSymm da) di
  · have dg : QProof Ω (order (.var 0) (.numeral k)) := under dh _
    exact .botElim (.impElim (refuteOrder a k hlt) (orderLeft da dg))

private theorem bounded_subst (p : BoundedFormula m) (e : Assignment m) :
    (p.Realize e → Nonempty (QProof [] (p.toFormula.subst (numerals (n := n) e)))) ∧
    (¬ p.Realize e → Nonempty (QProof [] (p.toFormula.subst (numerals (n := n) e)).neg)) := by
  classical
  induction p generalizing n with
  | bot =>
    simp only [BoundedFormula.Realize, BoundedFormula.toFormula, Formula.subst]
    exact ⟨False.elim, fun _ => ⟨.impIntro (.hyp (by simp))⟩⟩
  | equal s t =>
    simp only [BoundedFormula.Realize, BoundedFormula.toFormula, Formula.subst]
    constructor
    · intro h
      exact ⟨eqTrans (normalizeAt s e) (eqSymm (h.symm ▸ normalizeAt t e))⟩
    · intro h
      refine ⟨.impIntro ?_⟩
      exact .impElim (numeralNe _ _ h _)
        (eqTrans (eqSymm (normalizeAt s e)) (eqTrans (.hyp (by simp)) (normalizeAt t e)))
  | less s t =>
    simp only [BoundedFormula.Realize, BoundedFormula.toFormula, strictOrder_subst]
    constructor
    · intro h
      exact ⟨orderRight (eqSymm (normalizeAt t e))
        (orderLeft (eqSymm (normalizeAt s e)) (proveOrder _ _ h))⟩
    · intro h
      refine ⟨.impIntro ?_⟩
      exact .impElim (refuteOrder _ _ h)
        (orderRight (normalizeAt t e) (orderLeft (normalizeAt s e) (.hyp (by simp))))
  | imp p q hp hq =>
    simp only [BoundedFormula.Realize, BoundedFormula.toFormula, Formula.subst]
    constructor
    · intro h
      by_cases ht : p.Realize e
      · obtain ⟨d⟩ := (hq e).1 (h ht)
        exact ⟨.impIntro (under d _)⟩
      · obtain ⟨d⟩ := (hp e).2 ht
        exact ⟨.impIntro (.botElim (.impElim (under d _) (.hyp (by simp))))⟩
    · intro h
      obtain ⟨ht, hf⟩ := not_imp.mp h
      obtain ⟨dp⟩ := (hp e).1 ht
      obtain ⟨dq⟩ := (hq e).2 hf
      exact ⟨.impIntro (.impElim (under dq _) (.impElim (.hyp (by simp)) (under dp _)))⟩
  | conj p q hp hq =>
    simp only [BoundedFormula.Realize, BoundedFormula.toFormula, Formula.subst]
    constructor
    · rintro ⟨ht, hu⟩
      obtain ⟨dp⟩ := (hp e).1 ht
      obtain ⟨dq⟩ := (hq e).1 hu
      exact ⟨.conjIntro dp dq⟩
    · intro h
      by_cases ht : p.Realize e
      · obtain ⟨dq⟩ := (hq e).2 (fun hu => h ⟨ht, hu⟩)
        exact ⟨.impIntro (.impElim (under dq _) (.conjRight (.hyp List.mem_cons_self)))⟩
      · obtain ⟨dp⟩ := (hp e).2 ht
        exact ⟨.impIntro (.impElim (under dp _) (.conjLeft (.hyp List.mem_cons_self)))⟩
  | disj p q hp hq =>
    simp only [BoundedFormula.Realize, BoundedFormula.toFormula, Formula.subst]
    constructor
    · rintro (ht | hu)
      · obtain ⟨dp⟩ := (hp e).1 ht
        exact ⟨.disjLeft dp⟩
      · obtain ⟨dq⟩ := (hq e).1 hu
        exact ⟨.disjRight dq⟩
    · intro h
      obtain ⟨dp⟩ := (hp e).2 (fun ht => h (Or.inl ht))
      obtain ⟨dq⟩ := (hq e).2 (fun hu => h (Or.inr hu))
      exact ⟨.impIntro (.disjElim (.hyp List.mem_cons_self)
        (.impElim (under (under dp _) _) (.hyp List.mem_cons_self))
        (.impElim (under (under dq _) _) (.hyp List.mem_cons_self)))⟩
  | all t p ih =>
    simp only [BoundedFormula.Realize, BoundedFormula.toFormula, Formula.subst, subst_guard]
    constructor
    · intro h
      let Δ : Context (n + 1) := [order (.var 0) (t.subst (numerals e)).shift]
      have dg : QProof Δ (order (.var 0) (t.subst (numerals e))) := by
        rw [← term_numerals_shift]
        exact .hyp List.mem_cons_self
      obtain ⟨d⟩ := boundedCases p.toFormula e t dg (fun a ha => (ih (extend e a)).1 (h a ha))
      exact ⟨.allIntro (.impIntro d)⟩
    · intro h
      obtain ⟨a, hna⟩ := not_forall.mp h
      obtain ⟨ha, hp⟩ := not_imp.mp hna
      obtain ⟨d⟩ := (ih (extend e a)).2 hp
      let body : Formula (n + 1) :=
        .imp (order (.var 0) (t.subst (numerals e)).shift) (openBody p.toFormula e)
      have di : QProof [body.all] (body.inst (.numeral a)) :=
        .allElim (.hyp List.mem_cons_self) (.numeral a)
      have dt : QProof [body.all] (order (.numeral a) (t.subst (numerals e))) :=
        orderRight (eqSymm (normalizeAt t e)) (proveOrder a _ ha)
      change QProof [body.all] (.imp ((order (.var 0) (t.subst (numerals e)).shift).inst (.numeral a))
        ((openBody p.toFormula e).inst (.numeral a))) at di
      rw [inst_guard, openBody_atNumeral] at di
      exact ⟨.impIntro (.impElim (under d _) (.impElim di dt))⟩
  | ex t p ih =>
    simp only [BoundedFormula.Realize, BoundedFormula.toFormula, Formula.subst, subst_guard]
    let body : Formula (n + 1) :=
      .conj (order (.var 0) (t.subst (numerals e)).shift) (openBody p.toFormula e)
    constructor
    · rintro ⟨a, ha, hp⟩
      obtain ⟨d⟩ := (ih (extend e a)).1 hp
      refine ⟨Derivation.exIntro (φ := body) (.numeral a) ?_⟩
      change QProof [] (Formula.conj ((order (.var 0) (t.subst (numerals e)).shift).inst _)
        ((openBody p.toFormula e).inst _))
      rw [inst_guard, openBody_atNumeral]
      exact .conjIntro (orderRight (eqSymm (normalizeAt t e)) (proveOrder a _ ha)) d
    · intro h
      let Δ : Context (n + 1) := body :: ([body.ex] : Context n).map Formula.shift
      have db : QProof Δ body := .hyp (by simp [Δ])
      have dg : QProof Δ (order (.var 0) (t.subst (numerals e))) := by
        simpa only [← term_numerals_shift] using Derivation.conjLeft db
      obtain ⟨d⟩ := boundedCases (n := n) (p.toFormula.neg) e t dg
        (fun a ha => (ih (extend e a)).2 (fun hp => h ⟨a, ha, hp⟩))
      exact ⟨.impIntro (Derivation.exElim (φ := body) (.hyp List.mem_cons_self)
        (.impElim d (.conjRight db)))⟩

theorem bounded_numeralRefutable (p : BoundedFormula 1) : NumeralRefutable QAxiom p.toFormula := by
  intro k hk
  have he : numeralInstance p.toFormula k =
      p.toFormula.subst (numerals (n := 0) (extend Fin.elim0 k)) := by
    unfold numeralInstance Formula.inst
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => Fin.elim0 j) i
    rfl
  rw [he]
  exact (bounded_subst p (extend Fin.elim0 k)).2 fun h =>
    hk ((true_numeralInstance p.toFormula k).2 ((p.eval_toFormula _).2 h))

end Silmaril.Proofs.Logic.Arithmetic.Soundness
