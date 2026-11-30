module

public import Mathlib.Computability.Primrec.List
public import Silmaril.Logic.FirstOrder.FiniteModelCheck.Defs

public section

namespace Silmaril.Proofs.Logic.FirstOrder.FiniteModelCheck

open FirstOrder.Language Silmaril.Logic.FirstOrder.FiniteModelCheck

private theorem primrec_pow : Primrec₂ (fun a b : Nat => a ^ b) :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

private theorem primrec_testBit : Primrec₂ Nat.testBit :=
  (Primrec.eq.decide.comp
    (Primrec.nat_mod.comp (Primrec.nat_div.comp Primrec.fst
      (primrec_pow.comp (Primrec.const 2) Primrec.snd)) (Primrec.const 2))
    (Primrec.const 1)).of_eq fun _ => Nat.testBit_eq_decide_div_mod_eq.symm

private theorem primrec_sum {α : Type*} [Primcodable α] {k : Nat} (f : Fin k → α → Nat)
    (hf : ∀ i, Primrec (f i)) : Primrec (fun a => ∑ i, f i a) := by
  induction k with
  | zero => simpa using (Primrec.const (α := α) (0 : Nat))
  | succ k ih =>
    simp only [Fin.sum_univ_castSucc]
    exact Primrec.nat_add.comp (ih _ fun i => hf i.castSucc) (hf (Fin.last k))

private theorem primrec_list_all {α β : Type*} [Primcodable α] [Primcodable β]
    {xs : α → List β} {p : α → β → Bool} (hxs : Primrec xs) (hp : Primrec₂ p) :
    Primrec (fun a => (xs a).all (p a)) := by
  have h : PrimrecRel (fun b a => p a b = true) :=
    Primrec.eq.comp₂ (hp.comp₂ Primrec₂.right Primrec₂.left) (Primrec₂.const true)
  refine ((h.forall_mem_list.comp hxs Primrec.id).decide).of_eq fun a => ?_
  exact Bool.eq_iff_iff.mpr (by simp [List.all_eq_true])

private theorem primrec_list_any {α β : Type*} [Primcodable α] [Primcodable β]
    {xs : α → List β} {p : α → β → Bool} (hxs : Primrec xs) (hp : Primrec₂ p) :
    Primrec (fun a => (xs a).any (p a)) := by
  simp only [List.any_eq_not_all_not]
  exact Primrec.not.comp (primrec_list_all hxs (Primrec.not.comp₂ hp))

variable {σ : Signature}

/-- The numerical input contains the size, the table code, and the bound-variable values. -/
private abbrev Input := Nat × Nat × List Nat

private def input {n k : Nat} (code : Nat) (xs : Fin k → Fin n) : Input :=
  (n, code, List.ofFn fun i => (xs i).val)

private theorem input_snoc {n k : Nat} (code : Nat) (xs : Fin k → Fin n) (x : Fin n) :
    input code (Fin.snoc xs x) = (n, code, (input code xs).2.2 ++ [x.val]) := by
  simp only [input, List.ofFn_succ_last, Fin.snoc_castSucc, Fin.snoc_last]

private theorem term_primrec {k : Nat} (t : σ.language.Term (Empty ⊕ Fin k)) :
    ∃ f : Input → Nat, Primrec f ∧
      ∀ (n code : Nat) (xs : Fin k → Fin n), f (input code xs) =
        (evalTerm (Sum.elim default xs) t).val := by
  cases t with
  | func f _ => exact Empty.elim f
  | var a =>
    cases a with
    | inl a => exact a.elim
    | inr i =>
      refine ⟨fun a => a.2.2.getD i.val 0,
        (Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.snd) (Primrec.const i.val), ?_⟩
      intro n code xs
      simp [input, evalTerm, List.getD_eq_getElem?_getD, i.isLt]

/-- Each fixed formula admits a primitive-recursive computation on numerical inputs. The
computation agrees with the typed evaluator on assignments of the right length and range. -/
private theorem eval_primrec {k : Nat} (φ : σ.language.BoundedFormula Empty k) :
    ∃ f : Input → Bool, Primrec f ∧
      ∀ (n code : Nat) (xs : Fin k → Fin n),
        f (input code xs) = eval (interpretationOfCode σ n code) default φ xs := by
  induction φ with
  | falsum => exact ⟨fun _ => false, Primrec.const false, fun _ _ _ => rfl⟩
  | equal s t =>
    obtain ⟨fs, hfs, hs⟩ := term_primrec s
    obtain ⟨ft, hft, ht⟩ := term_primrec t
    refine ⟨fun a => fs a == ft a, Primrec.beq.comp hfs hft, ?_⟩
    intro n code xs
    rw [Bool.eq_iff_iff]
    simp only [hs, ht, eval, beq_iff_eq, Fin.ext_iff]
  | @rel k arity r ts =>
    obtain ⟨r, rfl⟩ := r
    choose f hf h using fun i => term_primrec (ts i)
    let offset (n : Nat) := ∑ i : Fin r.val, n ^ σ.arity (Fin.castLE r.isLt.le i)
    let tupleCode (a : Input) := ∑ i, f i a * a.1 ^ (i.val)
    have hOffset : Primrec offset :=
      primrec_sum _ fun _ => primrec_pow.comp Primrec.id (Primrec.const _)
    have hTuple : Primrec tupleCode :=
      primrec_sum _ fun i => Primrec.nat_mul.comp (hf i)
        (primrec_pow.comp Primrec.fst (Primrec.const i.val))
    refine ⟨fun a => a.2.1.testBit (offset a.1 + tupleCode a),
      primrec_testBit.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.nat_add.comp (hOffset.comp Primrec.fst) hTuple), ?_⟩
    intro n code xs
    change code.testBit (offset n + tupleCode (input code xs)) =
      code.testBit ((positionEquiv σ n ⟨r, fun i => evalTerm (Sum.elim default xs) (ts i)⟩).val)
    congr 1
    change offset n + tupleCode (input code xs) =
      (finSigmaFinEquiv (n := fun i => n ^ σ.arity i)
        ⟨r, finFunctionFinEquiv (fun i => evalTerm (Sum.elim default xs) (ts i))⟩).val
    rw [finSigmaFinEquiv_apply, finFunctionFinEquiv_apply]
    simp only [offset, tupleCode, h]
    rfl
  | imp p q ihp ihq =>
    obtain ⟨fp, hfp, hp⟩ := ihp
    obtain ⟨fq, hfq, hq⟩ := ihq
    exact ⟨fun a => !fp a || fq a, Primrec.or.comp (Primrec.not.comp hfp) hfq,
      fun n code xs => by simp only [hp, hq, eval]⟩
  | all p ih =>
    obtain ⟨f, hf, h⟩ := ih
    let extend (a : Input) (x : Nat) : Input := (a.1, a.2.1, a.2.2 ++ [x])
    have hExtend : Primrec₂ extend :=
      (Primrec.fst.comp Primrec.fst).pair
        ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
          (Primrec.list_concat.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd))
    refine ⟨fun a => (List.range a.1).all (fun x => f (extend a x)),
      primrec_list_all (Primrec.list_range.comp Primrec.fst) (hf.comp₂ hExtend), ?_⟩
    intro n code xs
    rw [eval, Bool.eq_iff_iff]
    simp only [List.all_eq_true, List.mem_range, List.mem_finRange, true_implies]
    constructor
    · intro hall x
      rw [← h, input_snoc]
      exact hall x.val x.isLt
    · intro hall x hx
      have hx' := hall (⟨x, hx⟩ : Fin n)
      rw [← h, input_snoc] at hx'
      exact hx'

theorem spectrumDecide_primrec (φ : σ.language.Sentence) : Primrec (spectrumDecide φ) := by
  obtain ⟨f, hf, h⟩ := eval_primrec φ
  have hCount : Primrec (positionCount σ) :=
    primrec_sum _ fun _ => primrec_pow.comp Primrec.id (Primrec.const _)
  have hBound : Primrec (fun n => 2 ^ positionCount σ n) :=
    primrec_pow.comp (Primrec.const 2) hCount
  have hCheck : Primrec₂ (fun n code => f (n, code, [])) :=
    hf.comp₂ (Primrec.fst.pair (Primrec.snd.pair (Primrec.const [])))
  refine (Primrec.and.comp (Primrec.nat_lt.decide.comp (Primrec.const 0) Primrec.id)
    (primrec_list_any (Primrec.list_range.comp hBound) hCheck)).of_eq fun n => ?_
  simp only [spectrumDecide, interpretations, List.any_map, Function.comp_def, evalSentence,
    ← h, input, List.ofFn_zero, id_eq]

end Silmaril.Proofs.Logic.FirstOrder.FiniteModelCheck
