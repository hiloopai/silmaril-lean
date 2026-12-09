module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompletePoly.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteDead.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.DeclBot.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.SubLaws.Defs
import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Thms
import Silmaril.Wasm.Wax.Full.Compile.Validate.Instr.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.Decl
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.DeclBot
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.Complete
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.CompleteTail
public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.CompleteDead
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.Link
import Silmaril.Wasm.Wax.Full.Compile.Validate.SubLaws.Thms

public section

/-! # Completeness for the judgement with bottom types, on `fragPL`

* `instrC_complete`/`seqC_complete`: for any predicate `p` whose instructions each preserve
  `Rel` (`StepRel`, from `CompleteDead`), the closure `fragC p` does, by one mutual
  structural induction. This is the induction of `CompleteDead`, with the flat step
  abstracted.
* `stepRel_fragD`: the flat instructions of `fragD` preserve `Rel` (`CompleteDead`).
* `stepRel_brTable`, `stepRel_returnCall*`: so do `br_table` and the tail calls.

There is no fuel. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate

open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Validate

/-- Instruction `i` preserves `Rel` in context `C`. -/
@[expose] def StepRel (C : Ctx) (i : BInstr) : Prop :=
  ∀ {ι ι' : Init} {a b : List Opd}, InstrB C ι i a b ι' → ∀ {pre : List Opd} {s : St},
    Rel C s ι (pre ++ a) → ∃ s', checkInstr C s i = .ok s' ∧ Rel C s' ι' (pre ++ b)

/-- The flat steps of `p` preserve `Rel` in every lawful context. -/
@[expose] def FlatOk (p : BInstr → Bool) : Prop :=
  ∀ {C : Ctx}, C.SubLaws → C.RefUp → ∀ {i : BInstr}, nested i = false → p i = true →
    StepRel C i

theorem fragC_flat {p : BInstr → Bool} {i : BInstr} (hn : nested i = false) :
    fragC p i = p i := by
  cases i <;> simp_all [nested, fragC]

/-- A context invariant kept when the labels change. -/
@[expose] def LabelClosed (P : Ctx → Prop) : Prop :=
  ∀ (C : Ctx) (ls : List (List BValType)), P C → P { C with labels := ls }

/-- The flat steps of `p` preserve `Rel` in every lawful context satisfying `P`. -/
@[expose] def FlatOkOn (P : Ctx → Prop) (p : BInstr → Bool) : Prop :=
  ∀ {C : Ctx}, C.SubLaws → C.RefUp → P C → ∀ {i : BInstr}, nested i = false → p i = true →
    StepRel C i

mutual

theorem instrCP_complete {P : Ctx → Prop} (hP : LabelClosed P) {p : BInstr → Bool}
    (hp : FlatOkOn P p) (i : BInstr) (hf : fragC p i = true) {C : Ctx} (L : C.SubLaws)
    (R : C.RefUp) (HP : P C) {ι ι' : Init}
    {a b : List Opd} (h : InstrB C ι i a b ι') {pre : List Opd} {s : St}
    (hr : Rel C s ι (pre ++ a)) :
    ∃ s', checkInstr C s i = .ok s' ∧ Rel C s' ι' (pre ++ b) := by
  cases hn : nested i
  · exact hp L R HP hn (by rwa [fragC_flat hn] at hf) h hr
  generalize hI : i = I at h hf hn
  cases h with
  | lift _ _ hs => subst hI; cases i <;> simp_all [nested, structured]
  | poly _ hp' _ _ => subst hI; cases i <;> simp_all [nested, stackPoly]
  | @block _ _ _ body ps rs _ _ hb hm hS =>
    cases hS with
    | intro hB hrs =>
      obtain ⟨s₁, h₁, hr₁⟩ := popTs_rel L R hr hm
      obtain ⟨s₂, h₂, hr₂⟩ := seqCP_complete hP hp body (by simpa [fragC] using hf)
        (subLaws_withLabel L rs) (refUp_withLabel R rs) (hP _ _ HP) hB (stOf_rel ps ι)
      have hfin : C.finish rs s₂ = .ok () :=
        finish_rel (subLaws_withLabel L rs) (refUp_withLabel R rs) hr₂ hrs
      have hst : ({ stk := ps.reverse.map .val, init := s₁.init } : St) = stOf ps ι := by
        rw [rel_init hr₁]; rfl
      refine ⟨s₁.push rs, ?_, push_rel hr₁ rs⟩
      simp only [checkInstr, bind, Except.bind, blockSig_of hb, h₁, hst, h₂, hfin, pure,
        Except.pure]
  | @loop _ _ _ body ps rs _ _ hb hm hS =>
    cases hS with
    | intro hB hrs =>
      obtain ⟨s₁, h₁, hr₁⟩ := popTs_rel L R hr hm
      obtain ⟨s₂, h₂, hr₂⟩ := seqCP_complete hP hp body (by simpa [fragC] using hf)
        (subLaws_withLabel L ps) (refUp_withLabel R ps) (hP _ _ HP) hB (stOf_rel ps ι)
      have hfin : C.finish rs s₂ = .ok () :=
        finish_rel (subLaws_withLabel L ps) (refUp_withLabel R ps) hr₂ hrs
      have hst : ({ stk := ps.reverse.map .val, init := s₁.init } : St) = stOf ps ι := by
        rw [rel_init hr₁]; rfl
      refine ⟨s₁.push rs, ?_, push_rel hr₁ rs⟩
      simp only [checkInstr, bind, Except.bind, blockSig_of hb, h₁, hst, h₂, hfin, pure,
        Except.pure]
  | @tryTable _ _ _ _ body ps rs _ _ hb hcs hm hS =>
    cases hS with
    | intro hB hrs =>
      obtain ⟨s₁, h₁, hr₁⟩ := popTs_rel L R hr hm
      obtain ⟨s₂, h₂, hr₂⟩ := seqCP_complete hP hp body (by simpa [fragC] using hf)
        (subLaws_withLabel L rs) (refUp_withLabel R rs) (hP _ _ HP) hB (stOf_rel ps ι)
      have hfin : C.finish rs s₂ = .ok () :=
        finish_rel (subLaws_withLabel L rs) (refUp_withLabel R rs) hr₂ hrs
      have hst : ({ stk := ps.reverse.map .val, init := s₁.init } : St) = stOf ps ι := by
        rw [rel_init hr₁]; rfl
      refine ⟨s₁.push rs, ?_, push_rel hr₁ rs⟩
      simp only [checkInstr, bind, Except.bind, blockSig_of hb, forM_catches_complete hcs, h₁,
        hst, h₂, hfin, pure, Except.pure]
  | @«if» _ _ _ t e ps rs _ _ _ hb hm hT hE =>
    simp only [fragC, Bool.and_eq_true] at hf
    obtain ⟨a₁, a₂, rfl, hm₁, hm₂⟩ := omatchesL_append_inv hm
    obtain ⟨o, rfl, ho⟩ := omatchesL_single_inv hm₂
    obtain ⟨s₀, h₀, hr₀⟩ := popT_rel L R (a := pre ++ a₁) (by simpa using hr) ho
    obtain ⟨s₁, h₁, hr₁⟩ := popTs_rel L R hr₀ hm₁
    have hst : ({ stk := ps.reverse.map .val, init := s₁.init } : St) = stOf ps ι := by
      rw [rel_init hr₁]; rfl
    cases hT with
    | intro hB₁ hrs₁ =>
    cases hE with
    | intro hB₂ hrs₂ =>
      obtain ⟨st, ht, hrt⟩ := seqCP_complete hP hp t hf.1
        (subLaws_withLabel L rs) (refUp_withLabel R rs) (hP _ _ HP) hB₁ (stOf_rel ps ι)
      obtain ⟨se, he, hre⟩ := seqCP_complete hP hp e hf.2
        (subLaws_withLabel L rs) (refUp_withLabel R rs) (hP _ _ HP) hB₂ (stOf_rel ps ι)
      have hft : C.finish rs st = .ok () :=
        finish_rel (subLaws_withLabel L rs) (refUp_withLabel R rs) hrt hrs₁
      have hfe : C.finish rs se = .ok () :=
        finish_rel (subLaws_withLabel L rs) (refUp_withLabel R rs) hre hrs₂
      refine ⟨s₁.push rs, ?_, push_rel hr₁ rs⟩
      simp only [checkInstr, bind, Except.bind, blockSig_of hb, h₀, h₁, hst, ht, hft, he, hfe,
        pure, Except.pure]
  | «try» hb hm hS hc ha =>
    rename_i bt body cs ca ps rs _
    simp only [fragC, Bool.and_eq_true] at hf
    cases hS with
    | intro hB hrs =>
      obtain ⟨s₁, h₁, hr₁⟩ := popTs_rel L R hr hm
      obtain ⟨s₂, h₂, hr₂⟩ := seqCP_complete hP hp body hf.1.1
        (subLaws_withLabel L rs) (refUp_withLabel R rs) (hP _ _ HP) hB (stOf_rel ps ι)
      have hfin : C.finish rs s₂ = .ok () :=
        finish_rel (subLaws_withLabel L rs) (refUp_withLabel R rs) hr₂ hrs
      have hst : ({ stk := ps.reverse.map .val, init := ι } : St) = stOf ps ι := rfl
      have hcs := catchesCP_complete hP hp cs hf.1.2 L R HP hc
      have hi : s₁.init = ι := rel_init hr₁
      refine ⟨s₁.push rs, ?_, push_rel hr₁ rs⟩
      cases ha with
      | none =>
        simp only [checkInstr, bind, Except.bind, blockSig_of hb, h₁, hst, h₂, hfin, hi, hcs,
          pure, Except.pure]
      | some hh =>
        rename_i h _
        cases hh with
        | intro hB' hrs' =>
          simp only [fragCO] at hf
          have hst' : ({ init := ι } : St) = stOf [] ι := rfl
          obtain ⟨s₃, h₃, hr₃⟩ := seqCP_complete hP hp h hf.2
            (subLaws_withLabel L rs) (refUp_withLabel R rs) (hP _ _ HP) hB' (stOf_rel [] ι)
          have hfin' : C.finish rs s₃ = .ok () :=
            finish_rel (subLaws_withLabel L rs) (refUp_withLabel R rs) hr₃ hrs'
          simp only [checkInstr, bind, Except.bind, blockSig_of hb, h₁, hst, h₂, hfin, hi, hcs,
            hst', h₃, hfin', pure, Except.pure]
  | selectBot => simp [nested] at hn
  | refAsNonNullBot => simp [nested] at hn
  | brTable => simp [nested] at hn
  | brOnNonNullBot => simp [nested] at hn
  | externConvertAnyBot => simp [nested] at hn
  | anyConvertExternBot => simp [nested] at hn
  | brOnNullBot => simp [nested] at hn
termination_by 2 * sizeOf i + 1
decreasing_by
  all_goals first
    | (simp_wf; subst hI; simp; omega)
    | (subst_vars; exact Nat.lt_succ_of_le (Nat.mul_le_mul_left 2 (try_sizeOf_le _ _ _ _ _)))

theorem seqCP_complete {P : Ctx → Prop} (hP : LabelClosed P) {p : BInstr → Bool}
    (hp : FlatOkOn P p) (l : List BInstr) (hf : fragCL p l = true) {C : Ctx} (L : C.SubLaws)
    (R : C.RefUp) (HP : P C) {ι ι' : Init}
    {a c : List Opd} (h : SeqB C ι l a c ι') {s : St} (hr : Rel C s ι a) :
    ∃ s', checkSeq C s l = .ok s' ∧ Rel C s' ι' c := by
  generalize hI : l = I at h hf
  cases h with
  | nil => exact ⟨s, by rw [checkSeq]; rfl, hr⟩
  | @cons _ _ _ _ i is pre a₁ b _ hi hr' =>
    simp only [fragCL, Bool.and_eq_true] at hf
    obtain ⟨s₁, h₁, hr₁⟩ := instrCP_complete hP hp i hf.1 L R HP hi hr
    obtain ⟨s₂, h₂, hr₂⟩ := seqCP_complete hP hp is hf.2 L R HP hr' hr₁
    exact ⟨s₂, by rw [checkSeq_cons, h₁]; exact h₂, hr₂⟩
termination_by 2 * sizeOf l + 1
decreasing_by
  all_goals first
    | (simp_wf; subst hI; simp; omega)
    | (subst_vars; exact Nat.lt_succ_of_le (Nat.mul_le_mul_left 2 (try_sizeOf_le _ _ _ _ _)))

/-- The `catch` handlers of a legacy `try` pass. -/
theorem catchesCP_complete {P : Ctx → Prop} (hP : LabelClosed P) {p : BInstr → Bool}
    (hp : FlatOkOn P p) (cs : List (Spelling.binary.Idx × List BInstr)) (hf : fragCC p cs = true)
    {C : Ctx}
    (L : C.SubLaws) (R : C.RefUp) (HP : P C) {rs : List BValType} {ι : Init}
    (h : CatchesB C rs ι cs) : checkCatches C rs ι cs = .ok () := by
  generalize hI : cs = I at h hf
  cases h with
  | nil => rfl
  | @cons _ _ _ t hd cs' ps _ ht hh hr' =>
    simp only [fragCC, Bool.and_eq_true] at hf
    cases hh with
    | intro hB hrs =>
      obtain ⟨s₂, h₂, hr₂⟩ := seqCP_complete hP hp hd hf.1
        (subLaws_withLabel L rs) (refUp_withLabel R rs) (hP _ _ HP) hB (stOf_rel ps ι)
      have hfin : C.finish rs s₂ = .ok () :=
        finish_rel (subLaws_withLabel L rs) (refUp_withLabel R rs) hr₂ hrs
      have hrest := catchesCP_complete hP hp cs' hf.2 L R HP hr'
      have hst : ({ stk := ps.reverse.map .val, init := ι } : St) = stOf ps ι := rfl
      simp only [checkCatches, Ctx.exnTag, ht, bind, Except.bind, pure, Except.pure, hst, h₂,
        hfin, hrest]
termination_by 2 * sizeOf (Instr.try (R := Spelling.binary) () none [] cs none)
decreasing_by
  all_goals first
    | (simp_wf; subst hI; simp; omega)
    | (subst_vars; exact Nat.lt_succ_of_le (Nat.mul_le_mul_left 2 (try_sizeOf_le _ _ _ _ _)))

end

theorem instrC_complete {p : BInstr → Bool} (hp : FlatOk p) (i : BInstr)
    (hf : fragC p i = true) {C : Ctx} (L : C.SubLaws) (R : C.RefUp) {ι ι' : Init}
    {a b : List Opd} (h : InstrB C ι i a b ι') {pre : List Opd} {s : St}
    (hr : Rel C s ι (pre ++ a)) :
    ∃ s', checkInstr C s i = .ok s' ∧ Rel C s' ι' (pre ++ b) :=
  instrCP_complete (P := fun _ => True) (fun _ _ _ => trivial) (fun L R _ => hp L R) i hf L R
    trivial h hr

theorem seqC_complete {p : BInstr → Bool} (hp : FlatOk p) (l : List BInstr)
    (hf : fragCL p l = true) {C : Ctx} (L : C.SubLaws) (R : C.RefUp) {ι ι' : Init}
    {a c : List Opd} (h : SeqB C ι l a c ι') {s : St} (hr : Rel C s ι a) :
    ∃ s', checkSeq C s l = .ok s' ∧ Rel C s' ι' c :=
  seqCP_complete (P := fun _ => True) (fun _ _ _ => trivial) (fun L R _ => hp L R) l hf L R
    trivial h hr

/-! ## Flat steps -/

theorem fragD_of_flat {i : BInstr} (hn : nested i = false) (h : fragF1 i = true ∨ termPoly i = true) :
    fragD i = true := by
  cases i <;> simp_all [nested, fragD]

/-- The flat instructions of `fragD` preserve `Rel` (`CompleteDead`). -/
theorem stepRel_fragD {C : Ctx} (L : C.SubLaws) (R : C.RefUp) {i : BInstr}
    (hn : nested i = false) (h : fragF1 i = true ∨ termPoly i = true) : StepRel C i :=
  fun hi _ _ hr => instrD_complete i (fragD_of_flat hn h) L R hi hr

section Poly

variable {C : Ctx} (L : C.SubLaws) (R : C.RefUp)

include L R in
theorem omatches_sub {o : Opd} {t t' : BValType} (h : C.OMatches o t) (hs : C.sub t t' = true) :
    C.OMatches o t' := by
  cases o with
  | bot => trivial
  | botRef => obtain ⟨r, rfl⟩ := h; exact R r t' hs
  | val u => exact matches_trans L h (.inr hs)

include L R in
theorem omatchesL_subs : ∀ {a : List Opd} {ts ts' : List BValType}, C.OMatchesL a ts →
    C.subs ts ts' = true → C.OMatchesL a ts'
  | [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, ⟨h₁, h₂⟩, hs => by
    simp only [Ctx.subs, Bool.and_eq_true] at hs
    exact ⟨omatches_sub L R h₁ hs.1, omatchesL_subs h₂ hs.2⟩
  | [], [], _ :: _, _, hs | _ :: _, _ :: _, [], _, hs => by simp [Ctx.subs] at hs
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => h.elim

omit L R in
theorem omatchesL_length : ∀ {a : List Opd} {ts : List BValType}, C.OMatchesL a ts →
    a.length = ts.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, h⟩ => by simp [omatchesL_length h]
  | [], _ :: _, h | _ :: _, [], h => h.elim

omit L R in
theorem brTable_loop_ok {s₀ : St} {Ld : List BValType} :
    ∀ {ls : List Nat}, (∀ l ∈ ls, ∃ L s₂, C.labels[l]? = some L ∧ L.length = Ld.length ∧
      C.popTs L s₀ = .ok s₂) →
      (forIn ls PUnit.unit fun l (_ : PUnit) => do
          let L ← C.label l
          if (L.length != Ld.length) = true then do
              bad "br_table labels differ in arity"
              let _ ← C.popTs L s₀
              pure (ForInStep.yield PUnit.unit)
            else do
              let _ ← C.popTs L s₀
              pure (ForInStep.yield PUnit.unit) : BM PUnit) = .ok PUnit.unit
  | [], _ => rfl
  | l :: ls, h => by
    obtain ⟨L, s₂, hl, hlen, hp⟩ := h l (by simp)
    rw [List.forIn_cons]
    simp only [Ctx.label, hl, hlen, bne_self_eq_false, hp, bind, Except.bind, pure,
      Except.pure, Bool.false_eq_true, ↓reduceIte]
    exact brTable_loop_ok fun l' hl' => h l' (by simp [hl'])

include L R in
theorem brTable_rel {ls : List Nat} {d : Nat} {ι : Init} {a' : List Opd} {c : Opd}
    {pre : List Opd} {s : St} (hr : Rel C s ι (pre ++ a' ++ [c])) (hc : C.OMatches c .i32)
    (hl : ∀ l ∈ d :: ls, ∃ L, C.labels[l]? = some L ∧ C.OMatchesL a' L) :
    ∃ s', checkInstr C s (.brTable ls d) = .ok s' ∧ ∀ b, Rel C s' ι b := by
  obtain ⟨s₁, h₁, hr₁⟩ := popT_rel L R hr hc
  obtain ⟨Ld, hd, hmd⟩ := hl d (by simp)
  obtain ⟨s₂, h₂, hr₂⟩ := popTs_rel L R hr₁ hmd
  have hloop := brTable_loop_ok (C := C) (s₀ := s₁) (Ld := Ld) (ls := ls) fun l hl' => by
    obtain ⟨L', hL, hm'⟩ := hl l (by simp [hl'])
    obtain ⟨s₃, h₃, -⟩ := popTs_rel L R hr₁ hm'
    exact ⟨L', s₃, hL, by rw [← omatchesL_length hm', omatchesL_length hmd], h₃⟩
  refine ⟨s₂.kill, ?_, kill_rel (rel_init hr₂)⟩
  simp only [Ctx.label, bind, Except.bind, pure, Except.pure] at hloop
  simp only [checkInstr, checkFlat, bind, Except.bind, h₁, Ctx.label, hd, pure, Except.pure]
  rw [hloop]
  simp [h₂]

include L R in
/-- **A stack-polymorphic step** (`InstrT` rule) from a state at least as precise as its
operand types: the checker leaves a polymorphic stack. -/
theorem poly_rel {i : BInstr} (hp : stackPoly i = true) {ι ι' : Init} {a b : List BValType}
    (hT : InstrT C ι i a b ι') {a' pre : List Opd} (hm : C.OMatchesL a' a) {s : St}
    (h : Rel C s ι (pre ++ a')) :
    ∃ s', checkInstr C s i = .ok s' ∧ ∀ b', Rel C s' ι' b' := by
  by_cases htp : termPoly i = true
  · exact term_rel L R htp hT hm h
  cases hT
  case ext hT =>
    exact absurd (inScope_iff.mpr (hasType_inScope hT)) (by cases i <;> simp_all [stackPoly, inScope])
  case plain hs _ => exact absurd hs (by cases i <;> simp_all [stackPoly, plainScope])
  case brTable ls d Ls a₀ hl =>
    obtain ⟨x, y, rfl, hx, hy⟩ := omatchesL_append_inv hm
    obtain ⟨c, rfl, hc⟩ := omatchesL_single_inv hy
    obtain ⟨x₁, x₂, rfl, -, hx₂⟩ := omatchesL_append_inv hx
    refine brTable_rel L R (pre := pre ++ x₁) (by simpa using h) hc fun l hl' => ?_
    obtain ⟨L', hL', hs⟩ := hl l hl'
    exact ⟨L', hL', omatchesL_subs L R hx₂ hs⟩
  case returnCall f ps rs a₀ hf hr =>
    obtain ⟨x₁, x₂, rfl, -, hx₂⟩ := omatchesL_append_inv hm
    obtain ⟨s₁, h₁, hr₁⟩ := popTs_rel L R (a := pre ++ x₁) (by simpa using h) hx₂
    exact ⟨s₁.kill, by simp [checkInstr, checkFlat, hf, hr, h₁, bind, Except.bind, pure,
      Except.pure], kill_rel (rel_init hr₁)⟩
  case returnCallRef x ps rs a₀ hf hr =>
    obtain ⟨x₁, x₂, rfl, -, hx₂⟩ := omatchesL_append_inv (x := a₀) (y := ps ++ [refNullTo x])
      (by simpa using hm)
    obtain ⟨s₁, h₁, hr₁⟩ := popTs_rel L R (a := pre ++ x₁) (by simpa using h) hx₂
    exact ⟨s₁.kill, by simp [checkInstr, checkFlat, hf, hr, h₁, bind, Except.bind, pure,
      Except.pure], kill_rel (rel_init hr₁)⟩
  case returnCallIndirect tb tu tt ps rs a₀ htb hft hf hr =>
    obtain ⟨x₁, x₂, rfl, -, hx₂⟩ := omatchesL_append_inv (x := a₀)
      (y := ps ++ [addrVal tt.limits.addressType]) (by simpa using hm)
    obtain ⟨s₁, h₁, hr₁⟩ := popTs_rel L R (a := pre ++ x₁) (by simpa using h) hx₂
    exact ⟨s₁.kill, by simp [checkInstr, checkFlat, htb, hft, hf, hr, h₁, bind, Except.bind,
      pure, Except.pure], kill_rel (rel_init hr₁)⟩
  all_goals simp_all [stackPoly, termPoly]

include L R in
/-- `br_table`, `return_call`, `return_call_ref` and `return_call_indirect` preserve `Rel`. -/
theorem stepRel_poly {i : BInstr} (hp : stackPoly i = true) : StepRel C i := by
  intro ι ι' a b h pre s hr
  generalize hI : i = I at h hp
  cases h with
  | lift hT hm _ => obtain ⟨s', hc, hk⟩ := poly_rel L R hp hT hm hr; exact ⟨s', hc, hk _⟩
  | poly hT _ hm _ => obtain ⟨s', hc, hk⟩ := poly_rel L R hp hT hm hr; exact ⟨s', hc, hk _⟩
  | brTable hl c hc pre' b' =>
    obtain ⟨s', hc', hk⟩ := brTable_rel L R (pre := pre ++ pre') (by simpa using hr) hc hl
    exact ⟨s', hc', hk _⟩
  | _ => simp [stackPoly] at hp

end Poly

theorem flatOk_polyFlat : FlatOk polyFlat := by
  intro C L R i hn hp
  simp only [polyFlat, Bool.or_eq_true] at hp
  rcases hp with h | h
  · exact stepRel_fragD L R hn (.inl h)
  · exact stepRel_poly L R h

/-! ## Bodies -/

/-- **Body completeness for `BodyB`** on the closure of any flat predicate whose steps
preserve `Rel`. -/
theorem checkBody_completeC {p : BInstr → Bool} (hp : FlatOk p) {C : Ctx} (L : C.SubLaws)
    (R : C.RefUp) {n : Nat} {body : List BInstr} (hf : fragCL p body = true)
    (h : BodyB C n body) : checkBody C n body = .ok () := by
  obtain ⟨ι', hs⟩ := h
  have L' : ({ C with labels := [C.returns] } : Ctx).SubLaws := ⟨L.1, L.2, L.3, L.4, L.5⟩
  have R' : ({ C with labels := [C.returns] } : Ctx).RefUp := fun r t h => R r t h
  cases hs with
  | intro hS hm =>
    obtain ⟨s, hc, hr⟩ := seqC_complete hp body hf L' R' hS
      (s := { init := Array.ofFn (n := C.locals.size) (·.1 < n) }) (stOf_rel [] _)
    have hfin : ({ C with labels := [C.returns] } : Ctx).finish C.returns s = .ok () :=
      finish_rel L' R' hr hm
    simp only [checkBody, uncovered?_eq_none]
    simp only [bind, Except.bind, hc, hfin]

/-- `checkBody_completeC` under a context invariant `P` kept when the labels change. -/
theorem checkBody_completeCP {P : Ctx → Prop} (hP : LabelClosed P) {p : BInstr → Bool}
    (hp : FlatOkOn P p) {C : Ctx} (L : C.SubLaws) (R : C.RefUp) (HP : P C) {n : Nat}
    {body : List BInstr} (hf : fragCL p body = true) (h : BodyB C n body) :
    checkBody C n body = .ok () := by
  obtain ⟨ι', hs⟩ := h
  have L' : ({ C with labels := [C.returns] } : Ctx).SubLaws := ⟨L.1, L.2, L.3, L.4, L.5⟩
  have R' : ({ C with labels := [C.returns] } : Ctx).RefUp := fun r t h => R r t h
  cases hs with
  | intro hS hm =>
    obtain ⟨s, hc, hr⟩ := seqCP_complete hP hp body hf L' R' (hP _ _ HP) hS
      (s := { init := Array.ofFn (n := C.locals.size) (·.1 < n) }) (stOf_rel [] _)
    have hfin : ({ C with labels := [C.returns] } : Ctx).finish C.returns s = .ok () :=
      finish_rel L' R' hr hm
    simp only [checkBody, uncovered?_eq_none]
    simp only [bind, Except.bind, hc, hfin]

theorem checkBody_completeP {C : Ctx} (L : C.SubLaws) (R : C.RefUp) {n : Nat}
    {body : List BInstr} (hf : fragPL body = true) (h : BodyB C n body) :
    checkBody C n body = .ok () :=
  checkBody_completeC flatOk_polyFlat L R hf h

/-! ## The fragment: between `fragDL` and `fragF3` -/

mutual

theorem fragF3_of_fragP (i : BInstr) (h : fragC polyFlat i = true) : fragF3 i = true := by
  generalize hI : i = I at h ⊢
  cases I
  all_goals first
    | (simp_all [fragC, polyFlat, stackPoly, fragF3, fragF3Flat, fragF1, fragF0, inScope,
        plainScope]; done)
    | skip
  case block _ _ b =>
    simp only [fragC, fragF3] at h ⊢; exact fragF3L_of_fragPL b h
  case loop _ _ b =>
    simp only [fragC, fragF3] at h ⊢; exact fragF3L_of_fragPL b h
  case «if» _ _ t e =>
    simp only [fragC, fragF3, Bool.and_eq_true] at h ⊢
    exact ⟨fragF3L_of_fragPL t h.1, fragF3L_of_fragPL e h.2⟩
  case tryTable _ _ _ b =>
    simp only [fragC, fragF3] at h ⊢; exact fragF3L_of_fragPL b h
  case «try» _ _ b cs ca =>
    simp only [fragC, fragF3, Bool.and_eq_true] at h ⊢
    refine ⟨⟨fragF3L_of_fragPL b h.1.1, fragF3C_of_fragPC cs h.1.2⟩, ?_⟩
    cases ca with
    | none => rfl
    | some c => simp only [fragCO, fragF3O] at h ⊢; exact fragF3L_of_fragPL c h.2
termination_by 2 * sizeOf i + 1
decreasing_by
  all_goals first
    | (simp_wf; subst hI; simp; omega)
    | (subst_vars; exact Nat.lt_succ_of_le (Nat.mul_le_mul_left 2 (try_sizeOf_le _ _ _ _ _)))

theorem fragF3L_of_fragPL (l : List BInstr) (h : fragCL polyFlat l = true) :
    fragF3L l = true := by
  generalize hI : l = I at h ⊢
  cases I with
  | nil => rfl
  | cons i is =>
    simp only [fragCL, fragF3L, Bool.and_eq_true] at h ⊢
    exact ⟨fragF3_of_fragP i h.1, fragF3L_of_fragPL is h.2⟩
termination_by 2 * sizeOf l + 1
decreasing_by
  all_goals first
    | (simp_wf; subst hI; simp; omega)
    | (subst_vars; exact Nat.lt_succ_of_le (Nat.mul_le_mul_left 2 (try_sizeOf_le _ _ _ _ _)))

theorem fragF3C_of_fragPC (cs : List (Spelling.binary.Idx × List BInstr))
    (h : fragCC polyFlat cs = true) : fragF3C cs = true := by
  generalize hI : cs = I at h ⊢
  cases I with
  | nil => rfl
  | cons c cs' =>
    obtain ⟨t, b⟩ := c
    simp only [fragCC, fragF3C, Bool.and_eq_true] at h ⊢
    exact ⟨fragF3L_of_fragPL b h.1, fragF3C_of_fragPC cs' h.2⟩
termination_by 2 * sizeOf (Instr.try (R := Spelling.binary) () none [] cs none)
decreasing_by
  all_goals first
    | (simp_wf; subst hI; simp; omega)
    | (subst_vars; exact Nat.lt_succ_of_le (Nat.mul_le_mul_left 2 (try_sizeOf_le _ _ _ _ _)))

end

mutual

theorem fragP_of_fragD (i : BInstr) (h : fragD i = true) : fragC polyFlat i = true := by
  generalize hI : i = I at h ⊢
  cases I
  all_goals first
    | (simp_all [fragC, fragD, polyFlat, termPoly, stackPoly, fragF1, fragF0, inScope,
        plainScope]; done)
    | skip
  case block _ _ b =>
    simp only [fragC, fragD] at h ⊢; exact fragPL_of_fragDL b h
  case loop _ _ b =>
    simp only [fragC, fragD] at h ⊢; exact fragPL_of_fragDL b h
  case «if» _ _ t e =>
    simp only [fragC, fragD, Bool.and_eq_true] at h ⊢
    exact ⟨fragPL_of_fragDL t h.1, fragPL_of_fragDL e h.2⟩
  case tryTable _ _ _ b =>
    simp only [fragC, fragD] at h ⊢; exact fragPL_of_fragDL b h
termination_by sizeOf i
decreasing_by all_goals (simp_wf; subst hI; simp; omega)

theorem fragPL_of_fragDL (l : List BInstr) (h : fragDL l = true) :
    fragCL polyFlat l = true := by
  generalize hI : l = I at h ⊢
  cases I with
  | nil => rfl
  | cons i is =>
    simp only [fragCL, fragDL, Bool.and_eq_true] at h ⊢
    exact ⟨fragP_of_fragD i h.1, fragPL_of_fragDL is h.2⟩
termination_by sizeOf l
decreasing_by all_goals (simp_wf; subst hI; simp; omega)

end

/-! ## Modules -/

/-- **The module verdict, characterized by `BodyB`** when every body is in `fragPL`. -/
theorem checkModule_ok_iff_bodyP {m : Module} {cd : Bool}
    (hF : ∀ c ∈ m.code, fragPL c.body = true) :
    checkModule m cd = .ok ↔
      (cd = true ∨ Proposal.customDescriptors ∉ m.proposals) ∧
      checkTypes m.types = .ok () ∧ checkDecls m (moduleCtx m cd) = .ok () ∧
      ∀ p ∈ m.code.zipIdx, CodeTypedB m cd p := by
  constructor
  · intro h
    obtain ⟨hp, hcov⟩ := checkModule_ok_iff.mp h
    obtain ⟨u, ht, h'⟩ := bind_ok hcov
    obtain ⟨v, hd, hc⟩ := bind_ok h'
    refine ⟨hp, by cases u; exact ht, by cases v; exact hd, fun p hp' => ?_⟩
    have hcode := checkCodes_mem hc p hp'
    obtain ⟨ps, rs, hft, hb⟩ := checkCode_body hcode
    exact ⟨ps, rs, hft, checkCode_locals hcode,
      checkBody_sound (fragF3L_of_fragPL _ (hF p.1 (mem_of_zipIdx hp'))) hb⟩
  · rintro ⟨hp, ht, hd, hb⟩
    have L := moduleCtx_subLaws (cd := cd) (checkTypes_wf ht)
    have R := moduleCtx_refUp m cd
    have hc : checkCodes m (moduleCtx m cd) m.code.zipIdx = .ok () :=
      checkCodes_of_mem fun p hp' => by
        obtain ⟨ps, rs, hft, hl, hB⟩ := hb p hp'
        exact checkCode_of_body hft hl
          (checkBody_completeP (subLaws_body L _ _) (refUp_body R _ _)
            (hF p.1 (mem_of_zipIdx hp')) hB)
    rw [checkModule_ok_iff]
    refine ⟨hp, ?_⟩
    simp only [checkCovered, ht, hd, hc, bind, Except.bind]

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate
