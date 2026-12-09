module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteNest.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.DeclBot.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.SubLaws.Defs
import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Thms
import Silmaril.Wasm.Wax.Full.Compile.Validate.Instr.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.Decl
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.DeclBot
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.Complete
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.CompleteTail
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.Link
import Silmaril.Wasm.Wax.Full.Compile.Validate.SubLaws.Thms

public section

/-! # Completeness for the judgement with bottom types, on `fragNT`

One mutual structural induction over the syntax:

* `instrN_complete`: a `fragN` instruction typed by `InstrB` from value operands is accepted
  from any reachable stack matching them, and its results are value operands. For a
  structured instruction the body is a `fragNT` sequence, which may end in a terminator.
* `seqN_complete`: a `fragNT` sequence typed by `SeqB` from value operands is accepted. The
  checker either ends on a reachable stack matching value results, or (after a final
  terminator) on a polymorphic stack.

There is no fuel and no size or depth bound. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate

open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Validate

theorem fragN_flat {i : BInstr} (hs : structured i = false) (h : fragN i = true) :
    fragF1 i = true := by
  cases i <;> simp_all [structured, fragN]

theorem stackPoly_of_fragN {i : BInstr} (h : fragN i = true) : stackPoly i = false := by
  cases i <;> simp_all [fragN, fragF1, fragF0, stackPoly, inScope, plainScope]

theorem fragNT_cons {i : BInstr} {is : List BInstr} (h : fragNT (i :: is) = true) :
    (fragN i = true ∧ fragNT is = true) ∨ (termPoly i = true ∧ is = []) := by
  cases is with
  | nil =>
    simp only [fragNT, Bool.or_eq_true] at h
    rcases h with h | h
    · exact .inl ⟨h, rfl⟩
    · exact .inr ⟨h, rfl⟩
  | cons j is =>
    simp only [fragNT, Bool.and_eq_true] at h
    exact .inl h

/-- The checker's end state for a sequence: reachable and matching value results, or
polymorphic. -/
def SeqEnd (C : Ctx) (ι' : Init) (c : List Opd) (s : St) : Prop :=
  (∃ ys ys₀, c = ys.map .val ∧ s = stOf ys₀ ι' ∧ C.MatchesL ys₀ ys) ∨ ∃ s' : St, s = s'.kill

/-- A body whose end state is a `SeqEnd` for operand types matching the results passes
`finish`. -/
theorem finish_seqEnd {C : Ctx} (L : C.SubLaws) {lbl rs : List BValType} {ι' : Init}
    {c : List Opd} {s : St} (he : SeqEnd (C.withLabel lbl) ι' c s)
    (hm : (C.withLabel lbl).OMatchesL c rs) : C.finish rs s = .ok () := by
  rcases he with ⟨ys, ys₀, rfl, rfl, hy⟩ | ⟨s', rfl⟩
  · exact finish_complete L (matchesL_withLabel
      (matchesL_trans (subLaws_withLabel L lbl) hy (omatchesL_val hm)))
  · exact finish_kill C rs s'

mutual

theorem instrN_complete (i : BInstr) (hf : fragN i = true) {C : Ctx} (L : C.SubLaws)
    {ι ι' : Init} {a a₀ pre₀ : List BValType} {b' : List Opd}
    (h : InstrB C ι i (a.map .val) b' ι') (hm : C.MatchesL a₀ a) :
    ∃ b b₀, b' = b.map .val ∧
      checkInstr C (stOf (pre₀ ++ a₀) ι) i = .ok (stOf (pre₀ ++ b₀) ι') ∧ C.MatchesL b₀ b := by
  generalize hA : a.map Opd.val = A at h
  generalize hI : i = I at h hf
  cases h with
  | lift hT hm' hs =>
    subst hA
    obtain ⟨b₀, hc, hb⟩ :=
      step_principal L (fragN_flat hs hf) hT (matchesL_trans L hm (omatchesL_val hm'))
    exact ⟨_, b₀, rfl, hc, hb⟩
  | poly _ hp _ _ => rw [stackPoly_of_fragN hf] at hp; cases hp
  | selectBot o₁ o₂ c _ _ _ hb =>
    rcases hb with hb | hb
    · exact (val_ne_bot (o := o₁) (by rw [hA]; simp) (.inl hb)).elim
    · exact (val_ne_bot (o := o₂) (by rw [hA]; simp) (.inl hb)).elim
  | refAsNonNullBot o ho => exact (val_ne_bot (o := o) (by rw [hA]; simp) ho).elim
  | brTable => simp [fragN, fragF1, fragF0, inScope, plainScope] at hf
  | «try» => simp [fragN, fragF1, fragF0, inScope, plainScope] at hf
  | brOnNonNullBot _ _ _ o ho => exact (val_ne_bot (o := o) (by rw [hA]; simp) ho).elim
  | externConvertAnyBot o ho => exact (val_ne_bot (o := o) (by rw [hA]; simp) ho).elim
  | anyConvertExternBot o ho => exact (val_ne_bot (o := o) (by rw [hA]; simp) ho).elim
  | brOnNullBot _ _ o ho => exact (val_ne_bot (o := o) (by rw [hA]; simp) ho).elim
  | @block _ _ _ body ps rs _ _ hb hm' hS =>
    subst hA
    cases hS with
    | intro hB hr =>
      obtain ⟨s, hc, he⟩ := seqN_complete body (by simpa [fragN] using hf)
        (subLaws_withLabel L rs) hB (matchesL_refl _ ps)
      refine ⟨rs, rs, rfl, ?_, matchesL_refl C _⟩
      simp only [checkInstr, bind, Except.bind, blockSig_of hb,
        popTs_complete L.refl (matchesL_trans L hm (omatchesL_val hm'))]
      simp only [stOf_init, hc, finish_seqEnd L he hr, pure, Except.pure, push_stOf]
  | @loop _ _ _ body ps rs _ _ hb hm' hS =>
    subst hA
    cases hS with
    | intro hB hr =>
      obtain ⟨s, hc, he⟩ := seqN_complete body (by simpa [fragN] using hf)
        (subLaws_withLabel L ps) hB (matchesL_refl _ ps)
      refine ⟨rs, rs, rfl, ?_, matchesL_refl C _⟩
      simp only [checkInstr, bind, Except.bind, blockSig_of hb,
        popTs_complete L.refl (matchesL_trans L hm (omatchesL_val hm'))]
      simp only [stOf_init, hc, finish_seqEnd L he hr, pure, Except.pure, push_stOf]
  | @tryTable _ _ _ _ body ps rs _ _ hb hcs hm' hS =>
    subst hA
    cases hS with
    | intro hB hr =>
      obtain ⟨s, hc, he⟩ := seqN_complete body (by simpa [fragN] using hf)
        (subLaws_withLabel L rs) hB (matchesL_refl _ ps)
      refine ⟨rs, rs, rfl, ?_, matchesL_refl C _⟩
      simp only [checkInstr, bind, Except.bind, blockSig_of hb, forM_catches_complete hcs,
        popTs_complete L.refl (matchesL_trans L hm (omatchesL_val hm'))]
      simp only [stOf_init, hc, finish_seqEnd L he hr, pure, Except.pure, push_stOf]
  | @«if» _ _ _ t e ps rs _ _ _ hb hm' hT hE =>
    subst hA
    simp only [fragN, Bool.and_eq_true] at hf
    obtain ⟨a₁, c, rfl, h₁, hc⟩ := matchesL_snoc_inv (matchesL_trans L hm (omatchesL_val hm'))
    cases hT with
    | intro hB₁ hr₁ =>
    cases hE with
    | intro hB₂ hr₂ =>
      obtain ⟨s₁, hc₁, he₁⟩ := seqN_complete t hf.1 (subLaws_withLabel L rs) hB₁
        (matchesL_refl _ ps)
      obtain ⟨s₂, hc₂, he₂⟩ := seqN_complete e hf.2 (subLaws_withLabel L rs) hB₂
        (matchesL_refl _ ps)
      refine ⟨rs, rs, rfl, ?_, matchesL_refl C _⟩
      simp only [checkInstr, bind, Except.bind, blockSig_of hb]
      rw [← List.append_assoc, popT_complete L.refl hc]
      simp only [popTs_complete L.refl h₁, stOf_init, hc₁, finish_seqEnd L he₁ hr₁, hc₂,
        finish_seqEnd L he₂ hr₂, pure, Except.pure, push_stOf]
termination_by sizeOf i
decreasing_by all_goals (simp_wf; subst hI; simp; omega)

theorem seqN_complete (l : List BInstr) (hf : fragNT l = true) {C : Ctx} (L : C.SubLaws)
    {ι ι' : Init} {xs xs₀ : List BValType} {c : List Opd}
    (h : SeqB C ι l (xs.map .val) c ι') (h₀ : C.MatchesL xs₀ xs) :
    ∃ s, checkSeq C (stOf xs₀ ι) l = .ok s ∧ SeqEnd C ι' c s := by
  generalize hX : xs.map Opd.val = X at h
  generalize hI : l = I at h hf
  cases h with
  | nil => subst hX; exact ⟨_, by rw [checkSeq]; rfl, Or.inl ⟨xs, xs₀, rfl, rfl, h₀⟩⟩
  | @cons _ _ ι₁ _ i is pre a b _ hi hr =>
    obtain ⟨P, A, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp hX
    obtain ⟨q, r, rfl, hq, hr'⟩ := matchesL_append_inv h₀
    rcases fragNT_cons hf with ⟨hfi, hfs⟩ | ⟨hp, rfl⟩
    · obtain ⟨b₁, b₀, rfl, hs, hb⟩ := instrN_complete i hfi L hi hr'
      have hr₂ : SeqB C ι₁ is ((P ++ b₁).map .val) c ι' := by rw [List.map_append]; exact hr
      obtain ⟨s, hc, he⟩ := seqN_complete is hfs L hr₂ (matchesL_append hq hb)
      refine ⟨s, ?_, he⟩
      rw [checkSeq_cons, hs]
      exact hc
    · cases hr
      obtain ⟨a₀, b₀, hT, hm'⟩ := instrB_term hp hi
      obtain ⟨pre', T, rfl, hstep⟩ := term_step L.refl hp hT
      obtain ⟨r₁, r₂, rfl, -, hr₂⟩ := matchesL_append_inv (matchesL_trans L hr' (omatchesL_val hm'))
      obtain ⟨s', hs'⟩ := hstep (q ++ r₁) r₂ hr₂
      refine ⟨s'.kill, ?_, Or.inr ⟨s', rfl⟩⟩
      rw [checkSeq_cons, ← List.append_assoc, hs']
      rfl
termination_by sizeOf l
decreasing_by all_goals (simp_wf; subst hI; simp; omega)

end

/-! ## Bodies -/

/-- **Completeness on `fragNT`** for a block body: a `SeqOkB`-typed sequence is accepted
from any reachable stack matching its input, and its end state passes `finish`. -/
theorem seqOkN_complete {C : Ctx} (L : C.SubLaws) {l : List BInstr} (hf : fragNT l = true)
    {ι ι' : Init} {xs xs₀ rs : List BValType} (h : SeqOkB C ι l (xs.map .val) rs ι')
    (h₀ : C.MatchesL xs₀ xs) :
    ∃ s, checkSeq C (stOf xs₀ ι) l = .ok s ∧ C.finish rs s = .ok () := by
  cases h with
  | intro hS hm =>
    obtain ⟨s, hc, he⟩ := seqN_complete l hf L hS h₀
    refine ⟨s, hc, ?_⟩
    rcases he with ⟨ys, ys₀, rfl, rfl, hy⟩ | ⟨s', rfl⟩
    · exact finish_complete L (matchesL_trans L hy (omatchesL_val hm))
    · exact finish_kill C rs s'

/-- **Body completeness for `BodyB`** on `fragNT`. -/
theorem checkBody_completeN {C : Ctx} (L : C.SubLaws) {n : Nat} {body : List BInstr}
    (hf : fragNT body = true) (h : BodyB C n body) : checkBody C n body = .ok () := by
  obtain ⟨ι', hs⟩ := h
  have L' : ({ C with labels := [C.returns] } : Ctx).SubLaws := ⟨L.1, L.2, L.3, L.4, L.5⟩
  obtain ⟨s, hc, hfin⟩ := seqOkN_complete L' hf (xs := []) hs (matchesL_refl _ [])
  simp only [checkBody, uncovered?_eq_none]
  have hc' : checkSeq { C with labels := [C.returns] }
      { init := Array.ofFn (n := C.locals.size) (·.1 < n) } body = .ok s := hc
  simp only [bind, Except.bind, hc', hfin]

/-! ## The fragment: between `fragF2T` and `fragF3` -/

mutual

theorem fragF3_of_fragN (i : BInstr) (h : fragN i = true) : fragF3 i = true := by
  generalize hI : i = I at h ⊢
  cases I
  all_goals first
    | (simp_all [fragN, fragF3, fragF3Flat, fragF1, fragF0, inScope, plainScope]; done)
    | skip
  case block _ _ b =>
    simp only [fragN, fragF3] at h ⊢; exact fragF3L_of_fragNT b h
  case loop _ _ b =>
    simp only [fragN, fragF3] at h ⊢; exact fragF3L_of_fragNT b h
  case «if» _ _ t e =>
    simp only [fragN, fragF3, Bool.and_eq_true] at h ⊢
    exact ⟨fragF3L_of_fragNT t h.1, fragF3L_of_fragNT e h.2⟩
  case tryTable _ _ _ b =>
    simp only [fragN, fragF3] at h ⊢; exact fragF3L_of_fragNT b h
termination_by sizeOf i
decreasing_by all_goals (simp_wf; subst hI; simp; omega)

theorem fragF3L_of_fragNT (l : List BInstr) (h : fragNT l = true) : fragF3L l = true := by
  generalize hI : l = I at h ⊢
  cases I with
  | nil => rfl
  | cons i is =>
    simp only [fragF3L, Bool.and_eq_true]
    rcases fragNT_cons h with ⟨h₁, h₂⟩ | ⟨hp, rfl⟩
    · exact ⟨fragF3_of_fragN i h₁, fragF3L_of_fragNT is h₂⟩
    · exact ⟨by cases i <;> simp_all [termPoly, fragF3, fragF3Flat], rfl⟩
termination_by sizeOf l
decreasing_by all_goals (simp_wf; subst hI; simp; omega)

end

mutual

theorem fragN_of_fragF2 (i : BInstr) (h : fragF2 i = true) : fragN i = true := by
  generalize hI : i = I at h ⊢
  cases I
  all_goals first
    | (simp_all [fragN, fragF2]; done)
    | skip
  case block _ _ b =>
    simp only [fragN, fragF2] at h ⊢; exact fragNT_of_fragF2L b h
  case loop _ _ b =>
    simp only [fragN, fragF2] at h ⊢; exact fragNT_of_fragF2L b h
  case «if» _ _ t e =>
    simp only [fragN, fragF2, Bool.and_eq_true] at h ⊢
    exact ⟨fragNT_of_fragF2L t h.1, fragNT_of_fragF2L e h.2⟩
  case tryTable _ _ _ b =>
    simp only [fragN, fragF2] at h ⊢; exact fragNT_of_fragF2L b h
termination_by sizeOf i
decreasing_by all_goals (simp_wf; subst hI; simp; omega)

theorem fragNT_of_fragF2L (l : List BInstr) (h : fragF2L l = true) : fragNT l = true := by
  generalize hI : l = I at h ⊢
  cases I with
  | nil => rfl
  | cons i is =>
    simp only [fragF2L, Bool.and_eq_true] at h
    have h₁ := fragN_of_fragF2 i h.1
    have h₂ := fragNT_of_fragF2L is h.2
    cases is with
    | nil => simp [fragNT, h₁]
    | cons j js => simp only [fragNT, h₁, h₂, Bool.and_self]
termination_by sizeOf l
decreasing_by all_goals (simp_wf; subst hI; simp; omega)

end

/-- `fragNT` contains `fragF2T`. -/
theorem fragNT_of_fragF2T : ∀ {l : List BInstr}, fragF2T l = true → fragNT l = true
  | [], _ => rfl
  | [i], h => by
    simp only [fragF2T, Bool.or_eq_true] at h
    simp only [fragNT, Bool.or_eq_true]
    exact h.imp_left (fragN_of_fragF2 i)
  | i :: j :: is, h => by
    simp only [fragF2T, Bool.and_eq_true] at h
    simp only [fragNT, Bool.and_eq_true]
    exact ⟨fragN_of_fragF2 i h.1, fragNT_of_fragF2T h.2⟩

/-! ## Modules -/

/-- **The module verdict, characterized by `BodyB`** when every body is in `fragNT`. -/
theorem checkModule_ok_iff_bodyN {m : Module} {cd : Bool}
    (hF : ∀ c ∈ m.code, fragNT c.body = true) :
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
      checkBody_sound (fragF3L_of_fragNT _ (hF p.1 (mem_of_zipIdx hp'))) hb⟩
  · rintro ⟨hp, ht, hd, hb⟩
    have L := moduleCtx_subLaws (cd := cd) (checkTypes_wf ht)
    have hc : checkCodes m (moduleCtx m cd) m.code.zipIdx = .ok () :=
      checkCodes_of_mem fun p hp' => by
        obtain ⟨ps, rs, hft, hl, hB⟩ := hb p hp'
        exact checkCode_of_body hft hl
          (checkBody_completeN (subLaws_body L _ _) (hF p.1 (mem_of_zipIdx hp')) hB)
    rw [checkModule_ok_iff]
    refine ⟨hp, ?_⟩
    simp only [checkCovered, ht, hd, hc, bind, Except.bind]

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate
