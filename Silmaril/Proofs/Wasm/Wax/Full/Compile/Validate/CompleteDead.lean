module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteDead.Defs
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
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.CompleteNest
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.Link
import Silmaril.Wasm.Wax.Full.Compile.Validate.SubLaws.Thms

public section

/-! # Completeness for the judgement with bottom types, on `fragD`

The checker's state is related to the declarative operand types by `Rel`: the checker's
stack is pointwise at least as precise (`OLe`) as a suffix of the operand types, and the
rest of the operand types is only allowed when the checker's stack is polymorphic. Each
`fragD` instruction preserves `Rel` (`instrD_complete`), and so does each sequence
(`seqD_complete`), by one mutual structural induction. There is no fuel. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate

open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Validate

/-- The checker's operand `o₀` is at least as precise as the declarative operand `o`. -/
@[expose] def OLe (C : Ctx) : Opd → Opd → Prop
  | .bot, _ => True
  | .botRef, .botRef => True
  | .botRef, .val (.ref _) => True
  | .val u, .val t => C.Matches u t
  | _, _ => False

@[expose] def OLeL (C : Ctx) : List Opd → List Opd → Prop
  | [], [] => True
  | o :: os, t :: ts => OLe C o t ∧ OLeL C os ts
  | _, _ => False

/-- The checker's state `s` is at least as precise as the operand types `a`, with locals
initialization `ι`. -/
@[expose] def Rel (C : Ctx) (s : St) (ι : Init) (a : List Opd) : Prop :=
  s.init = ι ∧ ∃ pre a₁, a = pre ++ a₁ ∧ OLeL C s.stk.reverse a₁ ∧ (s.unr = true ∨ pre = [])

section Laws

variable {C : Ctx} (L : C.SubLaws) (R : C.RefUp)

theorem oleL_append : ∀ {a b c d : List Opd}, OLeL C a c → OLeL C b d → OLeL C (a ++ b) (c ++ d)
  | [], _, [], _, _, h => h
  | _ :: _, _, _ :: _, _, ⟨h₁, h₂⟩, h => ⟨h₁, oleL_append h₂ h⟩
  | [], _, _ :: _, _, h, _ | _ :: _, _, [], _, h, _ => h.elim

theorem oleL_snoc_inv : ∀ {a : List Opd} {b : List Opd} {o : Opd}, OLeL C a (b ++ [o]) →
    ∃ a' o₀, a = a' ++ [o₀] ∧ OLeL C a' b ∧ OLe C o₀ o
  | [o₀], [], _, ⟨h, _⟩ => ⟨[], o₀, rfl, trivial, h⟩
  | x :: a, _ :: b, o, ⟨hx, h⟩ => by
    obtain ⟨a', o₀, rfl, h₁, h₂⟩ := oleL_snoc_inv h
    exact ⟨x :: a', o₀, rfl, ⟨hx, h₁⟩, h₂⟩
  | [], [], _, h | [], _ :: _, _, h => h.elim
  | _ :: _ :: _, [], _, ⟨_, h⟩ => by cases h

theorem oleL_vals (C : Ctx) : ∀ ts : List BValType, OLeL C (ts.map .val) (ts.map .val)
  | [] => trivial
  | _ :: ts => ⟨.inl rfl, oleL_vals C ts⟩

include R in
theorem matches_ref {r : RefType Nat} {t : BValType} (h : C.Matches (.ref r) t) :
    ∃ r', t = .ref r' := by
  rcases h with rfl | h
  · exact ⟨r, rfl⟩
  · exact R r t h

include L R in
/-- A checker operand below an operand type that matches `t` passes `popT t`'s test. -/
theorem ole_omatches {o₀ o : Opd} {t : BValType} (h : OLe C o₀ o) (hm : C.OMatches o t) :
    C.OMatches o₀ t := by
  match o₀, o, h, hm with
  | .bot, _, _, _ => trivial
  | .botRef, .botRef, _, hm => exact hm
  | .botRef, .val (.ref r), _, hm => exact matches_ref R hm
  | .val u, .val v, h, hm => exact matches_trans L h hm

include L in
theorem popT_opd {s s₁ : St} {o : Opd} {t : BValType} (hm : C.OMatches o t)
    (hp : s.pop = .ok (o, s₁)) : C.popT t s = .ok s₁ := by
  simp only [Ctx.popT, hp, bind, Except.bind]
  cases o with
  | bot => rfl
  | botRef => obtain ⟨r, rfl⟩ := hm; rfl
  | val u => simp [matches_sub L.refl hm, pure, Except.pure]

theorem oleL_nil {x : List Opd} (h : OLeL C x []) : x = [] := by
  cases x with
  | nil => rfl
  | cons _ _ => exact h.elim

/-- Pop one operand: the checker's operand is below the declarative one. -/
theorem pop_rel {s : St} {ι : Init} {a : List Opd} {o : Opd} (h : Rel C s ι (a ++ [o])) :
    ∃ o₀ s₁, s.pop = .ok (o₀, s₁) ∧ OLe C o₀ o ∧ Rel C s₁ ι a := by
  obtain ⟨hι, pre, a₁, he, hl, hu⟩ := h
  rcases List.eq_nil_or_concat a₁ with rfl | ⟨a₂, o', rfl⟩
  · have hs : s.stk = [] := List.reverse_eq_nil_iff.mp (oleL_nil hl)
    rw [List.append_nil] at he
    have hu : s.unr = true := hu.resolve_right (by rintro rfl; simp at he)
    exact ⟨.bot, s, by simp [St.pop, hs, hu], trivial, hι, a, [], by simp, by simp [hs, OLeL],
      .inl hu⟩
  · rw [List.concat_eq_append, ← List.append_assoc] at he
    obtain ⟨rfl, ho⟩ := List.append_inj' he rfl
    obtain rfl : o = o' := by simpa using ho
    rw [List.concat_eq_append] at hl
    obtain ⟨st, o₀, hst, h₁, h₂⟩ := oleL_snoc_inv hl
    have : s.stk = o₀ :: st.reverse := by
      rw [← List.reverse_reverse s.stk, hst]; simp
    exact ⟨o₀, { s with stk := st.reverse }, by simp [St.pop, this], h₂, hι, pre, a₂, rfl,
      by simpa using h₁, hu⟩

include L R in
theorem popT_rel {s : St} {ι : Init} {a : List Opd} {o : Opd} {t : BValType}
    (h : Rel C s ι (a ++ [o])) (hm : C.OMatches o t) :
    ∃ s₁, C.popT t s = .ok s₁ ∧ Rel C s₁ ι a := by
  obtain ⟨o₀, s₁, hp, ho, hr⟩ := pop_rel h
  exact ⟨s₁, popT_opd L (ole_omatches L R ho hm) hp, hr⟩

include L R in
theorem popTs_rel : ∀ {ts : List BValType} {s : St} {ι : Init} {a b : List Opd},
    Rel C s ι (a ++ b) → C.OMatchesL b ts → ∃ s₁, C.popTs ts s = .ok s₁ ∧ Rel C s₁ ι a
  | [], s, _, _, [], h, _ => ⟨s, rfl, by simpa using h⟩
  | t :: ts, s, ι, a, o :: b, h, ⟨ho, hb⟩ => by
    obtain ⟨s₁, h₁, hr₁⟩ := popTs_rel (ts := ts) (a := a ++ [o]) (b := b) (by simpa using h) hb
    obtain ⟨s₂, h₂, hr₂⟩ := popT_rel L R hr₁ ho
    exact ⟨s₂, by rw [popTs_cons, h₁]; exact h₂, hr₂⟩
  | [], _, _, _, _ :: _, _, h | _ :: _, _, _, _, [], _, h => h.elim

theorem push_rel {s : St} {ι : Init} {a : List Opd} (h : Rel C s ι a) (ts : List BValType) :
    Rel C (s.push ts) ι (a ++ ts.map .val) := by
  obtain ⟨hι, pre, a₁, rfl, hl, hu⟩ := h
  refine ⟨hι, pre, a₁ ++ ts.map .val, by simp, ?_, hu⟩
  simp only [St.push, List.reverse_append, List.map_reverse, List.reverse_reverse]
  exact oleL_append hl (oleL_vals C ts)

theorem pushOpd_rel {s : St} {ι : Init} {a : List Opd} (h : Rel C s ι a) {o₀ o : Opd}
    (ho : OLe C o₀ o) : Rel C (s.pushOpd o₀) ι (a ++ [o]) := by
  obtain ⟨hι, pre, a₁, rfl, hl, hu⟩ := h
  refine ⟨hι, pre, a₁ ++ [o], by simp, ?_, hu⟩
  simp only [St.pushOpd, List.reverse_cons]
  exact oleL_append hl ⟨ho, trivial⟩

theorem kill_rel {s : St} {ι : Init} (h : s.init = ι) (b : List Opd) : Rel C s.kill ι b :=
  ⟨h, b, [], by simp, by simp [St.kill, OLeL], .inl rfl⟩

theorem stOf_rel (xs : List BValType) (ι : Init) : Rel C (stOf xs ι) ι (xs.map .val) :=
  ⟨rfl, [], xs.map .val, by simp, by simp [stOf, vals, oleL_vals], .inr rfl⟩

include L R in
/-- A state at least as precise as operand types matching the results passes `finish`. -/
theorem finish_rel {s : St} {ι : Init} {c : List Opd} {rs : List BValType} (h : Rel C s ι c)
    (hm : C.OMatchesL c rs) : C.finish rs s = .ok () := by
  obtain ⟨s₁, h₁, -, pre, a₁, he, hl, -⟩ := popTs_rel L R (a := []) (by simpa using h) hm
  obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp he.symm
  have : s₁.stk = [] := List.reverse_eq_nil_iff.mp (oleL_nil hl)
  simp [Ctx.finish, h₁, this, bind, Except.bind, pure, Except.pure]

omit L in
theorem omatchesL_append_inv : ∀ {a : List Opd} {x y : List BValType}, C.OMatchesL a (x ++ y) →
    ∃ a₁ a₂, a = a₁ ++ a₂ ∧ C.OMatchesL a₁ x ∧ C.OMatchesL a₂ y
  | a, [], y, h => ⟨[], a, rfl, by cases a <;> trivial, h⟩
  | o :: a, _ :: x, y, ⟨ho, h⟩ => by
    obtain ⟨a₁, a₂, rfl, h₁, h₂⟩ := omatchesL_append_inv h
    exact ⟨o :: a₁, a₂, rfl, ⟨ho, h₁⟩, h₂⟩
  | [], _ :: _, _, h => h.elim

omit L in
theorem omatchesL_single_inv {a : List Opd} {t : BValType} (h : C.OMatchesL a [t]) :
    ∃ o, a = [o] ∧ C.OMatches o t := by
  match a, h with
  | [o], ⟨h, _⟩ => exact ⟨o, rfl, h⟩

include L R in
theorem popRef_rel {s : St} {ι : Init} {a : List Opd} {o : Opd} {r : RefType Nat}
    (h : Rel C s ι (a ++ [o])) (hm : C.OMatches o (.ref r)) :
    ∃ x s₁, s.popRef = .ok (x, s₁) ∧ Rel C s₁ ι a ∧
      (x = none ∨ ∃ r₀, x = some r₀ ∧ C.Matches (.ref r₀) (.ref r)) := by
  obtain ⟨o₀, s₁, hp, ho, hr⟩ := pop_rel h
  have hm₀ := ole_omatches L R ho hm
  cases o₀ with
  | bot => exact ⟨none, s₁, by simp [St.popRef, hp, bind, Except.bind, pure, Except.pure], hr,
      .inl rfl⟩
  | botRef => exact ⟨none, s₁, by simp [St.popRef, hp, bind, Except.bind, pure, Except.pure],
      hr, .inl rfl⟩
  | val u =>
    obtain ⟨r₀, rfl⟩ : ∃ r₀, u = .ref r₀ := by
      rcases hm₀ with rfl | hm₀
      · exact ⟨r, rfl⟩
      · exact L.refKind _ _ hm₀
    exact ⟨some r₀, s₁, by simp [St.popRef, hp, bind, Except.bind, pure, Except.pure], hr,
      .inr ⟨r₀, rfl, hm₀⟩⟩

include L in
theorem numVec_opd {x : Opd} {t : BValType} (hn : isNumVec t = true) (h : C.OMatches x t) :
    x = .bot ∨ x = .val t := by
  cases x with
  | bot => exact .inl rfl
  | botRef => obtain ⟨r, rfl⟩ := h; simp [isNumVec] at hn
  | val u =>
    rcases h with rfl | h
    · exact .inr rfl
    · exact .inr (by rw [L.numInv u t hn h])

theorem push_single (s : St) (u : BValType) : s.push [u] = s.pushOpd (.val u) := by
  simp [St.push, St.pushOpd]

theorem rel_init {s : St} {ι : Init} {a : List Opd} (h : Rel C s ι a) : s.init = ι := h.1

theorem setInit_rel {s : St} {ι : Init} {a : List Opd} (h : Rel C s ι a) (x : Nat) :
    Rel C { s with init := s.init.setIfInBounds x true } (ι.setIfInBounds x true) a := by
  obtain ⟨hι, rest⟩ := h
  exact ⟨by simp [hι], rest⟩

include L R in
/-- **A fixed-type or stack-dependent step** (`fragF1`) from a state at least as precise as
its operand types. -/
theorem flat_rel {i : BInstr} (hf : fragF1 i = true) {ι ι' : Init} {a b : List BValType}
    (hT : InstrT C ι i a b ι') {a' pre : List Opd} (hm : C.OMatchesL a' a) {s : St}
    (h : Rel C s ι (pre ++ a')) :
    ∃ s', checkInstr C s i = .ok s' ∧ Rel C s' ι' (pre ++ b.map .val) := by
  cases hT
  case ext hT =>
    obtain ⟨s₁, h₁, hr⟩ := popTs_rel L R h hm
    refine ⟨_, ?_, push_rel hr _⟩
    rw [checkInstr_ext (inScope_iff.mpr (hasType_inScope hT)), instrType?_eq_some_iff.mpr hT]
    simp [Ctx.apply, h₁, bind, Except.bind, pure, Except.pure]
  case plain hs hT =>
    obtain ⟨s₁, h₁, hr⟩ := popTs_rel L R h hm
    refine ⟨_, ?_, push_rel hr _⟩
    rw [checkInstr_plain hs, hT]
    simp [Ctx.apply, h₁, bind, Except.bind, pure, Except.pure]
  case nop =>
    match a', hm with
    | [], _ => exact ⟨s, by simp [checkInstr, checkFlat, pure, Except.pure], by simpa using h⟩
  case drop t =>
    obtain ⟨o, rfl, -⟩ := omatchesL_single_inv hm
    obtain ⟨o₀, s₁, hp, -, hr⟩ := pop_rel h
    exact ⟨s₁, by simp [checkInstr, checkFlat, hp, bind, Except.bind, pure, Except.pure],
      by simpa using hr⟩
  case select t hn =>
    match a', hm with
    | [o₂, o₁, c], ⟨h₂, h₁, hc, _⟩ =>
      obtain ⟨s₁, hp₁, hr₁⟩ := popT_rel L R (a := pre ++ [o₂, o₁]) (by simpa using h) hc
      obtain ⟨x₁, s₂, hp₂, hx₁, hr₂⟩ := pop_rel (a := pre ++ [o₂]) (by simpa using hr₁)
      obtain ⟨x₂, s₃, hp₃, hx₂, hr₃⟩ := pop_rel hr₂
      have e₁ := numVec_opd L hn (ole_omatches L R hx₁ h₁)
      have e₂ := numVec_opd L hn (ole_omatches L R hx₂ h₂)
      rcases e₁ with rfl | rfl <;> rcases e₂ with rfl | rfl
      · refine ⟨s₃.pushOpd .bot, ?_, pushOpd_rel hr₃ trivial⟩
        simp only [checkInstr, checkFlat, bind, Except.bind, hp₁]; simp only [hp₂]
        simp only [hp₃]; rfl
      all_goals
        refine ⟨s₃.push [t], ?_, push_rel hr₃ [t]⟩
        simp only [checkInstr, checkFlat, bind, Except.bind, hp₁]; simp only [hp₂]
        simp only [hp₃]; simp [hn, pure, Except.pure]
  case selectT t hv =>
    match a', hm with
    | [o₂, o₁, c], ⟨h₂, h₁, hc, _⟩ =>
      obtain ⟨s₁, hp₁, hr₁⟩ := popT_rel L R (a := pre ++ [o₂, o₁]) (by simpa using h) hc
      obtain ⟨s₂, hp₂, hr₂⟩ := popT_rel L R (a := pre ++ [o₂]) (by simpa using hr₁) h₁
      obtain ⟨s₃, hp₃, hr₃⟩ := popT_rel L R hr₂ h₂
      exact ⟨_, by simp [checkInstr, checkFlat, hv, hp₁, hp₂, hp₃, bind, Except.bind, pure,
        Except.pure], push_rel hr₃ [t]⟩
  case localGet hx hi =>
    match a', hm with
    | [], _ =>
      refine ⟨_, ?_, push_rel (by simpa using h) _⟩
      have hι := rel_init h
      rcases hi with hi | hi
      · simp [checkInstr, checkFlat, hx, hi, pure, Except.pure]
      · simp [checkInstr, checkFlat, hx, hι, hi, pure, Except.pure]
  case localSet hx =>
    obtain ⟨o, rfl, ho⟩ := omatchesL_single_inv hm
    obtain ⟨s₁, hp, hr⟩ := popT_rel L R h ho
    refine ⟨_, ?_, by simpa using setInit_rel hr _⟩
    simp [checkInstr, checkFlat, hx, hp, bind, Except.bind, pure, Except.pure, rel_init hr]
  case localTee hx =>
    obtain ⟨o, rfl, ho⟩ := omatchesL_single_inv hm
    obtain ⟨s₁, hp, hr⟩ := popT_rel L R h ho
    refine ⟨_, ?_, push_rel (setInit_rel hr _) _⟩
    simp [checkInstr, checkFlat, hx, hp, bind, Except.bind, pure, Except.pure, rel_init hr]
  case brIf hl =>
    obtain ⟨a₁, a₂, rfl, h₁, h₂⟩ := omatchesL_append_inv hm
    obtain ⟨o, rfl, ho⟩ := omatchesL_single_inv h₂
    obtain ⟨s₁, hp₁, hr₁⟩ := popT_rel L R (a := pre ++ a₁) (by simpa using h) ho
    obtain ⟨s₂, hp₂, hr₂⟩ := popTs_rel L R hr₁ h₁
    exact ⟨_, by simp [checkInstr, checkFlat, Ctx.label, hl, hp₁, hp₂, bind, Except.bind, pure,
      Except.pure], push_rel hr₂ _⟩
  case refIsNull r =>
    obtain ⟨o, rfl, ho⟩ := omatchesL_single_inv hm
    obtain ⟨x, s₁, hp, hr, -⟩ := popRef_rel L R h ho
    exact ⟨_, by simp [checkInstr, checkFlat, hp, bind, Except.bind, pure, Except.pure],
      push_rel hr _⟩
  case refAsNonNull r =>
    obtain ⟨o, rfl, ho⟩ := omatchesL_single_inv hm
    obtain ⟨x, s₁, hp, hr, hx⟩ := popRef_rel L R h ho
    rcases hx with rfl | ⟨r₀, rfl, hr₀⟩
    · exact ⟨_, by simp [checkInstr, checkFlat, hp, bind, Except.bind, pure, Except.pure],
        pushOpd_rel (o₀ := .botRef) (o := .val (.ref ⟨false, r.typ⟩)) hr trivial⟩
    · refine ⟨s₁.push [.ref ⟨false, r₀.typ⟩],
        by simp [checkInstr, checkFlat, hp, bind, Except.bind, pure, Except.pure], ?_⟩
      rw [push_single]
      refine pushOpd_rel (o := .val (.ref ⟨false, r.typ⟩)) hr ?_
      rcases hr₀ with h | h
      · cases h; exact .inl rfl
      · exact .inr (L.nonNull _ _ h)
  all_goals simp [fragF1, fragF0, inScope, plainScope] at hf

include L R in
/-- **A terminator's step** from a state at least as precise as its operand types: the
checker leaves a polymorphic stack, at least as precise as any operand types. -/
theorem term_rel {i : BInstr} (hp : termPoly i = true) {ι ι' : Init} {a b : List BValType}
    (hT : InstrT C ι i a b ι') {a' pre : List Opd} (hm : C.OMatchesL a' a) {s : St}
    (h : Rel C s ι (pre ++ a')) :
    ∃ s', checkInstr C s i = .ok s' ∧ ∀ b', Rel C s' ι' b' := by
  cases hT
  case ext hT =>
    exact absurd (inScope_iff.mpr (hasType_inScope hT)) (by cases i <;> simp_all [termPoly, inScope])
  case plain hs _ => exact absurd hs (by cases i <;> simp_all [termPoly, plainScope])
  case unreachable =>
    exact ⟨s.kill, by simp [checkInstr, checkFlat, pure, Except.pure], kill_rel (rel_init h)⟩
  case br l Ls a₀ hl =>
    obtain ⟨a₁, a₂, rfl, -, h₂⟩ := omatchesL_append_inv hm
    obtain ⟨s₁, h₁, hr⟩ := popTs_rel L R (a := pre ++ a₁) (by simpa using h) h₂
    exact ⟨s₁.kill, by simp [checkInstr, checkFlat, Ctx.label, hl, h₁, bind, Except.bind, pure,
      Except.pure], kill_rel (rel_init hr)⟩
  case «return» a₀ =>
    obtain ⟨a₁, a₂, rfl, -, h₂⟩ := omatchesL_append_inv hm
    obtain ⟨s₁, h₁, hr⟩ := popTs_rel L R (a := pre ++ a₁) (by simpa using h) h₂
    exact ⟨s₁.kill, by simp [checkInstr, checkFlat, h₁, bind, Except.bind, pure, Except.pure],
      kill_rel (rel_init hr)⟩
  case throw t ps a₀ ht =>
    obtain ⟨a₁, a₂, rfl, -, h₂⟩ := omatchesL_append_inv hm
    obtain ⟨s₁, h₁, hr⟩ := popTs_rel L R (a := pre ++ a₁) (by simpa using h) h₂
    exact ⟨s₁.kill, by simp [checkInstr, checkFlat, Ctx.exnTag, ht, h₁, bind, Except.bind, pure,
      Except.pure], kill_rel (rel_init hr)⟩
  case throwRef a₀ =>
    obtain ⟨a₁, a₂, rfl, -, h₂⟩ := omatchesL_append_inv hm
    obtain ⟨o, rfl, ho⟩ := omatchesL_single_inv h₂
    obtain ⟨s₁, h₁, hr⟩ := popT_rel L R (a := pre ++ a₁) (by simpa using h) ho
    exact ⟨s₁.kill, by simp [checkInstr, checkFlat, h₁, bind, Except.bind, pure, Except.pure],
      kill_rel (rel_init hr)⟩
  all_goals simp [termPoly] at hp

end Laws

theorem fragD_flat {i : BInstr} (hs : structured i = false) (h : fragD i = true) :
    fragF1 i = true ∨ termPoly i = true := by
  cases i <;> simp_all [structured, fragD]

theorem fragD_poly {i : BInstr} (h : fragD i = true) (hp : stackPoly i = true) :
    termPoly i = true := by
  cases i <;> simp_all [fragD, stackPoly, termPoly, fragF1, fragF0, inScope, plainScope]

theorem refUp_withLabel {C : Ctx} (R : C.RefUp) (ls : List BValType) : (C.withLabel ls).RefUp :=
  fun r t h => R r t h

theorem ole_bot {C : Ctx} {x : Opd} (h : OLe C x .bot) : x = .bot := by
  cases x with
  | bot => rfl
  | botRef => exact h.elim
  | val u => exact h.elim

theorem ole_numVecOrBot {C : Ctx} (L : C.SubLaws) {x o : Opd} (h : OLe C x o)
    (hn : numVecOrBot o = true) : x = .bot ∨ ∃ t, x = .val t ∧ o = .val t ∧ isNumVec t = true := by
  cases o with
  | bot => exact .inl (ole_bot h)
  | botRef => simp [numVecOrBot] at hn
  | val t =>
    simp only [numVecOrBot] at hn
    cases x with
    | bot => exact .inl rfl
    | botRef => cases t <;> simp_all [OLe, isNumVec]
    | val u =>
      rcases (h : C.Matches u t) with rfl | h
      · exact .inr ⟨u, rfl, rfl, hn⟩
      · exact .inr ⟨t, by rw [L.numInv u t hn h], rfl, hn⟩

mutual

theorem instrD_complete (i : BInstr) (hf : fragD i = true) {C : Ctx} (L : C.SubLaws)
    (R : C.RefUp) {ι ι' : Init} {a b : List Opd} (h : InstrB C ι i a b ι') {pre : List Opd}
    {s : St} (hr : Rel C s ι (pre ++ a)) :
    ∃ s', checkInstr C s i = .ok s' ∧ Rel C s' ι' (pre ++ b) := by
  generalize hI : i = I at h hf
  cases h with
  | lift hT hm hs =>
    rcases fragD_flat hs hf with h1 | hp
    · exact flat_rel L R h1 hT hm hr
    · obtain ⟨s', hc, hk⟩ := term_rel L R hp hT hm hr; exact ⟨s', hc, hk _⟩
  | poly hT hp hm b' =>
    obtain ⟨s', hc, hk⟩ := term_rel L R (fragD_poly hf hp) hT hm hr; exact ⟨s', hc, hk _⟩
  | selectBot o₁ o₂ c h₁ h₂ hc hb =>
    obtain ⟨s₁, hp₁, hr₁⟩ := popT_rel L R (a := pre ++ [o₂, o₁]) (by simpa using hr) hc
    obtain ⟨x₁, s₂, hp₂, hx₁, hr₂⟩ := pop_rel (a := pre ++ [o₂]) (by simpa using hr₁)
    obtain ⟨x₂, s₃, hp₃, hx₂, hr₃⟩ := pop_rel hr₂
    rcases ole_numVecOrBot L hx₁ h₁ with rfl | ⟨t, rfl, rfl, ht⟩ <;>
      rcases ole_numVecOrBot L hx₂ h₂ with rfl | ⟨u, rfl, rfl, hu⟩
    · refine ⟨s₃.pushOpd .bot, ?_, pushOpd_rel hr₃ trivial⟩
      simp only [checkInstr, checkFlat, bind, Except.bind, hp₁]; simp only [hp₂]
      simp only [hp₃]; rfl
    · obtain rfl : o₁ = .bot := by simpa using hb
      refine ⟨s₃.push [u], ?_, by simpa using push_rel hr₃ [u]⟩
      simp only [checkInstr, checkFlat, bind, Except.bind, hp₁]; simp only [hp₂]
      simp only [hp₃]; simp [hu, pure, Except.pure]
    · obtain rfl : o₂ = .bot := by simpa using hb
      refine ⟨s₃.push [t], ?_, by simpa using push_rel hr₃ [t]⟩
      simp only [checkInstr, checkFlat, bind, Except.bind, hp₁]; simp only [hp₂]
      simp only [hp₃]; simp [ht, pure, Except.pure]
    · simp at hb
  | refAsNonNullBot o ho =>
    obtain ⟨x, s₁, hp, hx, hr₁⟩ := pop_rel hr
    have hx' : x = .bot ∨ x = .botRef := by
      rcases ho with rfl | rfl
      · exact .inl (ole_bot hx)
      · cases x with
        | bot => exact .inl rfl
        | botRef => exact .inr rfl
        | val u => exact hx.elim
    refine ⟨s₁.pushOpd .botRef, ?_, pushOpd_rel hr₁ trivial⟩
    rcases hx' with rfl | rfl <;>
      simp [checkInstr, checkFlat, St.popRef, hp, bind, Except.bind, pure, Except.pure]
  | @block _ _ _ body ps rs _ _ hb hm hS =>
    cases hS with
    | intro hB hrs =>
      obtain ⟨s₁, h₁, hr₁⟩ := popTs_rel L R hr hm
      obtain ⟨s₂, h₂, hr₂⟩ := seqD_complete body (by simpa [fragD] using hf)
        (subLaws_withLabel L rs) (refUp_withLabel R rs) hB (stOf_rel ps ι)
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
      obtain ⟨s₂, h₂, hr₂⟩ := seqD_complete body (by simpa [fragD] using hf)
        (subLaws_withLabel L ps) (refUp_withLabel R ps) hB (stOf_rel ps ι)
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
      obtain ⟨s₂, h₂, hr₂⟩ := seqD_complete body (by simpa [fragD] using hf)
        (subLaws_withLabel L rs) (refUp_withLabel R rs) hB (stOf_rel ps ι)
      have hfin : C.finish rs s₂ = .ok () :=
        finish_rel (subLaws_withLabel L rs) (refUp_withLabel R rs) hr₂ hrs
      have hst : ({ stk := ps.reverse.map .val, init := s₁.init } : St) = stOf ps ι := by
        rw [rel_init hr₁]; rfl
      refine ⟨s₁.push rs, ?_, push_rel hr₁ rs⟩
      simp only [checkInstr, bind, Except.bind, blockSig_of hb, forM_catches_complete hcs, h₁,
        hst, h₂, hfin, pure, Except.pure]
  | @«if» _ _ _ t e ps rs _ _ _ hb hm hT hE =>
    simp only [fragD, Bool.and_eq_true] at hf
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
      obtain ⟨st, ht, hrt⟩ := seqD_complete t hf.1 (subLaws_withLabel L rs)
        (refUp_withLabel R rs) hB₁ (stOf_rel ps ι)
      obtain ⟨se, he, hre⟩ := seqD_complete e hf.2 (subLaws_withLabel L rs)
        (refUp_withLabel R rs) hB₂ (stOf_rel ps ι)
      have hft : C.finish rs st = .ok () :=
        finish_rel (subLaws_withLabel L rs) (refUp_withLabel R rs) hrt hrs₁
      have hfe : C.finish rs se = .ok () :=
        finish_rel (subLaws_withLabel L rs) (refUp_withLabel R rs) hre hrs₂
      refine ⟨s₁.push rs, ?_, push_rel hr₁ rs⟩
      simp only [checkInstr, bind, Except.bind, blockSig_of hb, h₀, h₁, hst, ht, hft, he, hfe,
        pure, Except.pure]
  | brTable => simp [fragD, fragF1, fragF0, inScope, plainScope, termPoly] at hf
  | «try» => simp [fragD, fragF1, fragF0, inScope, plainScope, termPoly] at hf
  | brOnNonNullBot => simp [fragD, fragF1, fragF0, inScope, plainScope, termPoly] at hf
  | externConvertAnyBot => simp [fragD, fragF1, fragF0, inScope, plainScope, termPoly] at hf
  | anyConvertExternBot => simp [fragD, fragF1, fragF0, inScope, plainScope, termPoly] at hf
  | brOnNullBot => simp [fragD, fragF1, fragF0, inScope, plainScope, termPoly] at hf
termination_by sizeOf i
decreasing_by all_goals (simp_wf; subst hI; simp; omega)

theorem seqD_complete (l : List BInstr) (hf : fragDL l = true) {C : Ctx} (L : C.SubLaws)
    (R : C.RefUp) {ι ι' : Init} {a c : List Opd} (h : SeqB C ι l a c ι') {s : St}
    (hr : Rel C s ι a) : ∃ s', checkSeq C s l = .ok s' ∧ Rel C s' ι' c := by
  generalize hI : l = I at h hf
  cases h with
  | nil => exact ⟨s, by rw [checkSeq]; rfl, hr⟩
  | @cons _ _ _ _ i is pre a₁ b _ hi hr' =>
    simp only [fragDL, Bool.and_eq_true] at hf
    obtain ⟨s₁, h₁, hr₁⟩ := instrD_complete i hf.1 L R hi hr
    obtain ⟨s₂, h₂, hr₂⟩ := seqD_complete is hf.2 L R hr' hr₁
    exact ⟨s₂, by rw [checkSeq_cons, h₁]; exact h₂, hr₂⟩
termination_by sizeOf l
decreasing_by all_goals (simp_wf; subst hI; simp; omega)

end

/-! ## Bodies -/

/-- **Body completeness for `BodyB`** on `fragDL`. -/
theorem checkBody_completeD {C : Ctx} (L : C.SubLaws) (R : C.RefUp) {n : Nat}
    {body : List BInstr} (hf : fragDL body = true) (h : BodyB C n body) :
    checkBody C n body = .ok () := by
  obtain ⟨ι', hs⟩ := h
  have L' : ({ C with labels := [C.returns] } : Ctx).SubLaws := ⟨L.1, L.2, L.3, L.4, L.5⟩
  have R' : ({ C with labels := [C.returns] } : Ctx).RefUp := fun r t h => R r t h
  cases hs with
  | intro hS hm =>
    obtain ⟨s, hc, hr⟩ := seqD_complete body hf L' R' hS
      (s := { init := Array.ofFn (n := C.locals.size) (·.1 < n) })
      ⟨rfl, [], [], rfl, trivial, .inr rfl⟩
    have hfin : ({ C with labels := [C.returns] } : Ctx).finish C.returns s = .ok () :=
      finish_rel L' R' hr hm
    simp only [checkBody, uncovered?_eq_none]
    simp only [bind, Except.bind, hc, hfin]

/-! ## The fragment: between `fragNT` and `fragF3` -/

mutual

theorem fragF3_of_fragD (i : BInstr) (h : fragD i = true) : fragF3 i = true := by
  generalize hI : i = I at h ⊢
  cases I
  all_goals first
    | (simp_all [fragD, fragF3, fragF3Flat, fragF1, fragF0, inScope, plainScope, termPoly]; done)
    | skip
  case block _ _ b =>
    simp only [fragD, fragF3] at h ⊢; exact fragF3L_of_fragDL b h
  case loop _ _ b =>
    simp only [fragD, fragF3] at h ⊢; exact fragF3L_of_fragDL b h
  case «if» _ _ t e =>
    simp only [fragD, fragF3, Bool.and_eq_true] at h ⊢
    exact ⟨fragF3L_of_fragDL t h.1, fragF3L_of_fragDL e h.2⟩
  case tryTable _ _ _ b =>
    simp only [fragD, fragF3] at h ⊢; exact fragF3L_of_fragDL b h
termination_by sizeOf i
decreasing_by all_goals (simp_wf; subst hI; simp; omega)

theorem fragF3L_of_fragDL (l : List BInstr) (h : fragDL l = true) : fragF3L l = true := by
  generalize hI : l = I at h ⊢
  cases I with
  | nil => rfl
  | cons i is =>
    simp only [fragDL, fragF3L, Bool.and_eq_true] at h ⊢
    exact ⟨fragF3_of_fragD i h.1, fragF3L_of_fragDL is h.2⟩
termination_by sizeOf l
decreasing_by all_goals (simp_wf; subst hI; simp; omega)

end

mutual

theorem fragD_of_fragN (i : BInstr) (h : fragN i = true) : fragD i = true := by
  generalize hI : i = I at h ⊢
  cases I
  all_goals first
    | (simp_all [fragD, fragN]; done)
    | skip
  case block _ _ b =>
    simp only [fragD, fragN] at h ⊢; exact fragDL_of_fragNT b h
  case loop _ _ b =>
    simp only [fragD, fragN] at h ⊢; exact fragDL_of_fragNT b h
  case «if» _ _ t e =>
    simp only [fragD, fragN, Bool.and_eq_true] at h ⊢
    exact ⟨fragDL_of_fragNT t h.1, fragDL_of_fragNT e h.2⟩
  case tryTable _ _ _ b =>
    simp only [fragD, fragN] at h ⊢; exact fragDL_of_fragNT b h
termination_by sizeOf i
decreasing_by all_goals (simp_wf; subst hI; simp; omega)

theorem fragDL_of_fragNT (l : List BInstr) (h : fragNT l = true) : fragDL l = true := by
  generalize hI : l = I at h ⊢
  cases I with
  | nil => rfl
  | cons i is =>
    simp only [fragDL, Bool.and_eq_true]
    rcases fragNT_cons h with ⟨h₁, h₂⟩ | ⟨hp, rfl⟩
    · exact ⟨fragD_of_fragN i h₁, fragDL_of_fragNT is h₂⟩
    · exact ⟨by cases i <;> simp_all [fragD, termPoly], rfl⟩
termination_by sizeOf l
decreasing_by all_goals (simp_wf; subst hI; simp; omega)

end

/-! ## Modules -/

theorem moduleCtx_refUp (m : Module) (cd : Bool) : (moduleCtx m cd).RefUp := by
  intro r t h
  cases t <;> simp_all [moduleCtx, TypeEnv.closure, TypeEnv.valSub]

theorem refUp_body {C : Ctx} (R : C.RefUp) (ls : Array BValType) (rs : List BValType) :
    ({ C with locals := ls, returns := rs } : Ctx).RefUp := fun r t h => R r t h

/-- **The module verdict, characterized by `BodyB`** when every body is in `fragDL`. -/
theorem checkModule_ok_iff_bodyD {m : Module} {cd : Bool}
    (hF : ∀ c ∈ m.code, fragDL c.body = true) :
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
      checkBody_sound (fragF3L_of_fragDL _ (hF p.1 (mem_of_zipIdx hp'))) hb⟩
  · rintro ⟨hp, ht, hd, hb⟩
    have L := moduleCtx_subLaws (cd := cd) (checkTypes_wf ht)
    have R := moduleCtx_refUp m cd
    have hc : checkCodes m (moduleCtx m cd) m.code.zipIdx = .ok () :=
      checkCodes_of_mem fun p hp' => by
        obtain ⟨ps, rs, hft, hl, hB⟩ := hb p hp'
        exact checkCode_of_body hft hl
          (checkBody_completeD (subLaws_body L _ _) (refUp_body R _ _)
            (hF p.1 (mem_of_zipIdx hp')) hB)
    rw [checkModule_ok_iff]
    refine ⟨hp, ?_⟩
    simp only [checkCovered, ht, hd, hc, bind, Except.bind]

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate
