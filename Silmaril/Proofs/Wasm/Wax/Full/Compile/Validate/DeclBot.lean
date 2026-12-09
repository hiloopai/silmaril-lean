module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.DeclBot.Defs
import Silmaril.Wasm.Wax.Full.Compile.Validate.Body.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.Decl

public section

/-! # Declarative typing with bottom types: soundness of the checker on unreachable code -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate

open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Validate

/-- The declarative operand types a checker state stands for (bottom first). A
polymorphic state stands for any prefix below its operands. -/
def Inst (s : St) (xs : List Opd) : Prop :=
  ∃ pre, xs = pre ++ s.stk.reverse ∧ (s.unr = false → pre = [])

theorem inst_self (s : St) : Inst s s.stk.reverse := ⟨[], by simp, fun _ => rfl⟩

theorem inst_stOf {xs : List BValType} {ι : Init} {ys : List Opd} (h : Inst (stOf xs ι) ys) :
    ys = xs.map .val := by
  obtain ⟨pre, rfl, hp⟩ := h
  rw [hp rfl]; simp [stOf, vals]

theorem inst_kill (s : St) (ys : List Opd) : Inst s.kill ys := ⟨ys, by simp [St.kill], by simp [St.kill]⟩

theorem pop_back {s s₁ : St} {o : Opd} (h : s.pop = .ok (o, s₁)) {xs : List Opd}
    (hi : Inst s₁ xs) : Inst s (xs ++ [o]) ∧ s₁.init = s.init ∧ s₁.unr = s.unr := by
  obtain ⟨pre, rfl, hp⟩ := hi
  simp only [St.pop] at h
  split at h
  · rename_i o' r hs
    cases h
    refine ⟨⟨pre, by simp [hs], hp⟩, rfl, rfl⟩
  · rename_i hs
    split at h
    · rename_i hu
      cases h
      refine ⟨⟨pre ++ [.bot], by simp [hs], by simp [hu]⟩, rfl, rfl⟩
    · cases h

theorem popT_back {C : Ctx} {t : BValType} {s s₁ : St} (h : C.popT t s = .ok s₁) {xs : List Opd}
    (hi : Inst s₁ xs) :
    ∃ o, Inst s (xs ++ [o]) ∧ C.OMatches o t ∧ s₁.init = s.init ∧ s₁.unr = s.unr := by
  simp only [Ctx.popT, bind, Except.bind] at h
  cases hp : s.pop with
  | error e => rw [hp] at h; cases h
  | ok p =>
    obtain ⟨o, s₂⟩ := p
    rw [hp] at h
    cases o with
    | bot =>
      simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      obtain ⟨h₁, h₂, h₃⟩ := pop_back hp hi
      exact ⟨.bot, h₁, trivial, h₂, h₃⟩
    | botRef =>
      cases t with
      | ref r =>
        simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        obtain ⟨h₁, h₂, h₃⟩ := pop_back hp hi
        exact ⟨.botRef, h₁, ⟨_, rfl⟩, h₂, h₃⟩
      | _ => simp [bad] at h
    | val u =>
      by_cases hs : C.sub u t = true
      · simp only [hs, ite_true, pure, Except.pure, Except.ok.injEq] at h; subst h
        obtain ⟨h₁, h₂, h₃⟩ := pop_back hp hi
        exact ⟨.val u, h₁, .inr hs, h₂, h₃⟩
      · simp [hs, bad] at h

theorem popTs_back {C : Ctx} : ∀ {ts : List BValType} {s s₁ : St}, C.popTs ts s = .ok s₁ →
    ∀ {xs : List Opd}, Inst s₁ xs →
      ∃ a', Inst s (xs ++ a') ∧ C.OMatchesL a' ts ∧ s₁.init = s.init ∧ s₁.unr = s.unr
  | [], s, s₁, h, xs, hi => by
    simp only [Ctx.popTs, List.foldr_nil] at h; cases h
    exact ⟨[], by simpa using hi, trivial, rfl, rfl⟩
  | t :: ts, s, s₁, h, xs, hi => by
    rw [popTs_cons] at h
    cases h₁ : C.popTs ts s with
    | error e => simp [h₁, bind, Except.bind] at h
    | ok s₂ =>
      simp only [h₁, bind, Except.bind] at h
      obtain ⟨o, ho, hm, hi₁, hu₁⟩ := popT_back h hi
      obtain ⟨a', ha, hm', hi₂, hu₂⟩ := popTs_back h₁ ho
      exact ⟨o :: a', by simpa using ha, ⟨hm, hm'⟩, hi₁.trans hi₂, hu₁.trans hu₂⟩

theorem push_inst {s : St} {ts : List BValType} {ys : List Opd} (h : Inst (s.push ts) ys) :
    ∃ ys₁, ys = ys₁ ++ ts.map .val ∧ Inst s ys₁ := by
  obtain ⟨pre, rfl, hp⟩ := h
  exact ⟨pre ++ s.stk.reverse, by simp [St.push], ⟨pre, rfl, hp⟩⟩

theorem pushOpd_inst {s : St} {o : Opd} {ys : List Opd} (h : Inst (s.pushOpd o) ys) :
    ∃ ys₁, ys = ys₁ ++ [o] ∧ Inst s ys₁ := by
  obtain ⟨pre, rfl, hp⟩ := h
  exact ⟨pre ++ s.stk.reverse, by simp [St.pushOpd], ⟨pre, rfl, hp⟩⟩

theorem popRef_back {s s₁ : St} {r : Option (RefType Nat)} (h : s.popRef = .ok (r, s₁))
    {xs : List Opd} (hi : Inst s₁ xs) :
    ∃ o, Inst s (xs ++ [o]) ∧ s₁.init = s.init ∧ s₁.unr = s.unr ∧
      (∀ r', r = some r' → o = .val (.ref r')) ∧ (r = none → o = .bot ∨ o = .botRef) := by
  simp only [St.popRef, bind, Except.bind] at h
  cases hp : s.pop with
  | error e => simp [hp] at h
  | ok p =>
    obtain ⟨o, s₂⟩ := p
    rw [hp] at h
    cases o with
    | bot => simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
             obtain ⟨rfl, rfl⟩ := h; exact ⟨.bot, (pop_back hp hi).1, (pop_back hp hi).2.1, (pop_back hp hi).2.2,
        by simp, fun _ => .inl rfl⟩
    | botRef => simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h; exact ⟨.botRef, (pop_back hp hi).1, (pop_back hp hi).2.1,
        (pop_back hp hi).2.2, by simp, fun _ => .inr rfl⟩
    | val u =>
      cases u <;> simp [bad, pure, Except.pure] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, (pop_back hp hi).1, (pop_back hp hi).2.1, (pop_back hp hi).2.2,
        by simp, by simp⟩

/-! ## One step, backwards -/

/-- Every operand-type stack the checker's result stands for is reached declaratively
from one the checker's input stands for. -/
def StepB (C : Ctx) (s : St) (i : BInstr) (s' : St) : Prop :=
  ∀ ys, Inst s' ys → ∃ pre a b, Inst s (pre ++ a) ∧ ys = pre ++ b ∧ InstrB C s.init i a b s'.init

theorem apply_back {C : Ctx} {sig : Sig} {s s' : St} (h : C.apply sig s = .ok s') {ys : List Opd}
    (hi : Inst s' ys) :
    ∃ ys₁ a', ys = ys₁ ++ sig.2.map .val ∧ Inst s (ys₁ ++ a') ∧ C.OMatchesL a' sig.1 ∧
      s'.init = s.init := by
  simp only [Ctx.apply, bind, Except.bind] at h
  cases h₁ : C.popTs sig.1 s with
  | error e => rw [h₁] at h; cases h
  | ok s₁ =>
    rw [h₁] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    obtain ⟨ys₁, rfl, hy⟩ := push_inst hi
    obtain ⟨a', ha, hm, hin, -⟩ := popTs_back h₁ hy
    exact ⟨ys₁, a', rfl, ha, hm, hin⟩

theorem structured_of_inScope {i : BInstr} (h : inScope i = true) : structured i = false := by
  cases i <;> simp_all [inScope, structured]

theorem structured_of_plain {i : BInstr} (h : plainScope i = true) : structured i = false := by
  cases i <;> simp_all [plainScope, structured]

theorem stepB_ext {C : Ctx} {s s' : St} {i : BInstr} (he : inScope i = true)
    (h : checkInstr C s i = .ok s') : StepB C s i s' := by
  intro ys hy
  rw [checkInstr_ext he] at h
  split at h
  · rename_i sig hsig
    obtain ⟨ys₁, a', rfl, ha, hm, hin⟩ := apply_back h hy
    rw [hin]
    exact ⟨ys₁, a', _, ha, rfl,
      .lift (.ext (instrType?_eq_some_iff.mp hsig)) hm (structured_of_inScope he)⟩
  · cases h

theorem stepB_plain {C : Ctx} {s s' : St} {i : BInstr} (hp : plainScope i = true)
    (h : checkInstr C s i = .ok s') : StepB C s i s' := by
  intro ys hy
  rw [checkInstr_plain hp] at h
  split at h
  · rename_i sig hsig
    obtain ⟨ys₁, a', rfl, ha, hm, hin⟩ := apply_back h hy
    rw [hin]
    exact ⟨ys₁, a', _, ha, rfl, .lift (.plain hp hsig) hm (structured_of_plain hp)⟩
  · cases h

theorem omatches_refl (C : Ctx) (t : BValType) : C.OMatches (.val t) t := .inl rfl

/-- Any operand type matches some value type; a bottom reference matches a reference. -/
theorem omatches_some (C : Ctx) (o : Opd) : ∃ t, C.OMatches o t := by
  cases o with
  | val t => exact ⟨t, .inl rfl⟩
  | bot => exact ⟨.i32, trivial⟩
  | botRef => exact ⟨.ref ⟨true, .any⟩, ⟨_, rfl⟩⟩

theorem omatchesL_some (C : Ctx) : ∀ a : List Opd, ∃ a₀, C.OMatchesL a a₀
  | [] => ⟨[], trivial⟩
  | o :: a => by
    obtain ⟨t, ht⟩ := omatches_some C o
    obtain ⟨a₀, h⟩ := omatchesL_some C a
    exact ⟨t :: a₀, ht, h⟩

theorem omatchesL_append {C : Ctx} : ∀ {a b : List Opd} {c d : List BValType},
    C.OMatchesL a c → C.OMatchesL b d → C.OMatchesL (a ++ b) (c ++ d)
  | [], _, [], _, _, h => h
  | _ :: _, _, _ :: _, _, ⟨h₁, h₂⟩, h => ⟨h₁, omatchesL_append h₂ h⟩
  | [], _, _ :: _, _, h, _ | _ :: _, _, [], _, h, _ => h.elim

theorem stepB_nop {C : Ctx} {s s' : St} (h : checkInstr C s .nop = .ok s') :
    StepB C s .nop s' := by
  simp only [checkInstr, checkFlat, pure, Except.pure, Except.ok.injEq] at h; subst h
  intro ys hy
  exact ⟨ys, [], [], by simpa using hy, by simp, .lift .nop trivial rfl⟩

theorem stepB_drop {C : Ctx} {s s' : St} (h : checkInstr C s .drop = .ok s') :
    StepB C s .drop s' := by
  simp only [checkInstr, checkFlat, bind, Except.bind] at h
  cases hp : s.pop with
  | error e => rw [hp] at h; cases h
  | ok p =>
    obtain ⟨o, s₁⟩ := p
    rw [hp] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    intro ys hy
    obtain ⟨h₁, h₂, -⟩ := pop_back hp hy
    obtain ⟨t, ht⟩ := omatches_some C o
    rw [h₂]
    exact ⟨ys, [o], [], h₁, by simp, .lift (.drop t) ⟨ht, trivial⟩ rfl⟩

theorem stepB_unreachable {C : Ctx} {s s' : St} (h : checkInstr C s .unreachable = .ok s') :
    StepB C s .unreachable s' := by
  simp only [checkInstr, checkFlat, pure, Except.pure, Except.ok.injEq] at h; subst h
  intro ys _
  obtain ⟨a₀, hm⟩ := omatchesL_some C s.stk.reverse
  exact ⟨[], s.stk.reverse, ys, by rw [List.nil_append]; exact inst_self s, by simp,
    .poly (.unreachable a₀ []) rfl hm ys⟩

/-- A step that pops operands of types `ts` and then makes the stack polymorphic. -/
theorem popTs_kill_back {C : Ctx} {ts : List BValType} {s s₁ : St} (h : C.popTs ts s = .ok s₁)
    (_ys : List Opd) : ∃ a', Inst s (s₁.stk.reverse ++ a') ∧ C.OMatchesL a' ts ∧
      s₁.kill.init = s.init := by
  obtain ⟨a', ha, hm, hin, -⟩ := popTs_back h (inst_self s₁)
  exact ⟨a', ha, hm, by simp [St.kill, hin]⟩

theorem stepB_br {C : Ctx} {s s' : St} {l : Nat} (h : checkInstr C s (.br l) = .ok s') :
    StepB C s (.br l) s' := by
  simp only [checkInstr, checkFlat, Ctx.label, bind, Except.bind] at h
  cases hl : C.labels[l]? with
  | none => rw [hl] at h; cases h
  | some L =>
    rw [hl] at h; dsimp only at h
    rw [show (pure L : BM (List BValType)) = .ok L from rfl] at h; dsimp only at h
    cases h₁ : C.popTs L s with
    | error e => rw [h₁] at h; cases h
    | ok s₁ =>
      rw [h₁] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      intro ys _
      obtain ⟨a', ha, hm, hin⟩ := popTs_kill_back h₁ ys
      rw [hin]
      obtain ⟨a₀, hm₀⟩ := omatchesL_some C s₁.stk.reverse
      exact ⟨[], _, ys, by rw [List.nil_append]; exact ha, by simp,
        .poly (.br hl a₀ []) rfl (omatchesL_append hm₀ hm) ys⟩

theorem stepB_return {C : Ctx} {s s' : St} (h : checkInstr C s .return = .ok s') :
    StepB C s .return s' := by
  simp only [checkInstr, checkFlat, bind, Except.bind] at h
  cases h₁ : C.popTs C.returns s with
  | error e => rw [h₁] at h; cases h
  | ok s₁ =>
    rw [h₁] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    intro ys _
    obtain ⟨a', ha, hm, hin⟩ := popTs_kill_back h₁ ys
    rw [hin]
    obtain ⟨a₀, hm₀⟩ := omatchesL_some C s₁.stk.reverse
    exact ⟨[], _, ys, by rw [List.nil_append]; exact ha, by simp,
      .poly (.return a₀ []) rfl (omatchesL_append hm₀ hm) ys⟩

theorem stepB_throwRef {C : Ctx} {s s' : St} (h : checkInstr C s .throwRef = .ok s') :
    StepB C s .throwRef s' := by
  simp only [checkInstr, checkFlat, bind, Except.bind] at h
  cases h₁ : C.popT (.ref ⟨true, .exn⟩) s with
  | error e => rw [h₁] at h; cases h
  | ok s₁ =>
    rw [h₁] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    intro ys _
    obtain ⟨o, ho, hm, hin, -⟩ := popT_back h₁ (inst_self s₁)
    obtain ⟨a₀, hm₀⟩ := omatchesL_some C s₁.stk.reverse
    exact ⟨[], _, ys, by rw [List.nil_append]; exact ho, by simp, by
      rw [show s₁.kill.init = s.init by simp [St.kill, hin]]
      exact .poly (.throwRef a₀ []) rfl (omatchesL_append hm₀ (b := [o]) ⟨hm, trivial⟩) ys⟩

theorem stepB_throw {C : Ctx} {s s' : St} {t : Nat} (h : checkInstr C s (.throw t) = .ok s') :
    StepB C s (.throw t) s' := by
  simp only [checkInstr, checkFlat, Ctx.exnTag, bind, Except.bind] at h
  cases ht : C.tagType? t with
  | none => rw [ht] at h; cases h
  | some g =>
    obtain ⟨ps, rs⟩ := g
    cases rs with
    | cons _ _ => rw [ht] at h; cases h
    | nil =>
      rw [ht] at h; dsimp only at h
      rw [show (pure ps : BM (List BValType)) = .ok ps from rfl] at h; dsimp only at h
      cases h₁ : C.popTs ps s with
      | error e => rw [h₁] at h; cases h
      | ok s₁ =>
        rw [h₁] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        intro ys _
        obtain ⟨a', ha, hm, hin⟩ := popTs_kill_back h₁ ys
        rw [hin]
        obtain ⟨a₀, hm₀⟩ := omatchesL_some C s₁.stk.reverse
        exact ⟨[], _, ys, by rw [List.nil_append]; exact ha, by simp,
          .poly (.throw ht a₀ []) rfl (omatchesL_append hm₀ hm) ys⟩

theorem stepB_returnCall {C : Ctx} {s s' : St} {f : Nat}
    (h : checkInstr C s (.returnCall f) = .ok s') : StepB C s (.returnCall f) s' := by
  simp only [checkInstr, checkFlat] at h
  cases hf : C.funcSig? f with
  | none => rw [hf] at h; cases h
  | some sig =>
    obtain ⟨ps, rs⟩ := sig
    rw [hf] at h
    by_cases hr : C.subs rs C.returns = true
    · simp only [hr, bind, Except.bind] at h
      cases h₁ : C.popTs ps s with
      | error e => simp [h₁] at h
      | ok s₁ =>
        simp only [h₁, pure, Except.pure, ite_true, Except.ok.injEq] at h; subst h
        intro ys _
        obtain ⟨a', ha, hm, hin⟩ := popTs_kill_back h₁ ys
        rw [hin]
        obtain ⟨a₀, hm₀⟩ := omatchesL_some C s₁.stk.reverse
        exact ⟨[], _, ys, by rw [List.nil_append]; exact ha, by simp,
          .poly (.returnCall hf hr a₀ []) rfl (omatchesL_append hm₀ hm) ys⟩
    · simp [hr, bad, bind, Except.bind] at h

theorem stepB_returnCallRef {C : Ctx} {s s' : St} {x : Nat}
    (h : checkInstr C s (.returnCallRef x) = .ok s') : StepB C s (.returnCallRef x) s' := by
  simp only [checkInstr, checkFlat] at h
  cases hf : C.funcType? x with
  | none => rw [hf] at h; cases h
  | some sig =>
    obtain ⟨ps, rs⟩ := sig
    rw [hf] at h
    by_cases hr : C.subs rs C.returns = true
    · simp only [hr, bind, Except.bind] at h
      cases h₁ : C.popTs (ps ++ [refNullTo x]) s with
      | error e => simp [h₁] at h
      | ok s₁ =>
        simp only [h₁, pure, Except.pure, ite_true, Except.ok.injEq] at h; subst h
        intro ys _
        obtain ⟨a', ha, hm, hin⟩ := popTs_kill_back h₁ ys
        rw [hin]
        obtain ⟨a₀, hm₀⟩ := omatchesL_some C s₁.stk.reverse
        exact ⟨[], _, ys, by rw [List.nil_append]; exact ha, by simp,
          .poly (.returnCallRef hf hr a₀ []) rfl
            (by rw [List.append_assoc]; exact omatchesL_append hm₀ hm) ys⟩
    · simp [hr, bad, bind, Except.bind] at h

theorem stepB_returnCallIndirect {C : Ctx} {s s' : St} {tb tu : Nat}
    (h : checkInstr C s (.returnCallIndirect tb tu) = .ok s') :
    StepB C s (.returnCallIndirect tb tu) s' := by
  simp only [checkInstr, checkFlat] at h
  cases ht : C.tables[tb]? with
  | none => rw [ht] at h; cases h
  | some tt =>
    cases hf : C.funcType? tu with
    | none => rw [ht, hf] at h; cases h
    | some sig =>
      obtain ⟨ps, rs⟩ := sig
      rw [ht, hf] at h
      by_cases hft : C.sub (.ref tt.reftype) (.ref ⟨true, .func⟩) = true
      · by_cases hr : C.subs rs C.returns = true
        · simp only [hft, hr, bind, Except.bind] at h
          cases h₁ : C.popTs (ps ++ [addrVal tt.limits.addressType]) s with
          | error e => simp [h₁] at h
          | ok s₁ =>
            simp only [h₁, pure, Except.pure, ite_true, Except.ok.injEq] at h; subst h
            intro ys _
            obtain ⟨a', ha, hm, hin⟩ := popTs_kill_back h₁ ys
            rw [hin]
            obtain ⟨a₀, hm₀⟩ := omatchesL_some C s₁.stk.reverse
            exact ⟨[], _, ys, by rw [List.nil_append]; exact ha, by simp,
              .poly (.returnCallIndirect ht hft hf hr a₀ []) rfl
                (by rw [List.append_assoc]; exact omatchesL_append hm₀ hm) ys⟩
        · simp [hft, hr, bad, bind, Except.bind] at h
      · simp [hft, bad, bind, Except.bind] at h

theorem stepB_localGet {C : Ctx} {s s' : St} {x : Nat}
    (h : checkInstr C s (.localGet x) = .ok s') : StepB C s (.localGet x) s' := by
  simp only [checkInstr, checkFlat] at h
  split at h
  · rename_i t ht
    split at h
    · rename_i hc
      simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      intro ys hy
      obtain ⟨ys₁, rfl, hy₁⟩ := push_inst hy
      refine ⟨ys₁, [], _, by simpa using hy₁, rfl, .lift (.localGet ht ?_) trivial rfl⟩
      simp only [Bool.or_eq_true] at hc
      rcases hc with hc | hc
      · exact .inl hc
      · right; cases e : s.init[x]? <;> simp_all
    · cases h
  · cases h

theorem stepB_localSet {C : Ctx} {s s' : St} {x : Nat}
    (h : checkInstr C s (.localSet x) = .ok s') : StepB C s (.localSet x) s' := by
  simp only [checkInstr, checkFlat] at h
  split at h
  · rename_i t ht
    simp only [bind, Except.bind] at h
    cases h₁ : C.popT t s with
    | error e => rw [h₁] at h; cases h
    | ok s₁ =>
      rw [h₁] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      intro ys hy
      have hy' : Inst s₁ ys := hy
      obtain ⟨o, ho, hm, hin, -⟩ := popT_back h₁ hy'
      refine ⟨ys, [o], [], ho, by simp, ?_⟩
      simp only [hin]
      exact .lift (.localSet ht) ⟨hm, trivial⟩ rfl
  · cases h

theorem stepB_localTee {C : Ctx} {s s' : St} {x : Nat}
    (h : checkInstr C s (.localTee x) = .ok s') : StepB C s (.localTee x) s' := by
  simp only [checkInstr, checkFlat] at h
  split at h
  · rename_i t ht
    simp only [bind, Except.bind] at h
    cases h₁ : C.popT t s with
    | error e => rw [h₁] at h; cases h
    | ok s₁ =>
      rw [h₁] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      intro ys hy
      obtain ⟨ys₁, rfl, hy₁⟩ := push_inst hy
      have hy' : Inst s₁ ys₁ := hy₁
      obtain ⟨o, ho, hm, hin, -⟩ := popT_back h₁ hy'
      refine ⟨ys₁, [o], _, ho, rfl, ?_⟩
      simp only [St.push, hin]
      exact .lift (.localTee ht) ⟨hm, trivial⟩ rfl
  · cases h

theorem stepB_brIf {C : Ctx} {s s' : St} {l : Nat} (h : checkInstr C s (.brIf l) = .ok s') :
    StepB C s (.brIf l) s' := by
  simp only [checkInstr, checkFlat, Ctx.label, bind, Except.bind] at h
  cases hl : C.labels[l]? with
  | none => rw [hl] at h; cases h
  | some L =>
    rw [hl] at h; dsimp only at h
    rw [show (pure L : BM (List BValType)) = .ok L from rfl] at h; dsimp only at h
    cases h₁ : C.popT .i32 s with
    | error e => rw [h₁] at h; cases h
    | ok s₁ =>
      rw [h₁] at h; dsimp only at h
      cases h₂ : C.popTs L s₁ with
      | error e => rw [h₂] at h; cases h
      | ok s₂ =>
        rw [h₂] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        intro ys hy
        obtain ⟨ys₁, rfl, hy₁⟩ := push_inst hy
        obtain ⟨a', ha, hm, hin₂, -⟩ := popTs_back h₂ hy₁
        obtain ⟨c, hc, hmc, hin₁, -⟩ := popT_back h₁ ha
        refine ⟨ys₁, a' ++ [c], _, by simpa using hc, rfl, ?_⟩
        simp only [St.push, hin₂, hin₁]
        exact .lift (.brIf hl) (omatchesL_append hm ⟨hmc, trivial⟩) rfl

theorem stepB_refIsNull {C : Ctx} {s s' : St} (h : checkInstr C s .refIsNull = .ok s') :
    StepB C s .refIsNull s' := by
  simp only [checkInstr, checkFlat, bind, Except.bind] at h
  cases h₁ : s.popRef with
  | error e => rw [h₁] at h; cases h
  | ok p =>
    obtain ⟨r, s₁⟩ := p
    rw [h₁] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    intro ys hy
    obtain ⟨ys₁, rfl, hy₁⟩ := push_inst hy
    obtain ⟨o, ho, hin, -, hs, hn⟩ := popRef_back h₁ hy₁
    have : ∃ r', C.OMatches o (.ref r') := by
      cases r with
      | some r => exact ⟨r, by rw [hs r rfl]; exact .inl rfl⟩
      | none => rcases hn rfl with rfl | rfl
                · exact ⟨⟨true, .any⟩, trivial⟩
                · exact ⟨⟨true, .any⟩, ⟨_, rfl⟩⟩
    obtain ⟨r', hm⟩ := this
    refine ⟨ys₁, [o], _, ho, rfl, ?_⟩
    simp only [St.push, hin]
    exact .lift (.refIsNull r') ⟨hm, trivial⟩ rfl

theorem stepB_refAsNonNull {C : Ctx} {s s' : St} (h : checkInstr C s .refAsNonNull = .ok s') :
    StepB C s .refAsNonNull s' := by
  simp only [checkInstr, checkFlat, bind, Except.bind] at h
  cases h₁ : s.popRef with
  | error e => rw [h₁] at h; cases h
  | ok p =>
    obtain ⟨r, s₁⟩ := p
    rw [h₁] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    intro ys hy
    cases r with
    | some r =>
      obtain ⟨ys₁, rfl, hy₁⟩ := push_inst hy
      obtain ⟨o, ho, hin, -, hs, -⟩ := popRef_back h₁ hy₁
      obtain rfl := hs r rfl
      refine ⟨ys₁, [.val (.ref r)], _, ho, rfl, ?_⟩
      simp only [St.push, hin]
      exact .lift (.refAsNonNull r) ⟨.inl rfl, trivial⟩ rfl
    | none =>
      obtain ⟨ys₁, rfl, hy₁⟩ := pushOpd_inst hy
      obtain ⟨o, ho, hin, -, -, hn⟩ := popRef_back h₁ hy₁
      refine ⟨ys₁, [o], _, ho, rfl, ?_⟩
      simp only [St.pushOpd, hin]
      exact .refAsNonNullBot o (hn rfl)

theorem stepB_select {C : Ctx} {s s' : St} (h : checkInstr C s (.select none) = .ok s') :
    StepB C s (.select none) s' := by
  simp only [checkInstr, checkFlat, bind, Except.bind] at h
  cases h₁ : C.popT .i32 s with
  | error e => rw [h₁] at h; cases h
  | ok s₁ =>
    rw [h₁] at h; dsimp only at h
    cases h₂ : s₁.pop with
    | error e => rw [h₂] at h; cases h
    | ok p₂ =>
      obtain ⟨o₁, s₂⟩ := p₂
      rw [h₂] at h; dsimp only at h
      cases h₃ : s₂.pop with
      | error e => rw [h₃] at h; cases h
      | ok p₃ =>
        obtain ⟨o₂, s₃⟩ := p₃
        rw [h₃] at h; dsimp only at h
        intro ys hy
        -- the operands below the result, back to the input
        have back : ∀ {ys₁}, Inst s₃ ys₁ → ∃ c, Inst s (ys₁ ++ [o₂, o₁, c]) ∧
            C.OMatches c .i32 ∧ s₃.init = s.init := by
          intro ys₁ hy₁
          obtain ⟨h₃a, h₃b, -⟩ := pop_back h₃ hy₁
          obtain ⟨h₂a, h₂b, -⟩ := pop_back h₂ h₃a
          obtain ⟨c, hc, hmc, hin, -⟩ := popT_back h₁ h₂a
          exact ⟨c, by simpa using hc, hmc, h₃b.trans (h₂b.trans hin)⟩
        cases o₁ <;> cases o₂ <;> simp only [bad] at h
        case val.val t u =>
          split at h
          · rename_i hc
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            obtain ⟨hn, rfl⟩ := hc
            simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
            obtain ⟨ys₁, rfl, hy₁⟩ := push_inst hy
            obtain ⟨c, hc, hmc, hin⟩ := back hy₁
            refine ⟨ys₁, _, _, hc, rfl, ?_⟩
            simp only [St.push, hin]
            exact .lift (.select t hn) ⟨.inl rfl, .inl rfl, hmc, trivial⟩ rfl
          · cases h
        case val.bot t =>
          split at h
          · rename_i hn
            simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
            obtain ⟨ys₁, rfl, hy₁⟩ := push_inst hy
            obtain ⟨c, hc, hmc, hin⟩ := back hy₁
            refine ⟨ys₁, _, _, hc, rfl, ?_⟩
            simp only [St.push, hin]
            exact .selectBot (.val t) .bot c hn rfl hmc (.inr rfl)
          · cases h
        case bot.val t =>
          split at h
          · rename_i hn
            simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
            obtain ⟨ys₁, rfl, hy₁⟩ := push_inst hy
            obtain ⟨c, hc, hmc, hin⟩ := back hy₁
            refine ⟨ys₁, _, _, hc, rfl, ?_⟩
            simp only [St.push, hin]
            exact .selectBot .bot (.val t) c rfl hn hmc (.inl rfl)
          · cases h
        case bot.bot =>
          simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
          obtain ⟨ys₁, rfl, hy₁⟩ := pushOpd_inst hy
          obtain ⟨c, hc, hmc, hin⟩ := back hy₁
          refine ⟨ys₁, _, _, hc, rfl, ?_⟩
          simp only [St.pushOpd, hin]
          exact .selectBot .bot .bot c rfl rfl hmc (.inl rfl)
        all_goals cases h

theorem stepB_selectT {C : Ctx} {s s' : St} {ts : List BValType}
    (h : checkInstr C s (.select (some ts)) = .ok s') : StepB C s (.select (some ts)) s' := by
  match ts with
  | [t] =>
    simp only [checkInstr, checkFlat, bind, Except.bind] at h
    by_cases hv : C.valOk t = true
    · simp only [hv, ite_true] at h
      cases h₁ : C.popT .i32 s with
      | error e => rw [h₁] at h; cases h
      | ok s₁ =>
        rw [h₁] at h; dsimp only at h
        cases h₂ : C.popT t s₁ with
        | error e => rw [h₂] at h; cases h
        | ok s₂ =>
          rw [h₂] at h; dsimp only at h
          cases h₃ : C.popT t s₂ with
          | error e => rw [h₃] at h; cases h
          | ok s₃ =>
            rw [h₃] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
            intro ys hy
            obtain ⟨ys₁, rfl, hy₁⟩ := push_inst hy
            obtain ⟨o₂, h₃a, hm₂, hin₃, -⟩ := popT_back h₃ hy₁
            obtain ⟨o₁, h₂a, hm₁, hin₂, -⟩ := popT_back h₂ h₃a
            obtain ⟨c, h₁a, hmc, hin₁, -⟩ := popT_back h₁ h₂a
            refine ⟨ys₁, [o₂, o₁, c], _, by simpa using h₁a, rfl, ?_⟩
            simp only [St.push, hin₃, hin₂, hin₁]
            exact .lift (.selectT t hv) ⟨hm₂, hm₁, hmc, trivial⟩ rfl
    · simp [hv, bad] at h
  | [] => simp [checkInstr, checkFlat, bad] at h
  | _ :: _ :: _ => simp [checkInstr, checkFlat, bad] at h

theorem stepB_brOnNull {C : Ctx} {s s' : St} {l : Nat}
    (h : checkInstr C s (.brOnNull l) = .ok s') : StepB C s (.brOnNull l) s' := by
  simp only [checkInstr, checkFlat, Ctx.label, bind, Except.bind] at h
  cases hl : C.labels[l]? with
  | none => rw [hl] at h; cases h
  | some L =>
    rw [hl] at h; dsimp only at h
    rw [show (pure L : BM (List BValType)) = .ok L from rfl] at h; dsimp only at h
    cases h₁ : s.popRef with
    | error e => rw [h₁] at h; cases h
    | ok p =>
      obtain ⟨r, s₁⟩ := p
      rw [h₁] at h; dsimp only at h
      cases h₂ : C.popTs L s₁ with
      | error e => rw [h₂] at h; cases h
      | ok s₂ =>
        rw [h₂] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        intro ys hy
        cases r with
        | some r =>
          obtain ⟨ys₂, rfl, hy₂⟩ := push_inst hy
          obtain ⟨ys₁, rfl, hy₁⟩ := push_inst hy₂
          obtain ⟨a', ha, hm, hin₂, -⟩ := popTs_back h₂ hy₁
          obtain ⟨o, ho, hin₁, -, hs, -⟩ := popRef_back h₁ ha
          obtain rfl := hs r rfl
          refine ⟨ys₁, a' ++ [.val (.ref r)], (L ++ [(ValType.ref ⟨false, r.typ⟩ : BValType)]).map .val,
            by simpa using ho, by simp, ?_⟩
          simp only [St.push, hin₂, hin₁]
          have := InstrB.lift (C := C) (ι := s.init) (.brOnNull hl r)
            (omatchesL_append hm (b := [.val (.ref r)]) ⟨.inl rfl, trivial⟩) rfl
          simpa using this
        | none =>
          obtain ⟨ys₂, rfl, hy₂⟩ := pushOpd_inst hy
          obtain ⟨ys₁, rfl, hy₁⟩ := push_inst hy₂
          obtain ⟨a', ha, hm, hin₂, -⟩ := popTs_back h₂ hy₁
          obtain ⟨o, ho, hin₁, -, -, hn⟩ := popRef_back h₁ ha
          refine ⟨ys₁, a' ++ [o], L.map .val ++ [.botRef], by simpa using ho, by simp, ?_⟩
          simp only [St.pushOpd, St.push, hin₂, hin₁]
          exact .brOnNullBot hl hm o (hn rfl)

/-! ## `br_table`: every label sees the same operands -/

def sDrop1 (s : St) : St :=
  match s.stk with
  | _ :: r => { s with stk := r }
  | [] => s

def sHead (s : St) : Opd :=
  match s.stk with
  | o :: _ => o
  | [] => .bot

def sDropN (s : St) : Nat → St
  | 0 => s
  | k + 1 => sDrop1 (sDropN s k)

/-- The top `k` operands, bottom first, with `bot` below a polymorphic stack's bottom. -/
def sTop (s : St) : Nat → List Opd
  | 0 => []
  | k + 1 => sHead (sDropN s k) :: sTop s k

theorem pop_eq {s s₁ : St} {o : Opd} (h : s.pop = .ok (o, s₁)) : o = sHead s ∧ s₁ = sDrop1 s := by
  simp only [St.pop] at h
  split at h
  · rename_i o' r hs
    cases h; simp [sHead, sDrop1, hs]
  · rename_i hs
    split at h
    · cases h; simp [sHead, sDrop1, hs]
    · cases h

theorem popT_eq {C : Ctx} {t : BValType} {s s₁ : St} (h : C.popT t s = .ok s₁) :
    s₁ = sDrop1 s ∧ C.OMatches (sHead s) t := by
  simp only [Ctx.popT, bind, Except.bind] at h
  cases hp : s.pop with
  | error e => rw [hp] at h; cases h
  | ok p =>
    obtain ⟨o, s₂⟩ := p
    obtain ⟨rfl, rfl⟩ := pop_eq hp
    rw [hp] at h
    cases ho : sHead s with
    | bot => rw [ho] at h; simp only [pure, Except.pure, Except.ok.injEq] at h
             exact ⟨h.symm, trivial⟩
    | botRef =>
      rw [ho] at h
      cases t with
      | ref r => simp only [pure, Except.pure, Except.ok.injEq] at h; exact ⟨h.symm, ⟨_, rfl⟩⟩
      | _ => simp [bad] at h
    | val u =>
      rw [ho] at h
      by_cases hs : C.sub u t = true
      · simp only [hs, ite_true, pure, Except.pure, Except.ok.injEq] at h
        exact ⟨h.symm, .inr hs⟩
      · simp [hs, bad] at h

theorem popTs_eq {C : Ctx} : ∀ {ts : List BValType} {s s₁ : St}, C.popTs ts s = .ok s₁ →
    s₁ = sDropN s ts.length ∧ C.OMatchesL (sTop s ts.length) ts
  | [], s, s₁, h => by
    simp only [Ctx.popTs, List.foldr_nil] at h; cases h; exact ⟨rfl, trivial⟩
  | t :: ts, s, s₁, h => by
    rw [popTs_cons] at h
    cases h₁ : C.popTs ts s with
    | error e => rw [h₁] at h; cases h
    | ok s₂ =>
      rw [h₁] at h
      obtain ⟨rfl, hm⟩ := popTs_eq h₁
      obtain ⟨rfl, ht⟩ := popT_eq h
      exact ⟨rfl, ht, hm⟩

theorem popT_head {C : Ctx} {t : BValType} {s s₁ : St} (h : C.popT t s = .ok s₁) {xs : List Opd}
    (hi : Inst s₁ xs) : Inst s (xs ++ [sHead s]) := by
  have hs₁ := (popT_eq h).1
  simp only [Ctx.popT, bind, Except.bind] at h
  cases hp : s.pop with
  | error e => rw [hp] at h; cases h
  | ok p =>
    obtain ⟨o', s₂⟩ := p
    obtain ⟨rfl, rfl⟩ := pop_eq hp
    rw [hs₁] at hi
    exact (pop_back hp hi).1

theorem popTs_top {C : Ctx} : ∀ {ts : List BValType} {s s₁ : St}, C.popTs ts s = .ok s₁ →
    ∀ {xs : List Opd}, Inst s₁ xs → Inst s (xs ++ sTop s ts.length)
  | [], s, s₁, h, xs, hi => by
    simp only [Ctx.popTs, List.foldr_nil] at h; cases h; simpa [sTop] using hi
  | t :: ts, s, s₁, h, xs, hi => by
    rw [popTs_cons] at h
    cases h₁ : C.popTs ts s with
    | error e => rw [h₁] at h; cases h
    | ok s₂ =>
      rw [h₁] at h
      have h₂ := popT_head h hi
      have h₃ := popTs_top h₁ h₂
      rw [(popTs_eq h₁).1] at h₃
      simpa [sTop] using h₃

/-- The arity loop of `br_table`: every listed label exists, has the default's arity, and
its operand types can be popped. -/
theorem brTable_loop {C : Ctx} {s₀ : St} {Ld : List BValType} :
    ∀ {ls : List Nat} {u : PUnit},
      (forIn ls PUnit.unit fun l (_ : PUnit) => do
          let L ← C.label l
          if (L.length != Ld.length) = true then do
              bad "br_table labels differ in arity"
              let _ ← C.popTs L s₀
              pure (ForInStep.yield PUnit.unit)
            else do
              let _ ← C.popTs L s₀
              pure (ForInStep.yield PUnit.unit) : BM PUnit) = .ok u →
      ∀ l ∈ ls, ∃ L s₂, C.labels[l]? = some L ∧ L.length = Ld.length ∧ C.popTs L s₀ = .ok s₂
  | [], _, _, l, hl => by cases hl
  | l :: ls, u, h, l', hl' => by
    rw [List.forIn_cons] at h
    obtain ⟨r, hr, h⟩ := ebind_ok h
    obtain ⟨L, hL, hr⟩ := ebind_ok hr
    have hlab : C.labels[l]? = some L := by
      simp only [Ctx.label] at hL; split at hL <;> simp_all [bad, pure, Except.pure]
    split at hr
    · obtain ⟨_, he, -⟩ := ebind_ok hr; cases he
    · rename_i hlen
      obtain ⟨s₂, hp, hr⟩ := ebind_ok hr
      simp only [pure, Except.pure, Except.ok.injEq] at hr; subst hr
      rcases List.mem_cons.mp hl' with rfl | hl'
      · exact ⟨L, s₂, hlab, by simpa using hlen, hp⟩
      · exact brTable_loop h l' hl'

theorem stepB_brTable {C : Ctx} {s s' : St} {ls : List Nat} {d : Nat}
    (h : checkInstr C s (.brTable ls d) = .ok s') : StepB C s (.brTable ls d) s' := by
  simp only [checkInstr, checkFlat] at h
  obtain ⟨s₀, h₀, h⟩ := ebind_ok h
  obtain ⟨Ld, hLd, h⟩ := ebind_ok h
  have hd : C.labels[d]? = some Ld := by
    simp only [Ctx.label] at hLd; split at hLd <;> simp_all [bad, pure, Except.pure]
  obtain ⟨u, hloop, h⟩ := ebind_ok h
  obtain ⟨s₁, h₁, h⟩ := ebind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
  intro ys _
  obtain ⟨_, -, -, hin₁, -⟩ := popTs_back h₁ (inst_self s₁)
  obtain ⟨_, -, -, hin₀, -⟩ := popT_back h₀ (inst_self s₀)
  have hx := popT_head h₀ (popTs_top h₁ (inst_self s₁))
  refine ⟨[], s₁.stk.reverse ++ sTop s₀ Ld.length ++ [sHead s], ys, by simpa using hx, by simp, ?_⟩
  rw [show s₁.kill.init = s.init by simp only [St.kill]; rw [hin₁, hin₀]]
  refine .brTable (fun l hl => ?_) (sHead s) (popT_eq h₀).2 s₁.stk.reverse ys
  rcases List.mem_cons.mp hl with rfl | hl
  · exact ⟨Ld, hd, (popTs_eq h₁).2⟩
  · obtain ⟨L, s₂, hL, hlen, hp⟩ := brTable_loop hloop l hl
    exact ⟨L, hL, by rw [← hlen]; exact (popTs_eq hp).2⟩

/-! ## `br_on_non_null` and the branching casts -/

theorem label_ok {C : Ctx} {l : Nat} {L : List BValType} (h : C.label l = .ok L) :
    C.labels[l]? = some L := by
  simp only [Ctx.label] at h; split at h <;> simp_all [bad, pure, Except.pure]

theorem labelLastRef_ok {C : Ctx} {l : Nat} {L : List BValType} {t : BValType}
    (h : C.labelLastRef l = .ok (L, t)) : C.labels[l]? = some (L ++ [t]) ∧ ∃ r, t = .ref r := by
  unfold Ctx.labelLastRef at h
  obtain ⟨ts, hts, h⟩ := ebind_ok h
  split at h
  · rename_i t' r hl
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨?_, r, rfl⟩
    rw [label_ok hts]
    rcases List.eq_nil_or_concat ts with rfl | ⟨L', b, rfl⟩
    · simp at hl
    · simp_all
  · simp [bad] at h

theorem stepB_brOnNonNull {C : Ctx} {s s' : St} {l : Nat}
    (h : checkInstr C s (.brOnNonNull l) = .ok s') : StepB C s (.brOnNonNull l) s' := by
  simp only [checkInstr, checkFlat, bind, Except.bind] at h
  cases hlr : C.labelLastRef l with
  | error e => rw [hlr] at h; cases h
  | ok p =>
    obtain ⟨L, tl⟩ := p
    rw [hlr] at h; dsimp only at h
    obtain ⟨hl, ⟨rt, rfl⟩⟩ := labelLastRef_ok hlr
    cases hpr : s.popRef with
    | error e => rw [hpr] at h; cases h
    | ok p =>
      obtain ⟨r, s₁⟩ := p
      rw [hpr] at h; dsimp only at h
      -- the check on a known operand
      have hsub : ∀ r', r = some r' → C.sub (.ref ⟨false, r'.typ⟩) (.ref rt) = true := by
        intro r' hr; subst hr; dsimp only at h
        split at h
        · assumption
        · simp [bad] at h
      have h' : (C.popTs L s₁ >>= fun s₂ => pure (s₂.push L) : BM St) = .ok s' := by
        cases r with
        | none => exact h
        | some r' =>
          dsimp only at h; split at h
          · exact h
          · simp [bad] at h
      obtain ⟨s₂, h₂, h⟩ := ebind_ok h'
      simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      intro ys hy
      obtain ⟨ys₁, rfl, hy₁⟩ := push_inst hy
      obtain ⟨a', ha, hm, hin₂, -⟩ := popTs_back h₂ hy₁
      obtain ⟨o, ho, hin₁, -, hs, hn⟩ := popRef_back hpr ha
      refine ⟨ys₁, a' ++ [o], L.map .val, by simpa using ho, rfl, ?_⟩
      simp only [St.push, hin₂, hin₁]
      cases r with
      | some r =>
        obtain rfl := hs r rfl
        exact .lift (.brOnNonNull hl r (hsub r rfl)) (omatchesL_append hm ⟨.inl rfl, trivial⟩) rfl
      | none => exact .brOnNonNullBot hl ⟨rt, rfl⟩ hm o (hn rfl)

theorem stepB_brCast {C : Ctx} {s s' : St} {l : Nat} {r₁ r₂ : RefType Nat} {fail : Bool}
    (h : C.brCast l r₁ r₂ fail s = .ok s') :
    StepB C s (if fail then .brOnCastFail l r₁ r₂ else .brOnCast l r₁ r₂) s' := by
  have hcast : C.castOk r₁ r₂ = true := by
    cases hco : C.castOk r₁ r₂
    · simp [Ctx.brCast, hco, bad, bind, Except.bind] at h
    · rfl
  simp only [Ctx.brCast, hcast, bind, Except.bind, pure, Except.pure] at h
  cases hlr : C.labelLastRef l with
  | error e => rw [hlr] at h; cases h
  | ok p =>
    obtain ⟨L, tl⟩ := p
    rw [hlr] at h; dsimp only at h
    obtain ⟨hl, -⟩ := labelLastRef_ok hlr
    have hto : C.sub (.ref (if fail then Ctx.diff r₁ r₂ else r₂)) tl = true := by
      cases hs : C.sub (.ref (if fail then Ctx.diff r₁ r₂ else r₂)) tl
      · simp [hs, bad] at h
      · rfl
    simp only [hto] at h
    cases h₀ : C.popT (.ref r₁) s with
    | error e => rw [h₀] at h; cases h
    | ok s₀ =>
      rw [h₀] at h; dsimp only at h
      cases h₁ : C.popTs L s₀ with
      | error e => rw [h₁] at h; cases h
      | ok s₁ =>
        rw [h₁] at h; simp only [ite_true, Except.ok.injEq] at h; subst h
        intro ys hy
        obtain ⟨ys₂, rfl, hy₂⟩ := push_inst hy
        obtain ⟨ys₁, rfl, hy₁⟩ := push_inst hy₂
        obtain ⟨a', ha, hm, hin₁, -⟩ := popTs_back h₁ hy₁
        obtain ⟨o, ho, hmo, hin₀, -⟩ := popT_back h₀ ha
        simp only [St.push, hin₁, hin₀]
        cases fail with
        | false =>
          refine ⟨ys₁, a' ++ [o], (L ++ [(ValType.ref (Ctx.diff r₁ r₂) : BValType)]).map .val,
            by simpa using ho, by simp, ?_⟩
          exact .lift (.brOnCast hl hcast (by simpa using hto))
            (omatchesL_append hm (b := [o]) ⟨hmo, trivial⟩) rfl
        | true =>
          refine ⟨ys₁, a' ++ [o], (L ++ [(ValType.ref r₂ : BValType)]).map .val,
            by simpa using ho, by simp, ?_⟩
          exact .lift (.brOnCastFail hl hcast (by simpa using hto))
            (omatchesL_append hm (b := [o]) ⟨hmo, trivial⟩) rfl

/-! ## Conversions and descriptor reads and casts -/

theorem stepB_externConvertAny {C : Ctx} {s s' : St}
    (h : checkInstr C s .externConvertAny = .ok s') : StepB C s .externConvertAny s' := by
  simp only [checkInstr, checkFlat, bind, Except.bind] at h
  cases hpr : s.popRef with
  | error e => rw [hpr] at h; cases h
  | ok p =>
    obtain ⟨r, s₁⟩ := p
    rw [hpr] at h; dsimp only at h
    intro ys hy
    cases r with
    | some r =>
      dsimp only at h
      by_cases hs : C.sub (.ref r) (.ref ⟨true, .any⟩) = true
      · simp only [hs, ite_true, pure, Except.pure, Except.ok.injEq] at h; subst h
        obtain ⟨ys₁, rfl, hy₁⟩ := push_inst hy
        obtain ⟨o, ho, hin, -, hr, -⟩ := popRef_back hpr hy₁
        obtain rfl := hr r rfl
        refine ⟨ys₁, [.val (.ref r)], _, ho, rfl, ?_⟩
        simp only [St.push, hin]
        exact .lift (.externConvertAny r hs) ⟨.inl rfl, trivial⟩ rfl
      · simp [hs, bad] at h
    | none =>
      dsimp only at h
      simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      obtain ⟨ys₁, rfl, hy₁⟩ := push_inst hy
      obtain ⟨o, ho, hin, -, -, hn⟩ := popRef_back hpr hy₁
      refine ⟨ys₁, [o], _, ho, rfl, ?_⟩
      simp only [St.push, hin]
      exact .externConvertAnyBot o (hn rfl)

theorem stepB_anyConvertExtern {C : Ctx} {s s' : St}
    (h : checkInstr C s .anyConvertExtern = .ok s') : StepB C s .anyConvertExtern s' := by
  simp only [checkInstr, checkFlat, bind, Except.bind] at h
  cases hpr : s.popRef with
  | error e => rw [hpr] at h; cases h
  | ok p =>
    obtain ⟨r, s₁⟩ := p
    rw [hpr] at h; dsimp only at h
    intro ys hy
    cases r with
    | some r =>
      dsimp only at h
      by_cases hs : C.sub (.ref r) (.ref ⟨true, .extern⟩) = true
      · simp only [hs, ite_true, pure, Except.pure, Except.ok.injEq] at h; subst h
        obtain ⟨ys₁, rfl, hy₁⟩ := push_inst hy
        obtain ⟨o, ho, hin, -, hr, -⟩ := popRef_back hpr hy₁
        obtain rfl := hr r rfl
        refine ⟨ys₁, [.val (.ref r)], _, ho, rfl, ?_⟩
        simp only [St.push, hin]
        exact .lift (.anyConvertExtern r hs) ⟨.inl rfl, trivial⟩ rfl
      · simp [hs, bad] at h
    | none =>
      dsimp only at h
      simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      obtain ⟨ys₁, rfl, hy₁⟩ := push_inst hy
      obtain ⟨o, ho, hin, -, -, hn⟩ := popRef_back hpr hy₁
      refine ⟨ys₁, [o], _, ho, rfl, ?_⟩
      simp only [St.push, hin]
      exact .anyConvertExternBot o (hn rfl)

theorem stepB_refGetDesc {C : Ctx} {s s' : St} {x : Nat}
    (h : checkInstr C s (.refGetDesc x) = .ok s') : StepB C s (.refGetDesc x) s' := by
  simp only [checkInstr, checkFlat] at h
  split at h
  · rename_i fs sup fin d b hx
    simp only [bind, Except.bind] at h
    cases hpr : s.popRef with
    | error e => rw [hpr] at h; cases h
    | ok p =>
      obtain ⟨r, s₁⟩ := p
      rw [hpr] at h; dsimp only at h
      intro ys hy
      cases r with
      | none =>
        simp only [pure, Except.pure, ite_true, Except.ok.injEq] at h; subst h
        obtain ⟨ys₁, rfl, hy₁⟩ := push_inst hy
        obtain ⟨o, ho, hin, -, -, hn⟩ := popRef_back hpr hy₁
        refine ⟨ys₁, [o], _, ho, rfl, ?_⟩
        simp only [St.push, hin]
        refine .lift (.refGetDesc true ⟨fs, fin, sup, b, hx⟩) ⟨?_, trivial⟩ rfl
        rcases hn rfl with rfl | rfl
        · trivial
        · exact ⟨_, rfl⟩
      | some r =>
        dsimp only at h
        by_cases hs : C.sub (.ref r) (refNullTo x) = true
        · simp only [hs, ite_true, pure, Except.pure, Except.ok.injEq] at h; subst h
          obtain ⟨ys₁, rfl, hy₁⟩ := push_inst hy
          obtain ⟨o, ho, hin, -, hr, -⟩ := popRef_back hpr hy₁
          obtain rfl := hr r rfl
          refine ⟨ys₁, [.val (.ref r)], _, ho, rfl, ?_⟩
          simp only [St.push, hin]
          refine .lift (.refGetDesc (C.sub (.ref r) (.ref ⟨true, .exact x⟩))
            ⟨fs, fin, sup, b, hx⟩) ⟨.inr ?_, trivial⟩ rfl
          cases he : C.sub (.ref r) (.ref ⟨true, .exact x⟩) <;> simp_all [refNullTo]
        · simp [hs, bad] at h
  · simp [bad] at h

theorem stepB_refCastDescEq {C : Ctx} {s s' : St} {r : RefType Nat}
    (h : checkInstr C s (.refCastDescEq r) = .ok s') : StepB C s (.refCastDescEq r) s' := by
  simp only [checkInstr, checkFlat] at h
  split at h
  · rename_i t ht
    obtain ⟨d, hd, h⟩ := ebind_ok h
    obtain ⟨s₀, h₀, h⟩ := ebind_ok h
    obtain ⟨s₁, h₁, h⟩ := ebind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    intro ys hy
    obtain ⟨ys₁, rfl, hy₁⟩ := push_inst hy
    obtain ⟨o₁, ho₁, hm₁, hin₁, -⟩ := popT_back h₁ hy₁
    obtain ⟨o₀, ho₀, hm₀, hin₀, -⟩ := popT_back h₀ ho₁
    refine ⟨ys₁, [o₁, o₀], _, by simpa using ho₀, rfl, ?_⟩
    simp only [St.push, hin₁, hin₀]
    exact .lift (.refCastDescEq ht hd) ⟨hm₁, hm₀, trivial⟩ rfl
  · simp [bad] at h

/-- What a successful `brCast` establishes. -/
theorem brCast_parts {C : Ctx} {s s' : St} {l : Nat} {r₁ r₂ : RefType Nat} {fail : Bool}
    (h : C.brCast l r₁ r₂ fail s = .ok s') : C.castOk r₁ r₂ = true ∧ ∃ L tl s₀ s₁,
      C.labels[l]? = some (L ++ [tl]) ∧
      C.sub (.ref (if fail then Ctx.diff r₁ r₂ else r₂)) tl = true ∧
      C.popT (.ref r₁) s = .ok s₀ ∧ C.popTs L s₀ = .ok s₁ ∧
      s' = (s₁.push L).push [.ref (if fail then r₂ else Ctx.diff r₁ r₂)] := by
  have hcast : C.castOk r₁ r₂ = true := by
    cases hco : C.castOk r₁ r₂
    · simp [Ctx.brCast, hco, bad, bind, Except.bind] at h
    · rfl
  simp only [Ctx.brCast, hcast, bind, Except.bind, pure, Except.pure] at h
  refine ⟨hcast, ?_⟩
  cases hlr : C.labelLastRef l with
  | error e => rw [hlr] at h; cases h
  | ok p =>
    obtain ⟨L, tl⟩ := p
    rw [hlr] at h; dsimp only at h
    obtain ⟨hl, -⟩ := labelLastRef_ok hlr
    have hto : C.sub (.ref (if fail then Ctx.diff r₁ r₂ else r₂)) tl = true := by
      cases hs : C.sub (.ref (if fail then Ctx.diff r₁ r₂ else r₂)) tl
      · simp [hs, bad] at h
      · rfl
    simp only [hto] at h
    cases h₀ : C.popT (.ref r₁) s with
    | error e => rw [h₀] at h; cases h
    | ok s₀ =>
      rw [h₀] at h; dsimp only at h
      cases h₁ : C.popTs L s₀ with
      | error e => rw [h₁] at h; cases h
      | ok s₁ =>
        rw [h₁] at h; simp only [ite_true, Except.ok.injEq] at h
        exact ⟨L, tl, s₀, s₁, hl, hto, rfl, h₁, h.symm⟩

theorem stepB_brOnCastDescEq {C : Ctx} {s s' : St} {l : Nat} {r₁ r₂ : RefType Nat}
    {fail : Bool}
    (h : (do let d ← C.descOperand r₂.typ; C.brCast l r₁ r₂ fail (← C.popT d s)) = .ok s') :
    StepB C s (if fail then .brOnCastDescEqFail l r₁ r₂ else .brOnCastDescEq l r₁ r₂) s' := by
  obtain ⟨d, hd, h⟩ := ebind_ok h
  obtain ⟨sd, hsd, h⟩ := ebind_ok h
  obtain ⟨hcast, L, tl, s₀, s₁, hl, hto, h₀, h₁, rfl⟩ := brCast_parts h
  intro ys hy
  obtain ⟨ys₂, rfl, hy₂⟩ := push_inst hy
  obtain ⟨ys₁, rfl, hy₁⟩ := push_inst hy₂
  obtain ⟨a', ha, hm, hin₁, -⟩ := popTs_back h₁ hy₁
  obtain ⟨o, ho, hmo, hin₀, -⟩ := popT_back h₀ ha
  obtain ⟨od, hod, hmd, hind, -⟩ := popT_back hsd ho
  simp only [St.push, hin₁, hin₀, hind]
  cases fail with
  | false =>
    refine ⟨ys₁, a' ++ [o, od], (L ++ [(ValType.ref (Ctx.diff r₁ r₂) : BValType)]).map .val,
      by simpa using hod, by simp, ?_⟩
    exact .lift (.brOnCastDescEq hl hcast (by simpa using hto) hd)
      (omatchesL_append hm (b := [o, od]) ⟨hmo, hmd, trivial⟩) rfl
  | true =>
    refine ⟨ys₁, a' ++ [o, od], (L ++ [(ValType.ref r₂ : BValType)]).map .val,
      by simpa using hod, by simp, ?_⟩
    exact .lift (.brOnCastDescEqFail hl hcast (by simpa using hto) hd)
      (omatchesL_append hm (b := [o, od]) ⟨hmo, hmd, trivial⟩) rfl

/-! ## Blocks and sequences -/

theorem omatchesL_withLabel {C : Ctx} {l : List BValType} :
    ∀ {xs : List Opd} {ys : List BValType}, C.OMatchesL xs ys → (C.withLabel l).OMatchesL xs ys
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h₁, h₂⟩ => ⟨h₁, omatchesL_withLabel h₂⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem omatchesL_of_sub {C C' : Ctx} (hC : C'.sub = C.sub) :
    ∀ {xs : List Opd} {ys : List BValType}, C.OMatchesL xs ys → C'.OMatchesL xs ys
  | [], [], _ => trivial
  | o :: _, _ :: _, ⟨h₁, h₂⟩ => by
    refine ⟨?_, omatchesL_of_sub hC h₂⟩
    cases o <;> simp_all [Ctx.OMatches, Ctx.Matches]
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem finish_back {C : Ctx} {rs : List BValType} {s : St} (h : C.finish rs s = .ok ()) :
    ∃ ys, Inst s ys ∧ C.OMatchesL ys rs := by
  simp only [Ctx.finish, bind, Except.bind] at h
  cases h₁ : C.popTs rs s with
  | error e => rw [h₁] at h; cases h
  | ok s₁ =>
    rw [h₁] at h; dsimp only at h
    split at h
    · rename_i he
      have hi : Inst s₁ [] := ⟨[], by simp [List.isEmpty_iff.mp he], fun _ => rfl⟩
      obtain ⟨a', ha, hm, -, -⟩ := popTs_back h₁ hi
      exact ⟨a', by simpa using ha, hm⟩
    · cases h

theorem body_back {C C' : Ctx} {ps rs : List BValType} {ι : Init} {body : List BInstr}
    {β : Type} {k : BM β} {s : β} (hC : C'.sub = C.sub)
    (seq : ∀ {s'}, checkSeq C' (stOf ps ι) body = .ok s' → ∀ ys, Inst s' ys →
      ∃ xs, Inst (stOf ps ι) xs ∧ SeqB C' ι body xs ys s'.init)
    (h : (do
      let inner ← checkSeq C' (stOf ps ι) body
      Ctx.finish C rs inner
      k : BM β) = .ok s) :
    (∃ ι', SeqOkB C' ι body (ps.map .val) rs ι') ∧ k = .ok s := by
  simp only [bind, Except.bind] at h
  cases h₂ : checkSeq C' (stOf ps ι) body with
  | error err => rw [h₂] at h; cases h
  | ok s₂ =>
    rw [h₂] at h; dsimp only at h
    cases h₃ : C.finish rs s₂ with
    | error err => rw [h₃] at h; cases h
    | ok u =>
      rw [h₃] at h; dsimp only at h
      obtain ⟨ys, hy, hm⟩ := finish_back h₃
      obtain ⟨xs, hx, ht⟩ := seq h₂ ys hy
      rw [inst_stOf hx] at ht
      have hm' : C'.OMatchesL ys rs := omatchesL_of_sub hC hm
      exact ⟨⟨s₂.init, ⟨ht, hm'⟩⟩, h⟩

theorem try_sizeOf_le (l : Spelling.binary.Label) (bt : Option (BlockType Spelling.binary))
    (body : List BInstr) (cs : List (Spelling.binary.Idx × List (Instr Spelling.binary)))
    (ca : Option (List BInstr)) :
    sizeOf (Instr.try (R := Spelling.binary) () none [] cs none) ≤
      sizeOf (Instr.try (R := Spelling.binary) l bt body cs ca) := by
  obtain rfl : l = () := rfl
  simp only [Instr.try.sizeOf_spec]
  have h₁ : sizeOf (none : Option (BlockType Spelling.binary)) ≤ sizeOf bt := by cases bt <;> simp
  have h₂ : sizeOf ([] : List BInstr) ≤ sizeOf body := by cases body <;> simp <;> omega
  have h₃ : sizeOf (none : Option (List BInstr)) ≤ sizeOf ca := by cases ca <;> simp
  omega

theorem finish_seqOk {C C' : Ctx} (hC : C'.sub = C.sub) {xs : List BValType} {ι : Init}
    {body : List BInstr} {sh : St} {rs : List BValType}
    (seq : ∀ {s'}, checkSeq C' (stOf xs ι) body = .ok s' → ∀ ys, Inst s' ys →
      ∃ xs', Inst (stOf xs ι) xs' ∧ SeqB C' ι body xs' ys s'.init)
    (h : checkSeq C' (stOf xs ι) body = .ok sh) (hfin : C.finish rs sh = .ok ()) :
    SeqOkB C' ι body (xs.map .val) rs sh.init := by
  obtain ⟨ys, hy, hm⟩ := finish_back hfin
  obtain ⟨xs', hx, ht⟩ := seq h ys hy
  rw [inst_stOf hx] at ht
  exact ⟨ht, omatchesL_of_sub hC hm⟩

mutual

theorem step_back (i : BInstr) (hf : fragF3 i = true) {C : Ctx} {s s' : St}
    (h : checkInstr C s i = .ok s') : StepB C s i s' := by
  by_cases he : inScope i = true
  · exact stepB_ext he h
  by_cases hp : plainScope i = true
  · exact stepB_plain hp h
  cases i
  case block l bt body =>
    obtain rfl : l = () := rfl
    simp only [checkInstr, bind, Except.bind] at h
    cases hb : C.blockSig bt with
    | error e => rw [hb] at h; cases h
    | ok sig =>
      obtain ⟨ps, rs⟩ := sig
      rw [hb] at h; dsimp only at h
      cases h₁ : C.popTs ps s with
      | error e => rw [h₁] at h; cases h
      | ok s₁ =>
        rw [h₁] at h; dsimp only at h
        obtain ⟨⟨ι', hok⟩, hk⟩ := body_back (C' := C.withLabel rs) (C := C) rfl
          (fun h' => seq_back body (by simpa [fragF3] using hf) h') h
        simp only [pure, Except.pure, Except.ok.injEq] at hk; subst hk
        intro ys hy
        obtain ⟨ys₁, rfl, hy₁⟩ := push_inst hy
        obtain ⟨a', ha, hm, hin, -⟩ := popTs_back h₁ hy₁
        refine ⟨ys₁, a', _, ha, rfl, ?_⟩
        simp only [St.push, hin]
        exact .block (blockSig_ok hb) hm (by simpa [stOf, hin] using hok)
  case loop l bt body =>
    obtain rfl : l = () := rfl
    simp only [checkInstr, bind, Except.bind] at h
    cases hb : C.blockSig bt with
    | error e => rw [hb] at h; cases h
    | ok sig =>
      obtain ⟨ps, rs⟩ := sig
      rw [hb] at h; dsimp only at h
      cases h₁ : C.popTs ps s with
      | error e => rw [h₁] at h; cases h
      | ok s₁ =>
        rw [h₁] at h; dsimp only at h
        obtain ⟨⟨ι', hok⟩, hk⟩ := body_back (C' := C.withLabel ps) (C := C) rfl
          (fun h' => seq_back body (by simpa [fragF3] using hf) h') h
        simp only [pure, Except.pure, Except.ok.injEq] at hk; subst hk
        intro ys hy
        obtain ⟨ys₁, rfl, hy₁⟩ := push_inst hy
        obtain ⟨a', ha, hm, hin, -⟩ := popTs_back h₁ hy₁
        refine ⟨ys₁, a', _, ha, rfl, ?_⟩
        simp only [St.push, hin]
        exact .loop (blockSig_ok hb) hm (by simpa [stOf, hin] using hok)
  case «if» l bt t e =>
    obtain rfl : l = () := rfl
    simp only [fragF3, Bool.and_eq_true] at hf
    simp only [checkInstr, bind, Except.bind] at h
    cases hb : C.blockSig bt with
    | error err => rw [hb] at h; cases h
    | ok sig =>
      obtain ⟨ps, rs⟩ := sig
      rw [hb] at h; dsimp only at h
      cases h₀ : C.popT .i32 s with
      | error err => rw [h₀] at h; cases h
      | ok s₀ =>
        rw [h₀] at h; dsimp only at h
        cases h₁ : C.popTs ps s₀ with
        | error err => rw [h₁] at h; cases h
        | ok s₁ =>
          rw [h₁] at h; dsimp only at h
          obtain ⟨⟨ι₁, hok₁⟩, hk⟩ := body_back (C' := C.withLabel rs) (C := C) rfl
            (fun h' => seq_back t hf.1 h') h
          obtain ⟨⟨ι₂, hok₂⟩, hk⟩ := body_back (C' := C.withLabel rs) (C := C) rfl
            (fun h' => seq_back e hf.2 h') hk
          simp only [pure, Except.pure, Except.ok.injEq] at hk; subst hk
          intro ys hy
          obtain ⟨ys₁, rfl, hy₁⟩ := push_inst hy
          obtain ⟨a', ha, hm, hin₁, -⟩ := popTs_back h₁ hy₁
          obtain ⟨c, hc, hmc, hin₀, -⟩ := popT_back h₀ ha
          refine ⟨ys₁, a' ++ [c], _, by simpa using hc, rfl, ?_⟩
          simp only [St.push, hin₁, hin₀]
          exact .if (blockSig_ok hb) (omatchesL_append hm ⟨hmc, trivial⟩)
            (by simpa [stOf, hin₁, hin₀] using hok₁) (by simpa [stOf, hin₁, hin₀] using hok₂)
  case nop => exact stepB_nop h
  case drop => exact stepB_drop h
  case unreachable => exact stepB_unreachable h
  case br => exact stepB_br h
  case «return» => exact stepB_return h
  case throwRef => exact stepB_throwRef h
  case throw => exact stepB_throw h
  case returnCall => exact stepB_returnCall h
  case returnCallRef => exact stepB_returnCallRef h
  case returnCallIndirect => exact stepB_returnCallIndirect h
  case localGet => exact stepB_localGet h
  case localSet => exact stepB_localSet h
  case localTee => exact stepB_localTee h
  case brIf => exact stepB_brIf h
  case refIsNull => exact stepB_refIsNull h
  case refAsNonNull => exact stepB_refAsNonNull h
  case brOnNull => exact stepB_brOnNull h
  case brTable => exact stepB_brTable h
  case brOnNonNull => exact stepB_brOnNonNull h
  case brOnCast => exact stepB_brCast (fail := false) h
  case brOnCastFail => exact stepB_brCast (fail := true) h
  case brOnCastDescEq => exact stepB_brOnCastDescEq (fail := false) h
  case brOnCastDescEqFail => exact stepB_brOnCastDescEq (fail := true) h
  case refCastDescEq => exact stepB_refCastDescEq h
  case refGetDesc => exact stepB_refGetDesc h
  case externConvertAny => exact stepB_externConvertAny h
  case anyConvertExtern => exact stepB_anyConvertExtern h
  case «try» l bt body cs ca =>
    obtain rfl : l = () := rfl
    simp only [fragF3, Bool.and_eq_true] at hf
    simp only [checkInstr, bind, Except.bind] at h
    cases hb : C.blockSig bt with
    | error e => rw [hb] at h; cases h
    | ok sig =>
      obtain ⟨ps, rs⟩ := sig
      rw [hb] at h; dsimp only at h
      cases h₁ : C.popTs ps s with
      | error e => rw [h₁] at h; cases h
      | ok s₁ =>
        rw [h₁] at h; dsimp only at h
        obtain ⟨⟨ι', hok⟩, hk⟩ := body_back (C' := C.withLabel rs) (C := C) rfl
          (fun h' => seq_back body hf.1.1 h') h
        obtain ⟨u, hcs, hk⟩ := ebind_ok hk
        have hc := catches_back cs hf.1.2 (by cases u; exact hcs)
        have ha : CatchAllB C rs s₁.init ca ∧ s' = s₁.push rs := by
          cases ca with
          | none =>
            simp only [pure, Except.pure, Except.ok.injEq] at hk
            exact ⟨.none, hk.symm⟩
          | some hh =>
            dsimp only at hk
            cases hs : checkSeq (C.withLabel rs) (stOf [] s₁.init) hh with
            | error e =>
              have : checkSeq (C.withLabel rs) { init := s₁.init } hh = .error e := hs
              rw [this] at hk; cases hk
            | ok sh =>
              have : checkSeq (C.withLabel rs) { init := s₁.init } hh = .ok sh := hs
              rw [this] at hk; dsimp only at hk
              cases hfin : C.finish rs sh with
              | error e => rw [hfin] at hk; cases hk
              | ok u'' =>
                rw [hfin] at hk; dsimp only at hk
                simp only [pure, Except.pure, Except.ok.injEq] at hk
                have hok₂ := finish_seqOk (C' := C.withLabel rs) (C := C) rfl
                  (fun h' => seq_back hh (by simpa [fragF3O] using hf.2) h') hs hfin
                exact ⟨.some (by simpa using hok₂), hk.symm⟩
        obtain ⟨ha, rfl⟩ := ha
        intro ys hy
        obtain ⟨ys₁, rfl, hy₁⟩ := push_inst hy
        obtain ⟨a', ha', hm, hin, -⟩ := popTs_back h₁ hy₁
        refine ⟨ys₁, a', _, ha', rfl, ?_⟩
        simp only [St.push, hin]
        rw [hin] at hc ha
        exact .try (blockSig_ok hb) hm (by simpa [stOf, hin] using hok) hc ha
  case tryTable l bt cs body =>
    obtain rfl : l = () := rfl
    simp only [checkInstr, bind, Except.bind] at h
    cases hb : C.blockSig bt with
    | error e => rw [hb] at h; cases h
    | ok sig =>
      obtain ⟨ps, rs⟩ := sig
      rw [hb] at h; dsimp only at h
      cases hc : cs.forM C.checkCatch with
      | error e => rw [hc] at h; cases h
      | ok u =>
        rw [hc] at h; dsimp only at h
        cases h₁ : C.popTs ps s with
        | error e => rw [h₁] at h; cases h
        | ok s₁ =>
          rw [h₁] at h; dsimp only at h
          obtain ⟨⟨ι', hok⟩, hk⟩ := body_back (C' := C.withLabel rs) (C := C) rfl
            (fun h' => seq_back body (by simpa [fragF3] using hf) h') h
          simp only [pure, Except.pure, Except.ok.injEq] at hk; subst hk
          intro ys hy
          obtain ⟨ys₁, rfl, hy₁⟩ := push_inst hy
          obtain ⟨a', ha, hm, hin, -⟩ := popTs_back h₁ hy₁
          refine ⟨ys₁, a', _, ha, rfl, ?_⟩
          simp only [St.push, hin]
          exact .tryTable (blockSig_ok hb) (forM_catches (by cases u; exact hc)) hm
            (by simpa [stOf, hin] using hok)
  case select o =>
    cases o
    · exact stepB_select h
    · exact stepB_selectT h
  all_goals exfalso; simp_all [fragF3, fragF3Flat, fragF1, fragF0, inScope, plainScope]
termination_by 2 * sizeOf i + 1
decreasing_by
  all_goals first
    | decreasing_tactic
    | (subst_vars; exact Nat.lt_succ_of_le (Nat.mul_le_mul_left 2 (try_sizeOf_le _ _ _ _ _)))

theorem catches_back (cs : List (Spelling.binary.Idx × List (Instr Spelling.binary)))
    (hf : fragF3C cs = true) {C : Ctx}
    {rs : List BValType} {ι : Init} (h : checkCatches C rs ι cs = .ok ()) : CatchesB C rs ι cs := by
  match cs, hf, h with
  | [], _, _ => exact .nil
  | (t, hh) :: cs, hf, h =>
    simp only [fragF3C, Bool.and_eq_true] at hf
    rw [checkCatches] at h
    obtain ⟨ps, hps, h⟩ := ebind_ok h
    have h' : (do
        let inner ← checkSeq (C.withLabel rs) (stOf ps ι) hh
        Ctx.finish C rs inner
        checkCatches C rs ι cs) = .ok () := h
    obtain ⟨⟨ι', hok⟩, hk⟩ := body_back (C' := C.withLabel rs) (C := C) rfl
      (fun h'' => seq_back hh hf.1 h'') h'
    exact .cons (exnTag_ok hps) hok (catches_back cs hf.2 hk)
termination_by 2 * sizeOf (Instr.try (R := Spelling.binary) () none [] cs none)

theorem seq_back (is : List BInstr) (hf : fragF3L is = true) {C : Ctx} {s s' : St}
    (h : checkSeq C s is = .ok s') :
    ∀ ys, Inst s' ys → ∃ xs, Inst s xs ∧ SeqB C s.init is xs ys s'.init := by
  match is, hf, h with
  | [], _, h =>
    rw [checkSeq] at h; cases h
    intro ys hy; exact ⟨ys, hy, .nil⟩
  | i :: is, hf, h =>
    simp only [fragF3L, Bool.and_eq_true] at hf
    rw [checkSeq_cons] at h
    cases h₁ : checkInstr C s i with
    | error e => simp [h₁, bind, Except.bind] at h
    | ok s₁ =>
      simp only [h₁, bind, Except.bind] at h
      intro ys hy
      obtain ⟨xs₁, hx₁, hr⟩ := seq_back is hf.2 h ys hy
      obtain ⟨pre, a, b, ha, rfl, hi⟩ := step_back i hf.1 h₁ xs₁ hx₁
      exact ⟨pre ++ a, ha, .cons hi hr⟩
termination_by 2 * sizeOf is + 1

end

/-! ## Sequences that end a block, and function bodies -/

/-- Checker acceptance of a block body from a reachable stack, ending with the results
`rs`, is a declarative typing with the bottom types. -/
theorem checkSeq_finish_sound {C : Ctx} {is : List BInstr} (hf : fragF3L is = true)
    {xs : List BValType} {ι : Init} {rs : List BValType} {s' : St}
    (h : checkSeq C (stOf xs ι) is = .ok s') (hfin : C.finish rs s' = .ok ()) :
    SeqOkB C ι is (xs.map .val) rs s'.init := by
  obtain ⟨ys, hy, hm⟩ := finish_back hfin
  obtain ⟨xs', hx, ht⟩ := seq_back is hf h ys hy
  rw [inst_stOf hx] at ht
  exact ⟨ht, hm⟩

/-- **A function body the checker accepts is typed** (with the bottom types), on `fragF3`. -/
theorem checkBody_sound {C : Ctx} {n : Nat} {body : List BInstr} (hf : fragF3L body = true)
    (h : checkBody C n body = .ok ()) : BodyB C n body := by
  simp only [checkBody, uncovered?_eq_none, bind, Except.bind] at h
  cases h₁ : checkSeq { C with labels := [C.returns] }
      { init := Array.ofFn (n := C.locals.size) (·.1 < n) } body with
  | error e => rw [h₁] at h; cases h
  | ok s' =>
    rw [h₁] at h; dsimp only at h
    cases h₂ : Ctx.finish { C with labels := [C.returns] } C.returns s' with
    | error e => rw [h₂] at h; cases h
    | ok u =>
      have h₁' : checkSeq { C with labels := [C.returns] }
          (stOf [] (Array.ofFn (n := C.locals.size) (·.1 < n))) body = .ok s' := h₁
      exact ⟨_, checkSeq_finish_sound hf h₁' h₂⟩

/-! ## The bottom types are needed -/

/-- The checker accepts `unreachable; select; ref.is_null` (as upstream and the
specification's algorithm do). -/
theorem botSelect_accepted :
    checkSeq ({} : Ctx) (stOf [] #[]) botSelectSeq = .ok { stk := [.val .i32], unr := true } :=
  rfl

theorem matchesL_nil_left {C : Ctx} {a : List BValType} (h : C.MatchesL [] a) : a = [] := by
  cases a with
  | nil => rfl
  | cons _ _ => exact h.elim

theorem seqT_cons_inv {C : Ctx} {ι ι' : Init} {i : BInstr} {is : List BInstr}
    {xs ys : List BValType} (h : SeqT C ι (i :: is) xs ys ι') :
    ∃ pre a a' b ι₁, xs = pre ++ a' ∧ InstrT C ι i a b ι₁ ∧ C.MatchesL a' a ∧
      SeqT C ι₁ is (pre ++ b) ys ι' := by
  cases h with
  | cons hi hm hr => exact ⟨_, _, _, _, _, rfl, hi, hm, hr⟩

theorem instrT_select_inv {C : Ctx} {ι ι' : Init} {a b : List BValType}
    (h : InstrT C ι (.select none) a b ι') : ∃ t, isNumVec t = true ∧ b = [t] := by
  cases h with
  | ext h => cases h
  | plain hs _ => simp [plainScope] at hs
  | select t hn => exact ⟨t, hn, rfl⟩

theorem instrT_refIsNull_inv {C : Ctx} {ι ι' : Init} {a b : List BValType}
    (h : InstrT C ι .refIsNull a b ι') : ∃ r, a = [.ref r] := by
  cases h with
  | ext h => cases h
  | plain hs _ => simp [plainScope] at hs
  | refIsNull r => exact ⟨r, rfl⟩

/-- `SeqT` has no typing of `unreachable; select; ref.is_null`: `select` gives a numeric
or vector type, which is not a reference. -/
theorem botSelect_not_seqT (ys : List BValType) (ι' : Init) :
    ¬ SeqT ({} : Ctx) #[] botSelectSeq [] ys ι' := by
  intro h
  obtain ⟨_, _, _, b₁, ι₁, _, _, _, h⟩ := seqT_cons_inv h
  obtain ⟨pre₂, a₂, a₂', b₂, ι₂, _, hi₂, _, h⟩ := seqT_cons_inv h
  obtain ⟨t, hn, rfl⟩ := instrT_select_inv hi₂
  obtain ⟨pre₃, a₃, a₃', b₃, ι₃, hx₃, hi₃, hm₃, -⟩ := seqT_cons_inv h
  obtain ⟨r, rfl⟩ := instrT_refIsNull_inv hi₃
  rcases a₃' with _ | ⟨w, _ | ⟨_, _⟩⟩ <;> simp only [Ctx.MatchesL, and_true, and_false] at hm₃
  have hw : w = t := by
    have := congrArg List.getLast? hx₃
    simp at this; exact this.symm
  subst hw
  rcases hm₃ with e | e
  · subst e; simp [isNumVec] at hn
  · have : w = .ref r := by simpa using e
    subst this; simp [isNumVec] at hn

/-! ## Every hint-free body is in `fragF3` -/

mutual

theorem fragF3_of_noHint (i : BInstr) (h : ∀ j ∈ i.preorder, isHintedNode j = false) :
    fragF3 i = true := by
  cases i
  case block l bt b => exact fragF3L_of_noHint b (fun j hj => h j (by simp [Instr.preorder, hj]))
  case loop l bt b => exact fragF3L_of_noHint b (fun j hj => h j (by simp [Instr.preorder, hj]))
  case «if» l bt t e =>
    simp only [fragF3, Bool.and_eq_true]
    exact ⟨fragF3L_of_noHint t (fun j hj => h j (by simp [Instr.preorder, hj])),
      fragF3L_of_noHint e (fun j hj => h j (by simp [Instr.preorder, hj]))⟩
  case tryTable l bt cs b =>
    exact fragF3L_of_noHint b (fun j hj => h j (by simp [Instr.preorder, hj]))
  case «try» l bt b cs ca =>
    simp only [fragF3, Bool.and_eq_true]
    exact ⟨⟨fragF3L_of_noHint b (fun j hj => h j (by simp [Instr.preorder, hj])),
      fragF3C_of_noHint cs (fun j hj => h j (by simp [Instr.preorder, hj]))⟩,
      fragF3O_of_noHint ca (fun j hj => h j (by simp [Instr.preorder, hj]))⟩
  case hinted hs j => simp [Instr.preorder, isHintedNode] at h
  case ifAnnotation c _ _ => exact (c : Empty).elim
  case sugar w _ _ => exact (w : Empty).elim
  all_goals rfl

theorem fragF3L_of_noHint (is : List BInstr) (h : ∀ j ∈ preorderList is, isHintedNode j = false) :
    fragF3L is = true := by
  match is with
  | [] => rfl
  | i :: is =>
    simp only [fragF3L, Bool.and_eq_true]
    exact ⟨fragF3_of_noHint i (fun j hj => h j (by simp [preorderList, hj])),
      fragF3L_of_noHint is (fun j hj => h j (by simp [preorderList, hj]))⟩

theorem fragF3C_of_noHint (cs : List (Spelling.binary.Idx × List (Instr Spelling.binary)))
    (h : ∀ j ∈ preorderCatches cs, isHintedNode j = false) : fragF3C cs = true := by
  match cs with
  | [] => rfl
  | (_, b) :: cs =>
    simp only [fragF3C, Bool.and_eq_true]
    exact ⟨fragF3L_of_noHint b (fun j hj => h j (by simp [preorderCatches, hj])),
      fragF3C_of_noHint cs (fun j hj => h j (by simp [preorderCatches, hj]))⟩

theorem fragF3O_of_noHint (o : Option (List BInstr))
    (h : ∀ j ∈ preorderOpt o, isHintedNode j = false) : fragF3O o = true := by
  match o with
  | none => rfl
  | some b => exact fragF3L_of_noHint b (fun j hj => h j (by simp [preorderOpt, hj]))

end

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate
