module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.DeclSection.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteConv.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteDead.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteDesc.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.SubLaws.Defs
import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteTry.Thms
import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteDead.Thms
import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteConv.Thms
import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteDesc.Thms
import Silmaril.Wasm.Wax.Full.Compile.Validate.SubLaws.Thms
import Silmaril.Wasm.Wax.Full.Compile.Validate.Limits.Thms

public section

/-! # Declarations, declaratively: proofs

`checkConst` and `checkDecls` are sequences of `for` loops in `Except String`. Each loop
body either fails or yields, so a loop passes exactly when its body passes on every element
(`forIn_ok_iff`). A constant expression's typing is `checkExpr`, a `checkBody` with no
locals; constant instructions are in the soundness fragment `fragF3`, where the body
verdict is `BodyB` (`CompleteTry`'s `checkBody_ok_iff_bodyB`). -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate

open Silmaril.Wasm.Wax.Full.Validate Silmaril.Wasm.Wax.Full.Target

/-! ## `Except` and `for` loops -/

namespace DeclSection

theorem bindUnit_ok {ε β : Type} {x : Except ε PUnit} {f : PUnit → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ x = .ok () ∧ f () = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem ite_throw_ok {β : Type} {c : Prop} [Decidable c] {s : String} {a : Except String β}
    {f : PUnit → Except String β} {b : β} :
    (if c then a else (throw s >>= f)) = .ok b ↔ c ∧ a = .ok b := by
  by_cases h : c <;> simp [h, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

theorem ite_throw_ok' {β : Type} {c : Prop} [Decidable c] {s : String} {a : Except String β}
    {b : β} : (if c then a else throw s) = .ok b ↔ c ∧ a = .ok b := by
  by_cases h : c <;> simp [h, throw, throwThe, MonadExceptOf.throw]

theorem throw_bind_ok {β : Type} {s : String} {f : PUnit → Except String β} {b : β} :
    (throw s >>= f) = .ok b ↔ False := by
  simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

theorem pure_yield_ok {r : ForInStep PUnit} :
    (pure (ForInStep.yield PUnit.unit) : Except String _) = .ok r ↔ r = .yield () := by
  constructor <;> intro h <;> cases h <;> rfl

theorem pure_unit_ok : (pure () : Except String Unit) = .ok () ↔ True := by
  simp [pure, Except.pure]

theorem forIn_ok_iff {ε α : Type} {l : List α} {f : α → PUnit → Except ε (ForInStep PUnit)}
    {P : α → Prop} (hf : ∀ x r, f x () = .ok r ↔ r = .yield () ∧ P x) :
    forIn l () f = .ok () ↔ ∀ x ∈ l, P x := by
  induction l with
  | nil => simp [forIn, ForIn.forIn]; rfl
  | cons a l ih =>
    rw [List.forIn_cons]
    cases h : f a () with
    | error e =>
      have : ¬ P a := fun hp => by simpa [h] using (hf a (.yield ())).2 ⟨rfl, hp⟩
      simp [bind, Except.bind, this]
    | ok r =>
      obtain ⟨rfl, hp⟩ := (hf a r).1 h
      simp [bind, Except.bind, hp, ih]

theorem yield_eq_iff {r : ForInStep PUnit} : ForInStep.yield PUnit.unit = r ↔ r = .yield () :=
  eq_comm

theorem toBool_ok {ε : Type} {x : Except ε Unit} : x.toBool = true ↔ x = .ok () := by
  cases x <;> simp [Except.toBool]

end DeclSection

open DeclSection

/-! ## Imports and constant expressions -/

theorem checkImport_ok_iff {C : Ctx} {d : ImportDesc} :
    checkImport C d = .ok () ↔ ImportOk C d := by
  cases d <;> simp [checkImport, ImportOk, toBool_ok, checkTableLimits_ok_iff,
    checkMemLimits_ok_iff, ite_throw_ok, ite_throw_ok', pure_unit_ok]

/-- The `global.get` reads of a constant expression name immutable globals. -/
def DeclSection.GlobalReadOk (C : Ctx) : BInstr → Prop
  | .globalGet x => ∃ g, C.globals[x]? = some g ∧ g.mutable = false
  | _ => True

theorem checkConst_ok_iff_exec {C : Ctx} {rs : List BValType} {e : List BInstr} :
    checkConst C rs e = .ok () ↔
      e.all constInstr ∧ (∀ i ∈ e, GlobalReadOk C i) ∧ checkExpr C rs e = .ok () := by
  by_cases hc : e.all constInstr = true
  case neg => simp [checkConst, hc, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  simp only [checkConst, hc, bindUnit_ok, ite_true, true_and]
  rw [forIn_ok_iff (P := GlobalReadOk C)]
  · rcases checkExpr C rs e with (_ | _) | _ <;>
      simp [throw, throwThe, MonadExceptOf.throw, pure, Except.pure]
  intro x r
  cases x
  case globalGet y =>
    simp only [GlobalReadOk]
    rcases hg : C.globals[y]? with _ | g
    · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    · cases hm : g.mutable <;> simp [hm, bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
        pure, Except.pure, yield_eq_iff]
  all_goals simp [GlobalReadOk, pure, Except.pure, yield_eq_iff]

theorem constInstr_fragF3 {i : BInstr} (h : constInstr i = true) : fragF3 i = true := by
  cases i <;> simp_all [constInstr, fragF3, fragF3Flat, fragF1, fragF0, inScope, plainScope]

theorem fragF3L_of_const {e : List BInstr} (h : e.all constInstr = true) : fragF3L e = true := by
  induction e with
  | nil => simp [fragF3L]
  | cons i e ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [fragF3L, constInstr_fragF3 h.1, ih h.2]

theorem subLaws_expr {C : Ctx} (L : C.SubLaws) (ls : Array BValType) (rs : List BValType) :
    ({ C with locals := ls, returns := rs } : Ctx).SubLaws := ⟨L.1, L.2, L.3, L.4, L.5⟩

theorem refUp_expr {C : Ctx} (R : C.RefUp) (ls : Array BValType) (rs : List BValType) :
    ({ C with locals := ls, returns := rs } : Ctx).RefUp := fun r t h => R r t h

theorem nullLaws_expr {C : Ctx} (N : C.NullLaws) (ls : Array BValType) (rs : List BValType) :
    ({ C with locals := ls, returns := rs } : Ctx).NullLaws :=
  ⟨N.mono, N.widenExtern, N.widenAny⟩

theorem descLaws_expr {C : Ctx} (D : C.DescLaws) (ls : Array BValType) (rs : List BValType) :
    ({ C with locals := ls, returns := rs } : Ctx).DescLaws := ⟨D.exactSub, D.descRange⟩

theorem subLaws_globals {C : Ctx} (L : C.SubLaws) (gs : Array BGlobalType) :
    ({ C with globals := gs } : Ctx).SubLaws := ⟨L.1, L.2, L.3, L.4, L.5⟩

theorem refUp_globals {C : Ctx} (R : C.RefUp) (gs : Array BGlobalType) :
    ({ C with globals := gs } : Ctx).RefUp := fun r t h => R r t h

theorem nullLaws_globals {C : Ctx} (N : C.NullLaws) (gs : Array BGlobalType) :
    ({ C with globals := gs } : Ctx).NullLaws := ⟨N.mono, N.widenExtern, N.widenAny⟩

theorem descLaws_globals {C : Ctx} (D : C.DescLaws) (gs : Array BGlobalType) :
    ({ C with globals := gs } : Ctx).DescLaws := ⟨D.exactSub, D.descRange⟩

theorem globalReads_iff {C : Ctx} {e : List BInstr} :
    (∀ i ∈ e, GlobalReadOk C i) ↔
      ∀ x, (.globalGet x : BInstr) ∈ e →
        ∃ g, C.globals[x]? = some g ∧ g.mutable = false := by
  constructor
  · intro h x hx; exact h _ hx
  · intro h i hi; cases i <;> first | trivial | exact h _ hi

theorem checkConst_ok_iff {C : Ctx} (L : C.SubLaws) (R : C.RefUp) (N : C.NullLaws)
    (D : C.DescLaws) {rs : List BValType} {e : List BInstr} :
    checkConst C rs e = .ok () ↔ ConstOk C rs e := by
  rw [checkConst_ok_iff_exec, globalReads_iff, List.all_eq_true]
  constructor
  · rintro ⟨hc, hg, hb⟩
    exact ⟨hc, hg, (checkBody_ok_iff_bodyB (subLaws_expr L _ _) (refUp_expr R _ _)
      (nullLaws_expr N _ _) (descLaws_expr D _ _)
      (fragF3L_of_const (List.all_eq_true.2 hc))).1 hb⟩
  · rintro ⟨hc, hg, hb⟩
    exact ⟨hc, hg, (checkBody_ok_iff_bodyB (subLaws_expr L _ _) (refUp_expr R _ _)
      (nullLaws_expr N _ _) (descLaws_expr D _ _)
      (fragF3L_of_const (List.all_eq_true.2 hc))).2 hb⟩

/-! ## Declarations -/

theorem checkDecls_ok_iff_of_laws {m : Module} {C : Ctx} (L : C.SubLaws) (R : C.RefUp)
    (N : C.NullLaws) (D : C.DescLaws) : checkDecls m C = .ok () ↔ DeclsOk m C := by
  simp only [checkDecls, bindUnit_ok, ite_throw_ok]
  rw [forIn_ok_iff (l := m.flatImports) (P := fun i => ImportOk C i.desc) ?imp,
    forIn_ok_iff (l := m.functions) (P := fun t => (C.funcType? t).isSome = true) ?fn,
    forIn_ok_iff (l := m.tables) (P := TableOk C) ?tab,
    forIn_ok_iff (l := m.memories) (P := MemLimitsOk) ?mem,
    forIn_ok_iff (l := m.tags) (P := fun t => (C.funcType? t).isSome = true) ?tag,
    forIn_ok_iff (l := m.globals.zipIdx)
      (P := fun x => GlobalOk C (m.importCount .global + x.2) x.1) ?glob,
    forIn_ok_iff (l := m.elem) (P := ElemOk C) ?elem,
    forIn_ok_iff (l := m.data) (P := DataOk C) ?data,
    forIn_ok_iff (l := m.exports) (P := fun e => e.index < m.spaceSize e.kind) ?exp]
  case imp =>
    intro x r
    simp only [bindUnit_ok, checkImport_ok_iff, pure_yield_ok, and_comm]
  case fn =>
    intro x r
    simp only [ite_throw_ok, pure_yield_ok, and_comm]
  case mem =>
    intro x r
    simp only [ite_throw_ok, pure_yield_ok, and_comm, toBool_ok, checkMemLimits_ok_iff]
  case tag =>
    intro x r
    simp only [ite_throw_ok, pure_yield_ok, and_comm]
  case exp =>
    intro x r
    simp only [ite_throw_ok, pure_yield_ok, and_comm]
  case tab =>
    intro t r
    simp only [ite_throw_ok, toBool_ok, checkTableLimits_ok_iff]
    rcases hi : t.init with _ | e
    · simp only [ite_throw_ok, pure_yield_ok]
      constructor
      · rintro ⟨l, h, n, rfl⟩
        exact ⟨rfl, l, h, fun e he => (by rw [hi] at he; cases he), fun _ => n⟩
      · rintro ⟨rfl, T⟩
        exact ⟨T.limits, T.heap, T.noInit hi, rfl⟩
    · simp only [bindUnit_ok, checkConst_ok_iff L R N D, pure_yield_ok]
      constructor
      · rintro ⟨l, h, c, rfl⟩
        exact ⟨rfl, l, h, fun e' he' => (by rw [hi] at he'; cases he'; exact c),
          fun hn => (by rw [hi] at hn; cases hn)⟩
      · rintro ⟨rfl, T⟩
        exact ⟨T.limits, T.heap, T.init e hi, rfl⟩
  case glob =>
    intro x r
    simp only [ite_throw_ok, bindUnit_ok, pure_yield_ok, checkConst_ok_iff (subLaws_globals L _)
      (refUp_globals R _) (nullLaws_globals N _) (descLaws_globals D _)]
    exact ⟨fun ⟨a, b, c⟩ => ⟨c, a, b⟩, fun ⟨a, b, c⟩ => ⟨b, c, a⟩⟩
  case elem =>
    intro e r
    simp only [ite_throw_ok, bindUnit_ok]
    rw [forIn_ok_iff (P := fun x => ConstOk C [.ref e.type] x) ?inner]
    case inner =>
      intro x r'
      simp only [bindUnit_ok, checkConst_ok_iff L R N D, pure_yield_ok, and_comm]
    rcases hmode : e.mode with _ | ⟨t, off⟩ | _
    · simp only [pure_yield_ok]
      constructor
      · rintro ⟨h, i, rfl⟩
        exact ⟨rfl, h, i, fun t off ho => by rw [hmode] at ho; cases ho⟩
      · rintro ⟨rfl, E⟩
        exact ⟨E.heap, E.init, rfl⟩
    · rcases ht : C.tables[t]? with _ | tt
      · simp only [ht, throw_bind_ok, and_false, false_iff, not_and]
        intro _ E
        obtain ⟨tt, htt, -⟩ := E.active t off hmode
        rw [ht] at htt; cases htt
      · simp only [ht, ite_throw_ok, bindUnit_ok, checkConst_ok_iff L R N D, pure_yield_ok]
        constructor
        · rintro ⟨h, i, s, c, rfl⟩
          exact ⟨rfl, h, i, fun t' off' ho => by
            rw [hmode] at ho; cases ho; exact ⟨tt, ht, s, c⟩⟩
        · rintro ⟨rfl, E⟩
          obtain ⟨tt', htt, s, c⟩ := E.active t off hmode
          rw [ht] at htt; cases htt
          exact ⟨E.heap, E.init, s, c, rfl⟩
    · simp only [pure_yield_ok]
      constructor
      · rintro ⟨h, i, rfl⟩
        exact ⟨rfl, h, i, fun t off ho => by rw [hmode] at ho; cases ho⟩
      · rintro ⟨rfl, E⟩
        exact ⟨E.heap, E.init, rfl⟩
  case data =>
    intro d r
    rcases hmode : d.mode with _ | ⟨mem, off⟩ | _
    · simp only [pure_yield_ok]
      constructor
      · rintro rfl
        exact ⟨rfl, (by rw [hmode]; intro h; cases h),
          fun _ _ ho => (by rw [hmode] at ho; cases ho)⟩
      · rintro ⟨rfl, -⟩; rfl
    · rcases hm : C.memAt mem with _ | a
      · simp only [hm, throw_bind_ok, false_iff, not_and]
        intro _ Dd
        obtain ⟨a, ha, -⟩ := Dd.active mem off hmode
        rw [hm] at ha; cases ha
      · simp only [hm, bindUnit_ok, checkConst_ok_iff L R N D, pure_yield_ok]
        constructor
        · rintro ⟨c, rfl⟩
          exact ⟨rfl, (by rw [hmode]; intro h; cases h),
            fun _ _ ho => (by rw [hmode] at ho; cases ho; exact ⟨a, hm, c⟩)⟩
        · rintro ⟨rfl, Dd⟩
          obtain ⟨a', ha, c⟩ := Dd.active mem off hmode
          rw [hm] at ha; cases ha
          exact ⟨c, rfl⟩
    · simp only [throw_bind_ok, false_iff, not_and]
      intro _ Dd
      exact Dd.notDeclare hmode
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    refine ⟨h1, h2, by simpa using h3, h4, h5, h6,
      fun k g hk => h7 (g, k) (List.mem_zipIdx_iff_getElem?.2 hk), h8, h9, h10, h11, ?_⟩
    intro f hf
    rw [hf] at h12
    simpa [ite_throw_ok', pure, Except.pure] using h12
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    refine ⟨h1, h2, by simpa using h3, h4, h5, h6,
      fun x hx => h7 x.2 x.1 (List.mem_zipIdx_iff_getElem?.1 hx), h8, h9, h10, h11, ?_⟩
    rcases hs : m.start with _ | f
    · simp [pure, Except.pure]
    · simpa [ite_throw_ok', pure, Except.pure] using h12 f hs

/-! ## Module contexts -/

theorem DeclSection.checkTypes_wf' {gs : List BRecType} (h : checkTypes gs = .ok ()) :
    (TypeEnv.ofGroups gs).Wf := by
  by_cases hw : (TypeEnv.ofGroups gs).checkWf = true
  · exact (TypeEnv.checkWf_iff _).mp hw
  · simp only [checkTypes] at h
    cases hc : checkTypeDefs (gs.map eraseRec) <;>
      simp [hc, hw, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h

theorem checkDecls_ok_iff {m : Module} {cd : Bool} (ht : checkTypes m.types = .ok ()) :
    checkDecls m (moduleCtx m cd) = .ok () ↔ DeclsOk m (moduleCtx m cd) :=
  checkDecls_ok_iff_of_laws (moduleCtx_subLaws (DeclSection.checkTypes_wf' ht))
    (moduleCtx_refUp m cd) (moduleCtx_nullLaws m cd) (moduleCtx_descLaws ht)

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate
