module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18 hiding Step
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Read
open OpenCall (seq callExpr)

private theorem result_code {nested : Bool} (r : Source.Result) : FiniteCodeAt nested r.toExpr ∧ codeRank r.toExpr = 0 := by
  cases r <;> exact ⟨trivial, rfl⟩

private theorem result_expr {r : Source.Result} {e : Source.Expr} (result : e.toResult = some r) :
    e = r.toExpr := by
  cases e <;> cases result <;> rfl

private theorem fill_rank {nested : Bool} {a b : Source.Expr} (frames : List Source.Frame)
    (running : a.toResult = none) (code : FiniteCodeAt nested (Source.fill frames a)) :
    FiniteCodeAt nested a ∧ (FiniteCodeAt nested b → FiniteCodeAt nested (Source.fill frames b) ∧
      (∀ {n : Nat}, codeRank b + n = codeRank a → codeRank (Source.fill frames b) + n = codeRank (Source.fill frames a))) := by
  induction frames generalizing a b with
  | nil => exact ⟨code, fun h => ⟨h, fun eq => eq⟩⟩
  | cons frame outer ih =>
    have frameRunning : (frame.fill a).toResult = none := by cases frame <;> rfl
    obtain ⟨inside, restore⟩ := ih (b := frame.fill b) frameRunning code
    have subframe : FiniteCodeAt nested a ∧ (FiniteCodeAt nested b → FiniteCodeAt nested (frame.fill b) ∧
        (∀ {n : Nat}, codeRank b + n = codeRank a → codeRank (frame.fill b) + n = codeRank (frame.fill a))) := by
      cases frame <;> simp only [Source.Frame.fill, FiniteCodeAt, codeRank] at inside ⊢
      case callL =>
        cases nested
        · have names := inside.1
          change (a = .val [.function "f"] ∨ a = .val [.function "g"]) at names
          rcases names with rfl | rfl <;> cases running
        · have names := inside.1
          change (a = .val [.function "f"] ∨ a = .val [.function "g"]) ∨
            a = .val [.function "h"] at names
          rcases names with (rfl | rfl) | rfl <;> cases running
      case callR => simp [running] at inside
      case writeL => exact ⟨inside.1, fun h => ⟨⟨h, inside.2⟩, by intro _ eq; omega⟩⟩
      case writeR => exact ⟨inside.2, fun h => ⟨⟨inside.1, h⟩, by intro _ eq; omega⟩⟩
      case letRhs binder body =>
        cases binder <;> simp only [FiniteCodeAt] at inside ⊢ <;>
          exact ⟨inside.1, fun h => ⟨⟨h, inside.2⟩, by intro _ eq; omega⟩⟩
      all_goals exact ⟨inside, fun h => ⟨h, by intro _ eq; omega⟩⟩
    refine ⟨subframe.1, fun h => ?_⟩
    obtain ⟨admitted, drop⟩ := subframe.2 h
    exact ⟨(restore admitted).1, fun {_} dec => (restore admitted).2 (drop dec)⟩

private theorem bind_rank {nested : Bool} {binder : Option String} {rhs rest : Source.Expr} {r : Source.Result}
    (result : rhs.toResult = some r) (code : FiniteCodeAt nested (.letE binder rhs rest)) :
    FiniteCodeAt nested (rest.bindResult binder r) ∧
      codeRank (rest.bindResult binder r) + 1 = codeRank (.letE binder rhs rest) := by
  obtain rfl := result_expr result
  have zero := (result_code (nested := nested) r).2
  cases binder with
  | none => exact ⟨code.2, by simp [codeRank, Expr.bindResult, zero]⟩
  | some name =>
    have eq : rest = .var name := code.2
    subst rest
    simpa [Expr.bindResult, Expr.subst, codeRank, zero] using (result_code (nested := nested) r).1

private theorem copy_bind_rank {nested : Bool} {a b : Source.Expr} {s s' : Sparse.State}
    (rule : Source.CopyBindHead a s b s' []) (code : FiniteCodeAt nested a) :
    FiniteCodeAt nested b ∧ codeRank b + 1 = codeRank a := by
  cases rule with
  | bind result => exact bind_rank result code
  | copyPositive | copyZero => exact ⟨trivial, rfl⟩

private theorem call_rank {program : OpenCall.Program} {pF pG : Sparse.Place}
    (tables : ReaderTables program pF pG) {name : String} {arg : Source.Result} {fn : OpenCall.Function}
    (lookup : program name = some fn) (code : FiniteCode (callExpr name arg)) :
    FiniteCode (fn.apply arg) ∧ codeRank (fn.apply arg) + 1 = codeRank (callExpr name arg) := by
  have nameEq : name = "f" ∨ name = "g" := by
    simpa only [callExpr, FiniteCodeAt, Expr.val.injEq, List.cons.injEq, Sparse.Scalar.function.injEq,
      and_true] using code.1
  rcases nameEq with rfl | rfl
  · rw [tables.installedF] at lookup
    cases lookup
    simp [Callee.Read.fn, Callee.Read.body, OpenCall.Function.apply, Expr.subst, FiniteCodeAt, codeRank, callExpr]
  · rw [tables.installedG] at lookup
    cases lookup
    simp [Callee.Read.fn, Callee.Read.body, OpenCall.Function.apply, Expr.subst, FiniteCodeAt, codeRank, callExpr]

private theorem head_cases {program : OpenCall.Program} {nested : Bool} {a b : Source.Expr} {s next : Sparse.State}
    (rule : Head program a s b next []) (code : FiniteCodeAt nested a) :
    (FiniteCodeAt nested b ∧ codeRank b + 1 = codeRank a) ∨
      ∃ name arg fn, program name = some fn ∧ a = callExpr name arg ∧ b = fn.apply arg := by
  rcases rule with rule | (rule | rule) | rule
  · cases rule with
    | alloc => exact code.elim
    | entry rule =>
      cases rule with
      | initCallIS | retagIS => exact code.elim
      | copyBind copy => exact .inl (copy_bind_rank copy code)
      | openCall rule =>
        cases rule with
        | pure pureRule =>
          cases pureRule with
          | callPS lookup => exact .inr ⟨_, _, _, lookup, rfl, rfl⟩
          | letPS result => exact .inl (bind_rank result code)
          | refPS => exact code.elim
          | casePS => exact code.elim
        | write => exact .inl ⟨trivial, rfl⟩
  · cases rule with
    | letPS result => exact .inl (bind_rank result code)
    | headImpure exp _ => cases exp <;> exact .inl ⟨trivial, rfl⟩
  · cases rule with
    | letPS result => exact .inl (bind_rank result code)
    | headImpure exp _ => cases exp; exact .inl ⟨trivial, rfl⟩
  · cases rule with
    | copyBind copy => exact .inl (copy_bind_rank copy code)
    | derefPS => exact .inl ⟨trivial, rfl⟩


private theorem head_rank {program : OpenCall.Program} {pF pG : Sparse.Place}
    (tables : ReaderTables program pF pG) {a b : Source.Expr} {s next : Sparse.State}
    (rule : Head program a s b next []) (code : FiniteCode a) :
    FiniteCode b ∧ codeRank b + 1 = codeRank a := by
  rcases head_cases rule code with kept | ⟨name, arg, fn, lookup, rfl, rfl⟩
  · exact kept
  · exact call_rank tables lookup code

theorem finite_closesAt {program : OpenCall.Program} {nested : Bool}
    (dispatch : ∀ name fn arg, program name = some fn → FiniteCodeAt nested (callExpr name arg) →
      FiniteCodeAt nested (fn.apply arg))
    {e : Source.Expr} {s s' : Sparse.State} {next : Thread}
    (code : FiniteCodeAt nested e) (actual : Step program s e next s') :
    ∀ out, next = .inl out → FiniteCodeAt nested out := by
  obtain ⟨_, ⟨k, redex, reduct, rfl, rfl, rule⟩, rfl⟩ := actual
  have running : redex.toResult = none := Source.prim_step_result_stuck (bounds program) ⟨[], _, _, rfl, rfl, rule⟩
  obtain ⟨before, restore⟩ := fill_rank (b := reduct) k running code
  have after : FiniteCodeAt nested reduct := by
    rcases head_cases rule before with kept | ⟨name, arg, fn, lookup, rfl, rfl⟩
    · exact kept.1
    · exact dispatch name fn arg lookup before
  have closed := (restore after).1
  intro out h
  cases res : (Source.fill k reduct).toResult with
  | none =>
    simp only [asThread, res, Sum.inl.injEq] at h
    exact h ▸ closed
  | some r => simp [asThread, res] at h

theorem finite_closes {program : OpenCall.Program}
    (dispatch : ∀ name fn arg, program name = some fn → FiniteCode (callExpr name arg) →
      FiniteCode (fn.apply arg))
    {e : Source.Expr} {s s' : Sparse.State} {next : Thread}
    (code : FiniteCode e) (actual : Step program s e next s') :
    ∀ out, next = .inl out → FiniteCode out :=
  finite_closesAt dispatch code actual

theorem finite_step {program : OpenCall.Program} {pF pG : Sparse.Place}
    (tables : ReaderTables program pF pG) {e : Source.Expr} {s s' : Sparse.State} {next : Thread}
    (code : FiniteCode e) (actual : Step program s e next s') :
    (∀ out, next = .inl out → FiniteCode out) ∧ threadRank next + 1 = codeRank e := by
  obtain ⟨_, ⟨k, redex, reduct, rfl, rfl, rule⟩, rfl⟩ := actual
  have running : redex.toResult = none := Source.prim_step_result_stuck (bounds program) ⟨[], _, _, rfl, rfl, rule⟩
  obtain ⟨before, close⟩ := fill_rank (b := reduct) k running code
  obtain ⟨after, drops⟩ := head_rank tables rule before
  obtain ⟨code', decreases⟩ := close after
  have rank := decreases drops
  cases result : (Source.fill k reduct).toResult with
  | none => simpa [asThread, result, threadRank] using And.intro code' rank
  | some r =>
    have zero : codeRank (Source.fill k reduct) = 0 := by rw [result_expr result]; exact (result_code (nested := false) r).2
    simp [asThread, result, threadRank, zero] at rank ⊢
    exact rank

theorem finite_step_of_dispatch {program : OpenCall.Program}
    (dispatch : ∀ name fn arg, program name = some fn → FiniteCode (callExpr name arg) →
      FiniteCode (fn.apply arg) ∧ codeRank (fn.apply arg) < codeRank (callExpr name arg))
    {e : Source.Expr} {s s' : Sparse.State} {next : Thread}
    (code : FiniteCode e) (actual : Step program s e next s') :
    (∀ out, next = .inl out → FiniteCode out) ∧ threadRank next < codeRank e := by
  obtain ⟨_, ⟨k, redex, reduct, rfl, rfl, rule⟩, rfl⟩ := actual
  have running : redex.toResult = none := Source.prim_step_result_stuck (bounds program) ⟨[], _, _, rfl, rfl, rule⟩
  obtain ⟨before, close⟩ := fill_rank (b := reduct) k running code
  have step : FiniteCode reduct ∧ codeRank reduct < codeRank redex := by
    rcases head_cases rule before with ⟨after, drop⟩ | ⟨name, arg, fn, lookup, rfl, rfl⟩
    · exact ⟨after, by omega⟩
    · exact dispatch name fn arg lookup before
  obtain ⟨code', transport⟩ := close step.1
  have drop := transport (n := codeRank redex - codeRank reduct) (by have := step.2; omega)
  have rank : codeRank (Source.fill k reduct) < codeRank (Source.fill k redex) := by
    have := step.2
    omega
  cases result : (Source.fill k reduct).toResult with
  | none => simpa [asThread, result, threadRank] using And.intro code' rank
  | some r =>
    have zero : codeRank (Source.fill k reduct) = 0 := by rw [result_expr result]; exact (result_code (nested := false) r).2
    simp [asThread, result, threadRank, zero] at rank ⊢
    exact rank

theorem finite_coveredAt {program : OpenCall.Program} {nested : Bool} {e : Source.Expr} {s s' : Sparse.State} {next : Thread}
    (code : FiniteCodeAt nested e) (step : Step program s e next s') : Activation.Step program s e next s' := by
  rcases step_coverage step with active | ⟨⟨frames, redex, rfl, event⟩, _⟩
  · exact active
  · have running : redex.toResult = none := by cases event <;> rfl
    have admitted := (fill_rank (b := redex) frames running code).1
    cases event <;> exact admitted.elim

theorem finite_covered {program : OpenCall.Program} {e : Source.Expr} {s s' : Sparse.State} {next : Thread}
    (code : FiniteCode e) (step : Step program s e next s') : Activation.Step program s e next s' :=
  finite_coveredAt code step

theorem reader_code {name : String} (known : name = "f" ∨ name = "g")
    {p : Sparse.Place} {arg : Source.Result} {rest : Source.Expr} {value : Sparse.Scalar}
    (tail : FiniteCode rest) (rank : Nat) :
    FiniteCode (namedReaderExpr name p arg rest value rank) := by
  match rank with
  | 0 => exact tail
  | 1 => exact ⟨trivial, tail⟩
  | 2 | 3 => exact ⟨⟨trivial, rfl⟩, tail⟩
  | 4 => exact ⟨⟨by rcases known with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl,
      by cases arg <;> rfl⟩, tail⟩
  | _ + 5 => exact tail

theorem outer_call_code (depth : Bool) {name : String} (known : name = "f" ∨ name = "g")
    (arg : Source.Result) : FiniteCodeAt depth (callExpr name arg) := by
  have result : arg.toExpr.toResult.isSome = true := by cases arg <;> rfl
  have names : ((.val [.function name] : Source.Expr) = .val [.function "f"]) ∨
      (.val [.function name] : Source.Expr) = .val [.function "g"] := by
    rcases known with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  cases depth
  · exact ⟨names, result⟩
  · exact ⟨.inl names, result⟩

theorem after_g_codeAt (depth : Bool) (cell : Sparse.Place) (call : CallId) (side : Bool) :
    FiniteCodeAt depth (OpenCall.afterG cell call side) := by
  cases side with
  | false => exact ⟨⟨trivial, trivial⟩, trivial, trivial, trivial⟩
  | true => exact ⟨trivial, trivial, trivial⟩

theorem after_f_codeAt (depth : Bool) (cell : Sparse.Place) (call : CallId) (argG : Source.Result) (side : Bool) :
    FiniteCodeAt depth (OpenCall.afterF cell call argG side) :=
  ⟨⟨trivial, trivial⟩, outer_call_code depth (Or.inr rfl) argG, after_g_codeAt depth cell call side⟩

theorem after_g_code (cell : Sparse.Place) (call : CallId) (side : Bool) :
    FiniteCode (OpenCall.afterG cell call side) :=
  after_g_codeAt false cell call side

theorem after_f_code (cell : Sparse.Place) (call : CallId) (argG : Source.Result) (side : Bool) :
    FiniteCode (OpenCall.afterF cell call argG side) :=
  after_f_codeAt false cell call argG side

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination
