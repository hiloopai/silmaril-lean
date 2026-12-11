module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Structured.Thms

@[expose] public section

/-! # Nested scopes, hints and the function export boundary -/

namespace Silmaril.Wasm.Wax.Full.Lower.Structured.Tests

def x : Ident := .noLoc "x"
def y : Ident := .noLoc "y"
def exit : Label := .noLoc "exit"
def unitAnn : Annot := ⟨#[], .dummy⟩
def valueAnn : Annot := ⟨#[0], .dummy⟩
def T : Typing := ⟨{ nodes := #[.root .int] }, {}⟩
def sign : FuncType := ⟨[.noLoc (some x, .i32), .noLoc (none, .i64)], []⟩
def readX : TypedInstr := .mk (.get x) valueAnn {}
def declareY : TypedInstr := .mk (.let_ [(some y, some .i32)] none) unitAnn {}
def update (id : Ident) : TypedInstr :=
  .mk (.set x (some (.noLoc .add)) (.mk (.get id) valueAnn {})) unitAnn {}

/-- The step is outside the labelled body's extra scope. The unlabelled form can use y. -/
def cycle (l : Option Label) (id : Ident) : TypedInstr :=
  .mk (.while_ l readX (some (update id)) (.noLoc [declareY])) unitAnn {}

def nested : Nat → TypedInstr
  | 0 => .mk (.brTable [exit] readX) unitAnn {}
  | n + 1 =>
    let shadow := Instr.mk (.let_ [(some x, some .i32)] (some readX)) unitAnn {}
    .mk (.if_ none ⟨[], []⟩ readX (.noLoc [shadow, nested n])
      (some (.noLoc [cycle (some y) x, cycle none y]))) unitAnn
      { branch := some ⟨true, .dummy⟩ }

private theorem addOk (id : Ident) :
    supports .add ((T.valType? (.mk (.get id) valueAnn {})).getD .i32) := by
  simp [Typing.valType?, Typing.types, Instr.info, valueAnn]
  rfl

private theorem admitted (n : Nat) {Γ : List String} (hx : "x" ∈ Γ) :
    Step T Γ (nested n) Γ := by
  induction n generalizing Γ with
  | zero => exact .brTable (by simp) (.get hx)
  | succ n ih =>
    have get : Step T Γ readX Γ := .get hx
    have labelled : Step T Γ (cycle (some y) x) Γ :=
      .while_ get (.cons .declare .nil) (.cons (.update get (addOk x)) .nil)
    have plain : Step T Γ (cycle none y) Γ :=
      .while_ get (.cons .declare .nil)
        (.cons (.update (.get (by simp)) (addOk y)) .nil)
    exact .ite (.inr (by simp [Typing.types, unitAnn])) get
      (.cons (.bind get) (.cons (ih (List.mem_cons_self ..)) .nil))
      (.cons labelled (.cons plain .nil))

/-- The get in the step cannot use the declaration behind the labelled scope. -/
example : ¬ Step T ["x"] (cycle (some y) y) ["x"] := by
  intro ok
  cases ok with
  | while_ test _ next =>
    cases test
    cases next with
    | cons head _ =>
      cases head with
      | update v _ =>
        cases v with
        | get bound => simp [y, Located.noLoc] at bound

/-- The function label is in scope at every depth, and shadowing stays in the then arm. -/
theorem nested_success (n : Nat) (L : GC.LEnv) :
    ∃ f, lowerFuncWith (lanesWith L) T x none (some sign) [nested n] [] (some exit) = .ok f :=
  (lowerFuncWith_success_iff L T x none (some sign) [] (some exit)
    (.cons (admitted n (by decide)) .nil)).mpr (by simp [ValidExports])

def bad : Attribute := ⟨"export", some (.mk (.string none [255]) .dummy {}), none, .dummy⟩

theorem nested_bad_export (n : Nat) (L : GC.LEnv) :
    lowerFuncWith (lanesWith L) T x none (some sign) [nested n] [bad] (some exit) =
      .error "a name is not valid UTF-8" :=
  (lowerFuncWith_error_iff L T x none (some sign) [bad] (some exit)
    (.cons (admitted n (by decide)) .nil) _).mpr rfl

end Silmaril.Wasm.Wax.Full.Lower.Structured.Tests
