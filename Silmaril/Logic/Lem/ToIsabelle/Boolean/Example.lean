module

public import Silmaril.Logic.Lem.ToIsabelle.Boolean.Thms
public import Silmaril.Logic.Lem.ToIsabelle.Source
public import Silmaril.Logic.Lem.Shallow.Defs
import all Silmaril.Logic.Lem.Shallow.Notation
import Silmaril.Logic.HOLLight.Consistency

@[expose] public section

/-! # A Lem client of the checked Bool interface -/

namespace Silmaril.Logic.Lem.ToIsabelle.Boolean.Example

open Core Elaboration Isabelle
open Library.Boolean (Binary world ops empty)

open scoped Silmaril.Logic.Lem.Shallow

def client : Σ ss, Lem.Shallow.Parsed ss :=
  ⟨_, lem_files% ["transport.lem" => "open import Bool
let by_eq (p : bool) (q : bool) = imp (equiv p q) (imp p q)
assert equality_use : by_eq true (not false)
"]⟩

def sources : Sources := client.1

def registry : Registry := [("Bool", {exports := ops.foldl (fun ns o => o.publish ns) empty, requires := []})]

abbrev locals : Ctx 0 2 := (Ctx.push Fin.elim0 .bool).push .bool
abbrev scheme : Scheme := ⟨0, .arr .bool (.arr .bool .bool)⟩

def body : Term world.frag locals .bool :=
  let op (b : Binary) (x y : Term world.frag locals .bool) :=
    ((Term.global (ref (.bin b))).app x).app y
  op .imp (op .equiv (.var 1) (.var 0)) (op .imp (.var 1) (.var 0))

def definition : Body world.frag scheme := .lam (.lam body)

def extended := world.extend ["Transport", "by_eq"] scheme definition

def assertion : ClosedBool extended.frag :=
  let f : Ref extended.frag 0 := ⟨scheme, .inr .fresh, Fin.elim0⟩
  .app (.app (.global f) (.bool true)) (.app (.global ((ref .neg).map Hom.left)) (.bool false))

def compiled : Inlined.{0} locals body.erase :=
  (inline? locals body.erase).get (by decide +kernel)

/-- Two object implication introductions. Reflect Boolean equality and
substitute in the second local hypothesis. No global assumptions. -/
def proof : Derivation.Proof (Isabelle.HOL.Native.theory.obj sign) ∅ [] [] compiled.sentence.val :=
  Isabelle.HOL.Native.transport Isabelle.HOL.Native.includes (S := sign)
    (HOLLight.HasType.fvar 1 (A := .bool) trivial) (HOLLight.HasType.fvar 0 (A := .bool) trivial)

theorem by_eq (T : TypeModel) (p q : Bool) :
    definition.value (@world.model T) Fin.elim0 p q = true :=
  compiled.transfer T HOLLight.Model.standard proof (by simp)
    ((Env.push (Γ := Fin.elim0) (a := .bool) (fun i => i.elim0) p).push (a := .bool) q)

/-- Successful compilation also preserves a refutation. -/
theorem inequivalent :
    ¬ Nonempty (Derivation.Proof (Isabelle.HOL.Native.theory.obj sign) ∅ [] []
      (applied.{0} (.bin .equiv) true false).sentence.val) := by
  rintro ⟨d⟩
  exact Bool.false_ne_true ((applied (.bin .equiv) true false).transfer
    TypeModel.unit HOLLight.Model.standard d (by simp) (fun i => i.elim0))

example : inline?.{0} Fin.elim0 (.app (.global (ref (.bin .imp))) (.bool true)) = none := rfl

example : inline?.{0} (fun _ : Fin 1 => .nat) (.var 0) = none := rfl

private def branch (a : Ty 0) : Linked world.frag 0 0 :=
  .app (.app (.app ((Data.cond (Γ := Fin.elim0) a).map world.data).erase
    (.bool false)) (.bool true)) (.bool false)

example : inline?.{0} Fin.elim0 (branch .nat) = none := rfl

example : (inline?.{0} Fin.elim0 (branch .bool)).map (·.target.term) =
    some (Isabelle.HOL.Native.ifTerm .bool .falsity .truth .falsity) := rfl

/-- Read the first job of this single-file example without evaluating it. -/
def declaration {reg inputs} (b : Build .isabelle reg world inputs) :
    Option (Key × Σ s, Body world.frag s) :=
  match b.order, b.exports, b.world, b.files with
  | _, _, _, .nil .. => none
  | _, _, _, .cons file _ => match file.jobs, file.code with
    | _, .defn (k := key) sig rhs .. => some (key, ⟨sig.scheme, rhs.term⟩)
    | _, _ => none

/-- Pin both typed terms and the qualified keys in the actual build. -/
def Verified (reg : Registry) : Prop :=
  ∃ fs b, parseSources sources = .ok fs ∧ build .isabelle reg world fs.length fs = .ok b ∧
    declaration b = some (["Transport", "by_eq"], ⟨scheme, definition⟩) ∧
    ∃ (e : b.world = extended) (c : Claim b.world),
      b.claim? ["Transport", "equality_use"] = some c ∧ c.kind = .assertion ∧
      (e ▸ c : Claim extended).term = assertion ∧ c.run = true ∧
      ∀ T : TypeModel, @Claim.value _ T c = true ∧
        (translate c.term.close).holds (expand ⟨T, @b.world.model T⟩)

end Silmaril.Logic.Lem.ToIsabelle.Boolean.Example
