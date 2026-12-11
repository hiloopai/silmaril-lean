module

public import Silmaril.Logic.Lem.Development.Primitives.Reinterpret

/-! # Reinterpreting a nominal token and its reader

The candidate stores the opposite bit in a different carrier. Check the
two slots locally, then reuse truth of the assertion in the reference. -/

@[expose] public section

namespace Silmaril.Logic.Lem.Development.Examples.Token

open Core

abbrev key : TypeCtor := ⟨["A"], "token", 0, 0⟩
abbrev token : Ty 0 := .named key Fin.elim0 Fin.elim0
abbrev read : Scheme := ⟨0, .arr token .bool⟩
abbrev val : Scheme := ⟨0, token⟩

inductive Symbols : Scheme → Type
  | read : Symbols read
  | val : Symbols val

abbrev frag : Fragment := ⟨Symbols⟩

def tag : Ref frag 0 := ⟨val, .val, Fin.elim0⟩
def test : Ref frag 0 := ⟨read, .read, Fin.elim0⟩
def body : Term frag (Fin.elim0 : Ctx 0 0) .bool := .app (.global test) (.global tag)
def p := body.close

abbrev plainTypes : TypeModel := ⟨fun _ _ _ => ⟨Bool, false⟩⟩
abbrev liftedTypes : TypeModel := ⟨fun _ _ _ => ⟨ULift Bool, ULift.up true⟩⟩
def reference : Interpretation frag := ⟨plainTypes, fun
  | _, .val, _ => true
  | _, .read, _ => id⟩

def candidate : Interpretation frag := ⟨liftedTypes, fun
  | _, .val, _ => .up false
  | _, .read, _ => fun b => !b.down⟩

def changeBit : Bool ≃ ULift Bool :=
  ⟨fun b => .up (!b), fun b => !b.down, fun b => by cases b <;> rfl,
    fun ⟨b⟩ => by cases b <;> rfl⟩

abbrev layout := ToHOL.layout body
abbrev binding := ToHOL.binding body

def atoms (ε : TyEnv 0) : ToHOL.AtomEquiv reference.types layout Fin.elim0 (binding.model candidate.terms ε) :=
  fun a h => (List.mem_singleton.mp (show a ∈ [tag.type] from h)).symm ▸ changeBit

def representation (ε : TyEnv 0) :
    ToHOL.Representation binding reference.terms Fin.elim0 (binding.model candidate.terms ε) :=
  ToHOL.Representation.ofAtoms binding reference.terms (atoms ε) (by
    rintro ρ (_ | _ | k) r hr
    case succ.succ => nomatch hr
    all_goals cases Option.some.inj hr; exact binding.eval_global candidate.terms ε ρ rfl)

theorem cover : CoversInstances p reference candidate :=
  fun ε => ⟨Fin.elim0, ⟨representation ε⟩⟩

theorem valid : p.holds candidate := cover.holds (fun _ _ => rfl)

end Silmaril.Logic.Lem.Development.Examples.Token
