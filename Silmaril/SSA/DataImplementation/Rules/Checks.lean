module

public import Silmaril.SSA.DataImplementation.Rules.Grades
public import Silmaril.SSA.DataImplementation.Rules.Heap

/-! # Two source sorts represented by the same tagged target type -/

@[expose] public section

namespace SSA.Ref.DataImplementation.Examples

/-- One location sort, data and an auxiliary logical sort. The two
actions can be a scheduler choice and a data operation. -/
abbrev source : Sig where
  Base := Option Bool
  POp := Unit
  EOp := Bool
  psrc _ := .base (some false)
  ptrg _ := .base (some false)
  esrc f := if f then .base (some false) else .unit
  etrg f := if f then .base (some false) else .sum .unit .unit

abbrev bit (T : Sig) : T.Ty := .sum .unit .unit

def image (T : Sig) (loc : T.Base) : Image source T where
  base x := match x with
    | none => .base loc
    | some _ => bit T
  pop _ := .case (.var .z) (.inr .unit) (.inl .unit)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {T : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 source W} {J : Model 𝔸 T W} {V : Values (image T J.loc) I J}
  {E : EffAlg I} {D : EffAlg J} {G : Effects V E D} {U : Specs I} {Z : Specs J}

abbrev data : source.Ty := .base (some false)
abbrev witness : source.Ty := .base (some true)

-- The witness is newest. Its position survives the identification of the two types.
example : (image T J.loc).var (Γ := [witness, data]) (.s .z) =
    (Var.s .z : Var [bit T, bit T] (bit T)) := rfl

example (P : Assn I [witness, data]) :
    V.assn P.ex = (V.assn P).ex (A := bit T) := V.ex P

-- An implementation returning the argument needs no contract ghost at runtime.
example (v : Tm T .pure [bit T] (bit T)) :
    (Call.code (.app .stoup (.var .z)) : Call J (bit T) (bit T)).Correct Z D False v
      .emp .emp D.one :=
  ⟨id, .app .stoup _ (Fx.one_le _)⟩

-- Start from a source derivation of an exact axiom instance with a frame.
example {C : Calls (image T J.loc) J} (H : Rules G C U Z) {Γ l}
    {L : LTyR I Γ l} {r s P} (h : U.ax L r s P)
    (σ : Subst Γ [witness, data]) (X : Assn I [witness, data]) :
    Der Z D (.eqReg (V.label ((L.substS σ).star X)) (V.term C (r.subst σ))
      (V.term C (s.subst σ)) (V.assn ((P.substS σ).star X))) :=
  H.preserve (.ax σ X h)

end SSA.Ref.DataImplementation.Examples
