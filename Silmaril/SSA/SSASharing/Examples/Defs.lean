module

public import Silmaril.SSA.SSASharing.Thms

/-! Regression examples for shared cases and recursive entries. -/

@[expose] public section

namespace SSA.Sharing.Examples

variable {S : Sig} {Γ : Ctx S}

/-- Choose a payload using a free input. -/
def choose (x : Var Γ (.sum .unit .unit)) : Tm S .imp Γ .unit :=
  .case (.var x) (.var .z) (.var .z)

/-- A linear sequence of case expressions, the tail in continuation position. -/
def cascade : {Γ : Ctx S} → Var Γ (.sum .unit .unit) → Nat → Tm S .imp Γ .unit
  | _, _, 0 => .unit
  | _, x, n + 1 => .let_ (choose x) (cascade (.s x) n)

/-- Two positions with the same payload type. -/
abbrev entries (S : Sig) : S.LTy := .prod (.arr .unit) (.arr .unit)

/-- The first block either exits or calls the second. The second calls
the first. Both see the free discriminant. -/
def loop (S : Sig) : Lbl S [.sum .unit .unit] (.arr .unit) (entries S) :=
  .fix .stoup (.pair
    (.lam (.case (.var (.s .z))
      (.app (.fst .stoup) (.var .z)) (.app (.snd (.snd .stoup)) (.var .z))))
    (.lam (.app (.fst (.snd .stoup)) (.var .z))))

/-- Both entries are used. The left leaf has index one. -/
def caller (S : Sig) : Ord.ARgn S [.sum .unit .unit] (leaves (entries S)) :=
  .case (.var .z) (.br (.s .z) (.var .z)) (.br .z (.var .z))

end SSA.Sharing.Examples
