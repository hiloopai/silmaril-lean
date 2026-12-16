module

public import Silmaril.SSA.AssertionPowerset.Derived.Thms
public import Silmaril.SSA.Krishnaswami.Ref.GhostComm.Defs

/-!
# Neel Krishnaswami's exchange of regions

*λ_lab with assertions: the calculus, powerset version*, §4.8.
The primitive law only compares two adjacent calls returning their
ordered pair. No loop, arbitrary continuation or region appears in it.
-/

@[expose] public section

namespace Silmaril.SSA.RegionExchange

open _root_.SSA AssertionPowerset SSA.SepAlg
universe u
variable {S : Sig} {Γ : Ctx S} {A B : S.Ty} {L : S.LTy}

/-- Run two single-exit regions and then the common continuation.
Its newest variable is the result of the second region. -/
def first (r : Reg S Γ (.arr A)) (s : Reg S Γ (.arr B)) (k : Reg S (B :: A :: Γ) L) :
    Reg S Γ L :=
  .slet (.lam (.slet (.lam k) s.wk)) r

/-- Exchange the regions and restore the order of the continuation's variables. -/
def second (r : Reg S Γ (.arr A)) (s : Reg S Γ (.arr B)) (k : Reg S (B :: A :: Γ) L) :
    Reg S Γ L :=
  first s r (k.ren Ren.swap)

abbrev CallCtx (f g : S.EOp) : Ctx S := [S.esrc g, S.esrc f]
abbrev Results (f g : S.EOp) : S.LTy := .arr (.prod (S.etrg f) (S.etrg g))

def calls (f g : S.EOp) : Reg S (CallCtx f g) (Results f g) :=
  .op f (.var (.s .z)) (.op g (.var (.s .z))
    (.app .stoup (.pair (.var (.s .z)) (.var .z))))

def reversed (f g : S.EOp) : Reg S (CallCtx f g) (Results f g) :=
  .op g (.var .z) (.op f (.var (.s (.s .z)))
    (.app .stoup (.pair (.var .z) (.var (.s .z)))))

variable {H : Type u} [SepAlg H] (C : Spec H S)

/-- Syntactic §4.7 independence at separated footprints and the product
postcondition, for each choice of arguments and contract ghosts. -/
def Primitive (G : C.Schemas) (f g : S.EOp) : Prop :=
  ∀ a b (e : (C.contract f a).Ghost) (d : (C.contract g b).Ghost),
    C.EqDer G false true ⟨calls f g, ((.unit, a), b), .unit⟩
      ⟨reversed f g, ((.unit, a), b), .unit⟩
      (star ((C.contract f a).pre e) ((C.contract g b).pre d))
      (fun p => star ((C.contract f a).post e p.1) ((C.contract g b).post d p.2))

end Silmaril.SSA.RegionExchange
