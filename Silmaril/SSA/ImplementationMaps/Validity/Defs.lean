module

public import Silmaril.SSA.ImplementationMaps.Denotation.Thms
public import Silmaril.SSA.LocalOutcomes.Typing.Thms

/-! # Model obligations for Neel Krishnaswami's *ssa-v2* §§6–7 -/

@[expose] public section

namespace SSA.Ref.ImplementationMaps

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

/-- Exactly the premises of the pinned soundness theorem. Locality and
the global attributes of actions are separate. -/
structure ValidModel (V : Specs I) : Prop where
  equivariant : I.mach.Equivariant
  noInvent : I.mach.NoInvent
  w1 : NomSepAlg.W1 𝔸 W
  w2 : NomSepAlg.W2 𝔸 W
  specs : ∀ f, (V.sp f).Valid (V.fresh f)
  axioms : ∀ {Γ l} (L : LTyR I Γ l) (r s : RTm I Γ l .reg) (P : Assn I Γ),
    V.ax L r s P → EqReg L r s P

abbrev input (U : Specs I) (f : S.EOp) : Tm S .pure [(U.sp f).G, S.esrc f] (S.esrc f) :=
  .var (.s .z)

/-- Action effects need the indicated predicate at just the open specification instance. -/
def Nonblocking (F : Syntax I) (U : Specs I) (E : EffAlg I) : Prop :=
  ∀ f, (F.body f).isSome → E.pred .nb (E.act f (input U f))

/-- To infer a global attribute from a typed body, every accepted input must
extend an instance of its precondition. -/
def Covers (F : Syntax I) (keep : F.body I.sched.ch.kind = none) (U : Specs I) (f : S.EOp) : Prop :=
  ∀ a w, Accepts I.M (F.code ⟨f, a⟩) w →
    ∃ b h g, h ∈ (contract F keep (U.sp f)).pre a b ∧ SepAlg.Join h g w

end SSA.Ref.ImplementationMaps
