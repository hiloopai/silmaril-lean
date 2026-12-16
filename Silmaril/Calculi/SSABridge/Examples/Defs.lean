module

public import Silmaril.Calculi.SSABridge.Labels.Defs
public import Silmaril.Calculi.SSABridge.Spawn.Defs
public import Silmaril.Calculi.SSABridge.Defs

/-! # Examples in Neel Krishnaswami's intrinsic syntax -/

@[expose] public section

namespace Silmaril.Calculi.SSABridge.Examples

variable {S : SSA.Sig}

/-- Enter with a left flag. Feed back a right flag once, then return the
captured argument from underneath the loop and case binders. -/
def oneRetry (A : S.Ty) : SSA.Tm S .imp [A] A :=
  .iter (.inl (B := .unit) .unit)
    (.case (.var .z) (.inr (.inr .unit)) (.inl (.var (.s (.s .z)))))

/-- Read the old variable and the first component under a pair binder. -/
def capture (A B C : S.Ty) : SSA.Tm S .pure [A, .prod B C] (.prod A B) :=
  .letpair (.var (.s .z)) (.pair (.var (.s (.s .z))) (.var (.s .z)))

/-- The unused summand annotates an intermediate type only. -/
def discardTag (A : S.Ty) : SSA.Tm S .imp [] .unit :=
  .let_ (.inl (B := A) .unit) .unit

/-- Jump to the older of two labels, carrying the input. -/
def older (A B : S.Ty) : SSA.Reg S [B] (SSA.lty [A, B]) :=
  .app (SSA.LTm.proj (.s .z) .stoup) (.var .z)

variable {N W : Type} [DecidableEq N] [Infinite N] [SSA.NomSepAlg N W]
  (I : SSA.Ref.Model N S W) (f g : S.EOp)

/-- Run two actions in parallel and return their results in branch order. -/
def joinActions : SSA.Ref.RTm I [S.esrc f, S.esrc g] (.arr (.prod (S.etrg f) (S.etrg g))) .reg :=
  .par (.op f (.var .z) (.app .stoup (.var .z)))
    (.op g (.var (.s .z)) (.app .stoup (.var .z)))
    (.app .stoup (.pair (.var (.s .z)) (.var .z)))

def joinCode : Parallel.Code S 2 :=
  .let₂ (.par (.let₁ (.op (.imp f) (.bv 0)) (.bv 0)) (.let₁ (.op (.imp g) (.bv 1)) (.bv 0)))
    (.pair (.bv 1) (.bv 0))

variable {A B : S.Ty} (p : SSA.Ref.Assn I [B, A])

/-- Observe an assertion over the current input and the result of the observation. -/
def watch : SSA.Ref.RTm I [A] (.arr B) .reg :=
  .observe B p (.app .stoup (.var .z))

/-- Leave one action running in a child while the parent returns unit. -/
def background : SSA.Ref.STm I [S.esrc f] (.arr .unit) :=
  .spawn (.lift (.op f (.var .z) (.app .stoup .unit))) (.lift (.app .stoup .unit))

end Silmaril.Calculi.SSABridge.Examples
