module

public import Silmaril.SSA.RecordBasis.Witness.Defs
public import Silmaril.SSA.WitnessPackets.Defs

/-! # Observing a key when hiding a base label witness

Independent extension of **Neel Krishnaswami**’s *ssa-v2* base label equations.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/witness-views.md`.
-/

@[expose] public noncomputable section

namespace SSA.WitnessViews

open Ref Nom SSA.Std SepAlg RecordSaturation RecordBasis
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A Z Y : sig.Ty}

/-- The reply must agree across two admitted portions of a common framed state. -/
abbrev Reads (Q : Assn (model N) (A :: Γ)) : Prop :=
  BaseRecordEquality.Recoverable (.arr A Q .none)

/-- Observe a reply and jump with it, leaving ownership with the caller. -/
def look (Q : Assn (model N) (A :: Γ)) : RTm (model N) Γ (.arr A) .reg :=
  .observe A Q (.app .stoup (.var .z))

/-- Receive the key and recover the original argument. -/
def view (R : Assn (model N) (A :: Z :: Γ)) : RTm (model N) Γ (.arr A) (.lab (.arr Z)) :=
  .lam (look R)

/-- Read the key from the argument and heap. The stoup let keeps the
observation intact when substituting the receiver. -/
def send (R : Assn (model N) (A :: Z :: Γ)) : RTm (model N) Γ (.arr Z) (.lab (.arr A)) :=
  .lam (.slet .stoup (look (WitnessPackets.swap R)))

/-- At the same footprint some admissible witness and the environment
supply every name of the key. The witness need not be the key. -/
def Exposes (R : Assn (model N) (A :: Z :: Γ)) (P : Assn (model N) (A :: Y :: Γ)) : Prop :=
  ∀ γ z x w, w ∈ R.sat ((γ, z), x) → ∃ y, w ∈ P.sat ((γ, y), x) ∧ supp (𝔸 := N) z ⊆ supp (γ, y)

/-- The two observations agree across common frames. Each input
extends a footprint at which the witness can supply the key. -/
def HasView (P : Assn (model N) (A :: Y :: Γ)) : Prop :=
  ∃ (Z : sig.Ty) (R : Assn (model N) (A :: Z :: Γ)), Reads R ∧ Reads (WitnessPackets.swap R) ∧
    Exposes R P ∧ (hidden P).Entails ((hidden R).star .top)

/-- Each arrow has a separate graph. Entry grades are unchanged. -/
def Entries : {k : sig.LTy} → LTyR (model N) (Y :: Γ) k → Prop
  | _, .top => True
  | _, .prod V W => Entries V ∧ Entries W
  | _, .arr _ P _ => HasView P

/-- At this footprint a compatible input can change the argument while keeping
the witness, or change the witness while keeping the argument. -/
def clash (P : Assn (model N) (A :: Y :: Γ)) : Assn (model N) (A :: Γ) :=
  (hidden (ambiguous P)).or (ambiguous (WitnessPackets.swap P)).ex

/-- Retain the argument-indexed compatibility components containing a clash. -/
def remainder (P : Assn (model N) (A :: Y :: Γ)) : Assn (model N) (A :: Γ) :=
  spread (hidden P) (clash P)

/-- Forget arguments for connectivity only, retaining whole components.
This keeps both inputs witnessing any ambiguity. -/
def components (P : Assn (model N) (A :: Y :: Γ)) : Assn (model N) Γ :=
  spread (hidden P).ex (clash P).ex

/-- Restrict the premise to components containing a clash. -/
def retain (P : Assn (model N) (A :: Y :: Γ)) : Assn (model N) (A :: Y :: Γ) :=
  P.and (components P).wk.wk

/-- The original ambiguous failure test with one further input constraint.
Each compatible-heap component at an environment contains a clash. -/
def ClashFailure (N : Type) [DecidableEq N] [Infinite N] (Γ : Ctx sig) (Y : sig.Ty) : Prop :=
  ∃ (C A : sig.Ty) (t u : RTm (model N) Γ (.arr C) (.lab (.arr A)))
    (P : Assn (model N) (A :: Y :: Γ)),
    let L := LTyR.arr (I := model N) (Γ := Γ) C .top .one
    Antichain (hidden P) ∧ OneOrbit P ∧ (visible P).Entails .bot ∧
      (hidden P).Entails (ambiguous (hidden P)) ∧ retain P = P ∧
      EqAt L.wk t.wk u.wk P ∧ ¬ EqAt L t u (hidden P)

end SSA.WitnessViews
