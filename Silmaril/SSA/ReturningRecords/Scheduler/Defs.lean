module

public import Silmaril.SSA.ReturningRecords.Defs

/-!
# Scheduler choice in returning heap code

New counterexample for [Neel Krishnaswami’s *ssa-v2*](../../../../NOTICES/KrishnaswamiSSA/README.md).
The traversal adapts `BaseStructure.Weakening.redirect`. It acts on explicit
instructions in terms and leaves the machine and its scheduler unchanged.
-/

@[expose] public section
noncomputable section
namespace SSA.ReturningRecords.Scheduler

open Ref SSA.Std HeapTypicality
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}

abbrev Bit : sig.Ty := .sum .unit .unit

/-- A closed left (false) or right (true) injection. -/
def bit (b : Bool) : Tm sig .pure Γ Bit :=
  if b then .inr .unit else .inl .unit

/-- Bind the fixed reply to an explicit scheduler call. Retain all four heap actions. -/
def resolveCall (b : Bool) : (f : sig.EOp) → Tm sig .pure Γ (sig.esrc f) →
    RTm (model N) (sig.etrg f :: Γ) l .reg → RTm (model N) Γ l .reg
  | .ch, _, r => .let_ (bit b) r
  | .read, v, r => .op .read v r
  | .write, v, r => .op .write v r
  | .alloc, v, r => .op .alloc v r
  | .free, v, r => .op .free v r

/-- Resolve sequential calls, including those in recursive labels and
parallel continuations. Leave isolated thread bodies alone. -/
def resolve (b : Bool) : {Γ : Ctx sig} → {l : sig.LTy} → {p : sig.CTy} →
    RTm (model N) Γ l p → RTm (model N) Γ l p
  | _, _, _, .stoup => .stoup
  | _, _, _, .fst t => .fst (resolve b t)
  | _, _, _, .snd t => .snd (resolve b t)
  | _, _, _, .pair t s => .pair (resolve b t) (resolve b s)
  | _, _, _, .top => .top
  | _, _, _, .lam r => .lam (resolve b r)
  | _, _, _, .fix s t => .fix (resolve b s) (resolve b t)
  | _, _, _, .app t v => .app (resolve b t) v
  | _, _, _, .let_ v r => .let_ v (resolve b r)
  | _, _, _, .op f v r => resolveCall b f v (resolve b r)
  | _, _, _, .letpair v r => .letpair v (resolve b r)
  | _, _, _, .case v r s => .case v (resolve b r) (resolve b s)
  | _, _, _, .abort v => .abort v
  | _, _, _, .slet t u => .slet (resolve b t) (resolve b u)
  | _, _, _, .inhale A P r => .inhale A P (resolve b r)
  | _, _, _, .exhale A P r => .exhale A P (resolve b r)
  | _, _, _, .observe A P r => .observe A P (resolve b r)
  | _, _, _, .new r => .new (resolve b r)
  | _, _, _, .par r s t => .par r s (resolve b t)

/-- Preserve the input, exits, typing mode and effects. -/
def resolveJudg (b : Bool) : Judg (model N) (effects N) → Judg (model N) (effects N)
  | .reg m L r P ε => .reg m L (resolve b r) P ε
  | .lab m L t M => .lab m L (resolve b t) M
  | .eqReg L r s P => .eqReg L (resolve b r) (resolve b s) P
  | .eqLab L t u M => .eqLab L (resolve b t) (resolve b u) M

abbrev Reply := PUnit.{1} ⊕ PUnit.{1}
abbrev Exit : sig.LTy := .arr Bit
abbrev Entry : sig.LTy := .arr .unit

/-- Accept either bit and every heap. -/
abbrev exit (N : Type) [DecidableEq N] [Infinite N] (Γ : Ctx sig) : LTyR (model N) Γ Exit :=
  .arr Bit .top .one

/-- Forward the reply when `flip = false`, complement it otherwise. -/
def answer (flip : Bool) : Tm sig .pure (Bit :: Γ) Bit :=
  .case (.var .z) (bit flip) (bit (!flip))

/-- A real, loop-free λ_lab region. -/
def query (flip : Bool) : Reg sig Γ Exit :=
  .op (S := sig) .ch .unit (.app .stoup (answer flip))

/-- The same experiment at a single unit entry. -/
def label (flip : Bool) : Lbl sig Γ Exit Entry := .lam (query flip)

/-- Both replies, each with the original heap and no private names. -/
def outcomes (w : Heap N) : Set (Nom.Res N (Reply × Heap N)) :=
  {o | ∃ x : Reply, o = Nom.Res.mk ∅ (x, w)}

end SSA.ReturningRecords.Scheduler
