module

public import Silmaril.SSA.BasePreservation.Tightening.Thms

/-! # Base stoup β inside parallel threads

New tests of Neel Krishnaswami's `Ref.Der` in *ssa-v2*.
See `NOTICES/KrishnaswamiSSA` and `notes/lab-assertions.md` §6.1.
-/

@[expose] public section

namespace SSA.BasePreservation.Parallel
open Ref Nom SSA.Std BaseStructure Escape Conservativity.Sequential

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy} {p : sig.CTy}
  {A B : sig.Ty}

/-- A region that can be checked at any partial precondition and exit.
Inhaling an element of the empty type yields no step. -/
noncomputable def stuck (N : Type) [DecidableEq N] [Infinite N] (Γ : Ctx sig) (l : sig.LTy) :
    RTm (model N) Γ l .reg := .inhale .zero .bot (.abort (.var .z))

inductive Test where
  | all
  | left
  | right

def bound : {Γ : Ctx sig} → {l : sig.LTy} → {p : sig.CTy} → RTm (model N) Γ l p → Bool
  | _, _, _, .slet .. => true
  | _, _, _, _ => false

def Test.select (test : Test) (x : RTm (model N) Γ (.arr A) .reg) (y : RTm (model N) Γ (.arr B) .reg) : Bool :=
  match test with
  | .all => true
  | .left => bound x
  | .right => bound y

/-- Replace selected parallel nodes by a blocked region. Keep the threads
of unselected nodes intact and recurse only into their continuation. -/
noncomputable def cut (z : Test) : {Γ : Ctx sig} → {l : sig.LTy} → {p : sig.CTy} →
    RTm (model N) Γ l p → RTm (model N) Γ l p
  | _, _, _, .stoup => .stoup
  | _, _, _, .top => .top
  | _, _, _, .fst t => .fst (cut z t)
  | _, _, _, .snd t => .snd (cut z t)
  | _, _, _, .pair t s => .pair (cut z t) (cut z s)
  | _, _, _, .lam r => .lam (cut z r)
  | _, _, _, .fix s t => .fix (cut z s) (cut z t)
  | _, _, _, .app t v => .app (cut z t) v
  | _, _, _, .let_ v r => .let_ v (cut z r)
  | _, _, _, .op f v r => .op f v (cut z r)
  | _, _, _, .letpair v r => .letpair v (cut z r)
  | _, _, _, .case v r s => .case v (cut z r) (cut z s)
  | _, _, _, .abort v => .abort v
  | _, _, _, .slet t u => .slet (cut z t) (cut z u)
  | _, _, _, .inhale A P r => .inhale A P (cut z r)
  | _, _, _, .exhale A P r => .exhale A P (cut z r)
  | _, _, _, .observe A P r => .observe A P (cut z r)
  | _, _, _, .new r => .new (cut z r)
  | Γ, l, _, .par x y r => if z.select x y then stuck N Γ l else .par x y (cut z r)

noncomputable def Test.judgment (z : Test) : Site.J N → Site.J N
  | .reg μ L r P ε => .reg μ L (cut z r) P ε
  | .lab μ L t M => .lab μ L (cut z t) M
  | .eqReg L r s P => .eqReg L (cut z r) (cut z s) P
  | .eqLab L t u M => .eqLab L (cut z t) (cut z u) M

/-- Keep an arbitrary component, or rewrite embedded code by any λ_lab equation. -/
inductive Change :
    RTm (model N) Γ l .reg → RTm (model N) Γ l .reg → Prop
  | same (r : RTm (model N) Γ l .reg) : Change r r
  | calcEq {r s : Reg sig Γ l} (e : LEqv r s) : Change (embed _ r) (embed _ s)

/-- Run a unit-returning thread on the indicated side beside an immediate return. -/
noncomputable def beside (left : Bool) (r : RTm (model N) Γ (.arr .unit) .reg) :
    RTm (model N) Γ (.arr .unit) .reg :=
  if left then .par r (.app .stoup .unit) (.app .stoup .unit)
  else .par (.app .stoup .unit) r (.app .stoup .unit)

/-- Two spellings of the ordinary unit jump, related by stoup β. -/
def jump (wrap : Bool) : Reg sig Γ (.arr .unit) :=
  if wrap then .slet .stoup (.app .stoup .unit) else .app .stoup .unit

/-- Choose the spelling independently in each thread. -/
noncomputable def pair (N : Type) [DecidableEq N] [Infinite N] (a b : Bool) :
    RTm (model N) [] (.arr .unit) .reg :=
  .par (embed _ (jump a)) (embed _ (jump b)) (.app .stoup .unit)

noncomputable def exit (N : Type) [DecidableEq N] [Infinite N] :
    LTyR (model N) [] (.arr .unit) := .arr .unit .emp .one

end SSA.BasePreservation.Parallel
