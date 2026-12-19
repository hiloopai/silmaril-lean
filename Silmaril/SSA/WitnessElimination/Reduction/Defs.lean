module

public import Silmaril.SSA.WitnessElimination.Defs
public import Silmaril.SSA.WitnessViews.Defs

/-! # Two witness domains for Neel Krishnaswami's base existential equation

Independent definitions for *ssa-v2* §4.11. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public noncomputable section
namespace SSA.WitnessElimination
open SSA.Std Ref RecordSaturation RecordBasis Nom
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A Y : sig.Ty}

/-- Unlike `remaining`, this drops individual covered heaps even across
an edge. Reflection on this smaller domain uses the separate binary test. -/
def uncovered (P : Assn (model N) (A :: Y :: Γ)) (es : List (Tm sig .pure Γ Y)) :
    Assn (model N) (A :: Γ) where
  sat δ := {w | w ∈ (hidden P).sat δ ∧ ∀ e ∈ es, w ∉ ((fiber P e).star .top).sat δ}
  smul_mem π δ w h :=
    ⟨(hidden P).smul_mem π δ w h.1, fun e a b => h.2 e a ((Assn.mem_smul_iff _ π δ w).mp b)⟩

/-- The three name sorts have the same carrier. Syntactically there is no
cast between them. A product provides pure projections of all three sorts. -/
abbrev Aliases : sig.Ty := .prod (.base .loc) (.prod (.base .tid) (.base .lck))

/-- One atom, available in three different syntactic sorts. -/
def triple (a : N) : (model N).ty Aliases := (a, a, a)

/-- The name case at each base sort. -/
def named (b : SBase) (a : N) : (model N).ty (.base b) :=
  match b with
  | .loc | .tid | .lck => a
  | .val => Val.name a

/-- Select one of the three projections or embed the location as a stored pointer. -/
def project (Γ : Ctx sig) : (b : SBase) → Tm sig .pure (Aliases :: Γ) (.base b)
  | .loc => .letpair (.var .z) (.var (.s .z))
  | .val => .pop (S := sig) .ptr (.letpair (.var .z) (.var (.s .z)))
  | .tid => .letpair (.var .z) (.letpair (.var .z) (.var (.s .z)))
  | .lck => .letpair (.var .z) (.letpair (.var .z) (.var .z))

/-- Pull back a witness domain only along the diagonal. Other triples
would reveal extra names to the replacement rule. -/
def diagonal {b : SBase} (P : Assn (model N) (A :: .base b :: Γ)) :
    Assn (model N) (A :: Aliases :: Γ) where
  sat δ := {w | ∃ a, δ.1.2 = triple a ∧ w ∈ P.sat ((δ.1.1, named b a), δ.2)}
  smul_mem π δ w h := by
    obtain ⟨a, e, p⟩ := h
    refine ⟨π a, congrArg (π • ·) e, ?_⟩
    cases b <;> exact P.smul_mem π _ _ p

/-- The name-free part of a stored-value witness. -/
def numbers (P : Assn (model N) (A :: .base .val :: Γ)) :
    Assn (model N) (A :: .base .val :: Γ) :=
  P.and (.pure (fun δ => ∃ n, δ.1.2 = Val.num n)
    (fun π _ ⟨n, e⟩ => ⟨n, congrArg (π • ·) e⟩))

/-- Either every witness is supported by the full input or none is.
In the one-atom case these are finite and cofinite fibers, respectively. -/
def Uniform (P : Assn (model N) (A :: Y :: Γ)) : Prop :=
  (∀ γ x w y, w ∈ P.sat ((γ, y), x) → supp (𝔸 := N) y ⊆ supp ((γ, x), w)) ∨
  (∀ γ x w y, w ∈ P.sat ((γ, y), x) → ¬ supp (𝔸 := N) y ⊆ supp ((γ, x), w))

/-- One entry and an unrestricted exit in the original five-contract
calculus. The failed comparison must survive *every* finite collection
of pure instantiations. The witness ranges over the indicated subset. -/
def PersistentFailure (N : Type) [DecidableEq N] [Infinite N] (Γ : Ctx sig)
    (Y : sig.Ty) (accept : (model N).ty Y → Prop) : Prop :=
  ∃ (C A : sig.Ty) (t u : RTm (model N) Γ (.arr C) (.lab (.arr A)))
    (P : Assn (model N) (A :: Y :: Γ)),
    let L := LTyR.arr (I := model N) (Γ := Γ) C .top .one
    (∀ γ x w y, w ∈ P.sat ((γ, y), x) → accept y) ∧
    Uniform P ∧ Antichain (hidden P) ∧ OneOrbit P ∧ (visible P).Entails .bot ∧
    (hidden P).Entails (ambiguous (hidden P)) ∧ WitnessViews.retain P = P ∧
    EqAt L.wk t.wk u.wk P ∧ ∀ es, ¬ EqAt L t u (uncovered P es)

def NumberFailure (N : Type) [DecidableEq N] [Infinite N] (Γ : Ctx sig) : Prop :=
  PersistentFailure N Γ (.base .val) (fun y => ∃ n, y = Val.num n)

def NameFailure (N : Type) [DecidableEq N] [Infinite N] (Γ : Ctx sig) : Prop :=
  PersistentFailure N Γ Aliases (fun y => ∃ a, y = triple a)

end SSA.WitnessElimination
