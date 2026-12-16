module

public import Silmaril.SSA.AssertionCompleteness.Targets.Rules
public import Silmaril.SSA.Krishnaswami.Std.Specs.Thms

/-!
# Neel Krishnaswami's completeness questions C1–C3

New formulations over the pinned sequential calculus. A real program is
an `LTm`, so the two sides have the same syntax in every interpretation.
The model class and assertion language must be specified before asking
about completeness. See the [source guide](../README.md).
-/

@[expose] public section

namespace Silmaril.SSA.AssertionCompleteness

open _root_.SSA

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] {S : Sig}

/-- Include the real, sequential language in the assertion calculus. -/
def realize (I : Ref.Model N S W) {Γ : Ctx S} {l : S.LTy} {p : S.CTy} :
    LTm S Γ l p → Ref.RTm I Γ l p
  | .stoup => .stoup
  | .fst t => .fst (realize I t)
  | .snd t => .snd (realize I t)
  | .pair s t => .pair (realize I s) (realize I t)
  | .top => .top
  | .lam r => .lam (realize I r)
  | .fix s t => .fix (realize I s) (realize I t)
  | .app t v => .app (realize I t) v
  | .let_ v r => .let_ v (realize I r)
  | .op f v r => .op f v (realize I r)
  | .letpair v r => .letpair v (realize I r)
  | .case v r s => .case v (realize I r) (realize I s)
  | .abort v => .abort v
  | .slet t u => .slet (realize I t) (realize I u)

/-- Check label bodies as well as regions. Only used action symbols matter. -/
def fragment (loops : Prop) (actions : S.EOp → Prop)
    {Γ : Ctx S} {l : S.LTy} {p : S.CTy} : LTm S Γ l p → Prop
  | .stoup | .top | .abort _ => True
  | .fst t | .snd t | .app t _ => fragment loops actions t
  | .lam r | .let_ _ r | .letpair _ r => fragment loops actions r
  | .pair s t | .slet s t | .case _ s t => fragment loops actions s ∧ fragment loops actions t
  | .fix s t => loops ∧ fragment loops actions s ∧ fragment loops actions t
  | .op f _ r => actions f ∧ fragment loops actions r

/-- C2 includes the four heap operations, excluding scheduler choice. -/
def heapStraight {Γ : Ctx Std.sig} {l : Std.sig.LTy} (r : Reg Std.sig Γ l) :=
  fragment False (fun f => f ≠ Std.SEOp.ch) r

/-- C3 restricts action arities. Pure instructions, including tests, remain. -/
def unitActions {Γ : Ctx S} {l : S.LTy} (r : Reg S Γ l) :=
  fragment True (fun f => S.esrc f = .unit ∧ S.etrg f = .unit) r

/-- A member of a class can have its own name and state spaces. -/
structure Interpretation (S : Sig) where
  Names : Type
  State : Type
  [dec : DecidableEq Names]
  [inf : Infinite Names]
  [sep : NomSepAlg Names State]
  model : Ref.Model Names S State

attribute [instance] Interpretation.dec Interpretation.inf Interpretation.sep

/-- A common language of preconditions and refined exit types with an
interpretation at each model. The index may range over all models of a theory. -/
structure Language {K : Type*} (M : K → Interpretation S) where
  Pre : Ctx S → Type
  Post : Ctx S → S.LTy → Type
  pre : ∀ i {Γ}, Pre Γ → Ref.Assn (M i).model Γ
  post : ∀ i {Γ l}, Post Γ l → Ref.LTyR (M i).model Γ l

namespace Language

variable {K : Type*} {M : K → Interpretation S} (A : Language M)
    {Γ : Ctx S} {l : S.LTy}

/-- Use both safety typings and agreement in every frame. -/
def Valid (i : K) (L : A.Post Γ l) (r s : Reg S Γ l) (P : A.Pre Γ) : Prop :=
  Ref.EqReg (A.post i L) (realize (M i).model r) (realize (M i).model s) (A.pre i P)

/-- C1 typicality of the distinguished interpretation. -/
def Typical (std : K) : Prop :=
  ∀ {Γ l} (L : A.Post Γ l) (r s : Reg S Γ l) (P : A.Pre Γ),
    A.Valid std L r s P → ∀ i, A.Valid i L r s P

/-- C1 for the port's rules with entailment and typing at the designated model. -/
def C1 (i : K) (sg : Ref.Specs (M i).model) (e : Ref.EffAlg (M i).model) : Prop :=
  ∀ {Γ l} (L : A.Post Γ l) (r s : Reg S Γ l) (P : A.Pre Γ),
    (∀ j, A.Valid j L r s P) →
    Ref.Der sg e (.eqReg (A.post i L) (realize (M i).model r) (realize (M i).model s) (A.pre i P))

/-- C3 for the structural, congruence, value and fix rules. Take all
interpretations of the actions as the class. Typings use no region axioms. -/
def C3At (Γ : Ctx S) (l : S.LTy) (i : K) (sg : Ref.Specs (M i).model) (e : Ref.EffAlg (M i).model) : Prop :=
  ∀ (L : A.Post Γ l) (r s : Reg S Γ l) (P : A.Pre Γ),
    unitActions r → unitActions s → (∀ j, A.Valid j L r s P) →
    ∃ d : Ref.Der { sg with ax := fun _ _ _ _ => False } e
      (.eqReg (A.post i L) (realize (M i).model r) (realize (M i).model s) (A.pre i P)), ControlEq d

/-- C3 with just the unit-action restriction of §6.4. Use `C3At` with
control-only inputs and pure tests for the narrower reading in ideas §6.7. -/
def C3 (i : K) (sg : Ref.Specs (M i).model) (e : Ref.EffAlg (M i).model) : Prop :=
  ∀ Γ l, A.C3At Γ l i sg e

end Language

/-- C2 for a specified set of instance axioms and the pinned data. -/
def C2 (sg : Ref.Specs (Std.model N)) (e : Ref.EffAlg (Std.model N)) : Prop :=
  ∀ {Γ l} (L : Ref.LTyR (Std.model N) Γ l) (r s : Reg Std.sig Γ l)
    (P : Ref.Assn (Std.model N) Γ),
    heapStraight r → heapStraight s →
    Ref.EqReg L (realize (Std.model N) r) (realize (Std.model N) s) P →
    Ref.Der sg e (.eqReg L (realize (Std.model N) r) (realize (Std.model N) s) P)

variable {I : Ref.Model N S W} {Γ : Ctx S}

/-- Complement is available for semantic assertions, including alias tests. -/
def neg (P : Ref.Assn I Γ) : Ref.Assn I Γ :=
  ⟨fun γ => (P.sat γ)ᶜ, fun π γ w h => mt (P.mem_smul_iff π γ w).mp h⟩

/-- All leaves of a finite decision tree of tests, including inconsistent leaves. -/
def splits (P : Ref.Assn I Γ) : List (Ref.Assn I Γ) → List (Ref.Assn I Γ)
  | [] => [P]
  | q :: qs => splits (P.and q) qs ++ splits (P.and (neg q)) qs

namespace Pointers

abbrev Loc : Std.sig.Ty := .base .loc

/-- Identical heaps and actions. Forget pointer injectivity in the second
interpretation, keeping infinitely many numeric values. -/
noncomputable abbrev collapsed : Ref.Model ℕ Std.sig (Heap ℕ) :=
  { Std.model ℕ with
    pop := fun p _ => match p with | .num n => .num n | .ptr => .num 0
    pop_smul := by intro p; cases p <;> intros <;> rfl }

noncomputable def models (b : Bool) : Interpretation Std.sig :=
  ⟨ℕ, Heap ℕ, if b then collapsed else Std.model ℕ⟩

/-- No assumptions on the exits, and equality of two pure pointer values. -/
def unrestricted (I : Ref.Model N S W) (Γ : Ctx S) : (l : S.LTy) → Ref.LTyR I Γ l
  | .top => .top
  | .arr A => .arr A .top .none
  | .prod l k => .prod (unrestricted I Γ l) (unrestricted I Γ k)

noncomputable def language : Language models where
  Pre Γ := Tm Std.sig .pure Γ Loc × Tm Std.sig .pure Γ Loc
  Post _ _ := Unit
  pre _ _ t := .eq (Tm.pop (S := Std.sig) .ptr t.1) (Tm.pop (S := Std.sig) .ptr t.2)
  post i Γ l _ := unrestricted (models i).model Γ l

end Pointers

/-- Unit jump, one immediate exit through a fix, or an infinite back edge. -/
inductive Flow where
  | jump | exit | repeat

def Flow.term : Flow → Reg S Γ (.arr .unit)
  | .jump => .app .stoup .unit
  | .exit => .app (.fix .stoup (.fst .stoup)) .unit
  | .repeat => .app (.fix .stoup (.snd .stoup)) .unit

end Silmaril.SSA.AssertionCompleteness
