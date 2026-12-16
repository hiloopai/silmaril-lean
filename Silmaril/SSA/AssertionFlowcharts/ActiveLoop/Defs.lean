module

public import Silmaril.SSA.AssertionFlowcharts.UnitAction.Defs
public import Silmaril.SSA.AssertionFlowcharts.ActiveLoop.Path

/-!
# Two kinds of divergence in Neel Krishnaswami's assertion calculus

The interpretation of the test and the transition relation of the
unit action may vary. Only the proof of non-derivability specializes
to a particular state space.
-/

@[expose] public section

namespace Silmaril.SSA.AssertionFlowcharts.ActiveLoop

open _root_.SSA Ref Nom AssertionCompleteness

abbrev sig : Sig :=
  { UnitAction.sig with POp := Unit, psrc := fun _ => .unit, ptrg := fun _ => .sum .unit .unit }

abbrev Exit : sig.LTy := .arr .unit

/-- One real action per iteration. There is no exit from the loop. -/
def round {Γ : Ctx sig} : LTm sig Γ (.prod Exit Exit) (.lab Exit) :=
  .lam (.op .tick .unit (.app (.snd .stoup) .unit))

def active {Γ : Ctx sig} : Reg sig Γ Exit := .app (.fix .stoup round) .unit

def silent {Γ : Ctx sig} : Reg sig Γ Exit := Flow.repeat.term

/-- Left exits, right enters the indicated loop. -/
def tested {Γ : Ctx sig} (loop : Reg sig (.unit :: Γ) Exit) : Reg sig Γ Exit :=
  .case (.pop () .unit) (.app .stoup .unit) loop

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] (I : Model N sig W)

/-- No constraint on the resulting states, step multiplicity or privacy. -/
def Enabled (w : W) : Prop :=
  ∃ O, I.mach.step ⟨.tick, .unit⟩ w = some O ∧ O.Nonempty

/-- The real action as a node of the port’s extended machine. -/
abbrev call : I.sig.Act := ⟨.inl .tick, PUnit.unit⟩

/-- A transition invariant of the action. It requires progress and
closure under *all* outcomes. No flowchart occurs in this condition. -/
def Stable (R : W → Prop) : Prop :=
  ∀ w, R w → ∃ O, I.mach.step ⟨.tick, .unit⟩ w = some O ∧ O.Nonempty ∧
    ∀ B w', Res.mk B (PUnit.unit, w') ∈ O → R w'

/-- Framed entry into a stable set. Closing under permutations lets
this common schema work even for non-equivariant machines. -/
def ready (Γ : Ctx sig) : Assn I Γ where
  sat _ := {h | ∀ (π : FinPerm N) g w, SepAlg.Join (π • h) g w → ∃ R, Stable I R ∧ R w}
  smul_mem := fun π _ _ h σ g w hj => h (σ * π) g w (by rwa [mul_smul])

/-- Include every interpretation, even partial instructions. Use the
same transition-invariant schema at each interpretation. -/
def partialLanguage : Language (id : Interpretation sig → _) where
  Pre _ := Unit
  Post _ _ := Unit
  pre i Γ _ := ready i.model Γ
  post i Γ l _ := Pointers.unrestricted i.model Γ l

/-- All interpretations with an everywhere enabled unit instruction.
No instruction specification or equality of programs is required. -/
structure World extends Interpretation sig where
  enabled : ∀ w, Enabled model w

def language : Language World.toInterpretation where
  Pre _ := Unit
  Post _ _ := Unit
  pre _ _ _ := .top
  post w Γ l _ := Pointers.unrestricted w.model Γ l

/-- A common specification with no postcondition on owned state,
and no region axioms. Every model validating it has an enabled step. -/
def specs : Specs I where
  sp _ :=
    { G := .unit
      pre := fun _ _ => Set.univ
      post := fun _ _ _ => Set.univ
      pre_smul := fun _ _ _ _ _ => trivial
      post_smul := fun _ _ _ _ _ _ => trivial }
  fresh _ := False
  ax := fun _ _ _ _ => False

/-- A bit with addition modulo two as separation. -/
structure Cell where
  bit : Bool
deriving DecidableEq

def Cell.flip (w : Cell) : Cell := ⟨!w.bit⟩

instance : NomSepAlg ℕ Cell where
  toNominal := Nominal.discrete ℕ Cell
  emp := ⟨false⟩
  Join h g w := xor h.bit g.bit = w.bit
  join_emp _ := Bool.xor_false _
  join_comm := by intros; rwa [Bool.xor_comm]
  join_assoc := by
    intro a b c ab abc h k
    exact ⟨⟨xor b.bit c.bit⟩, rfl, by rw [← Bool.xor_assoc, h, k]⟩
  join_func := by rintro _ _ ⟨a⟩ ⟨b⟩ h k; exact congrArg Cell.mk (h.symm.trans k)
  join_cancel := by
    rintro ⟨a⟩ ⟨b⟩ ⟨g⟩ _ h k
    cases g <;> simp_all
  join_smul := fun _ _ _ _ h => h

abbrev base : sig.Base → Type := fun _ => ℕ

/-- Both seed values of the bit give a changing transition. -/
noncomputable def machine : Machine ℕ (actSigOf sig base) Cell where
  step
    | ⟨.tick, _⟩, w => some {Res.mk ∅ (PUnit.unit, w.flip)}
    | ⟨.choose, _⟩, w => some {Res.mk ∅ (.inl .unit, w), Res.mk ∅ (.inr .unit, w)}

/-- Base values are names and locations denote names identically. No
names are used by these programs. -/
noncomputable abbrev model : Model ℕ sig Cell where
  base := base
  pop := fun _ _ => .inr .unit
  pop_smul := fun _ _ _ => rfl
  mach := machine
  sched :=
    { ch := ⟨.choose, .unit⟩
      l := .inl .unit
      r := .inr .unit
      ne := Sum.inl_ne_inr
      fix_ch := fun _ => rfl
      fix_res := fun _ b => by cases b <;> rfl
      step_eq := fun _ => rfl }
  loc := .loc
  ofName := id
  ofName_smul := fun _ _ => rfl

noncomputable def changing : World where
  toInterpretation := ⟨ℕ, Cell, model⟩
  enabled _ := ⟨_, rfl, Set.singleton_nonempty _⟩

end Silmaril.SSA.AssertionFlowcharts.ActiveLoop
