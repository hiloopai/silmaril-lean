module

public import Silmaril.SSA.SSAClosurePaths.Progress.Defs
public import Silmaril.SSA.SSAClosurePaths.Infinite.Defs

/-! # Direct CPS evaluation with ordered primitive responses -/

@[expose] public section

namespace SSA.Closure.Paths.Source

variable {M : Schema} (I : Runtime M) {R : M.T}

/-- Unscheduled source evaluation. Only user effects contribute letters.
A case directly evaluates its selected arm. -/
def observed : {Γ : Ctx M.sig} → Body M R Γ → I.ctx Γ → List (Event I) → Outcome I R → Prop
  | _, .ret v, γ, es, z => es = [] ∧ z = .inl (I.model.interpP v.tm γ)
  | _, .call f a, γ, es, z =>
    es = [] ∧ z = .inr (resume (I.model.interpP f.tm γ) (I.model.interpP a.tm γ))
  | _, .abort v, γ, _, _ => (I.model.interpP v.tm γ).elim
  | _, .label i ρ b, γ, es, z => observed b (γ, I.close i ρ γ) es z
  | _, .let_ v b, γ, es, z => observed b (γ, I.model.interpP v.tm γ) es z
  | _, .pop p v b, γ, es, z => observed b (γ, I.pureOp p (I.model.interpP v.tm γ)) es z
  | _, .eop f v b, γ, es, z =>
    ∃ y : Reply I ⟨f, I.model.interpP v.tm γ⟩, ∃ rest,
      es = ⟨⟨f, I.model.interpP v.tm γ⟩, y⟩ :: rest ∧ observed b (γ, y.val) rest z
  | _, .letpair v b, γ, es, z =>
    let ab := I.model.interpP v.tm γ
    observed b ((γ, ab.1), ab.2) es z
  | _, .case v l r, γ, es, z =>
    Sum.elim (fun a => observed l (γ, a) es z) (fun b => observed r (γ, b) es z)
      (I.model.interpP v.tm γ)

variable {Γ : Ctx M.sig} (P : Program M Γ R) (γ : I.ctx Γ)

/-- One execution at main or the code named by a closure. -/
def observedAt : Option (Call M I.ground) → List (Event I) → Outcome I R → Prop
  | none => observed I P.main γ
  | some (.enter i e a) => observed I (P.block i) (I.locals _ e, a)

/-- An infinite CPS path with the exact calls and the user log of each activation. -/
def Calls (x : Nat → Option (Call M I.ground)) (es : Nat → List (Event I)) :=
  x 0 = none ∧ ∀ n, ∃ c, x (n+1) = some c ∧ observedAt I P γ (x n) (es n) (.inr c)

/-- Decompose the graph's action tape into nonempty bounded segments.
The final letter of every segment is a graph jump. -/
def Segments (t : Tape I) (x : Nat → Option (Call M I.ground)) (es : Nat → List (Event I)) :=
  ∃ s : Nat → Tape I, s 0 = t ∧ ∀ n, ∃ w,
    (machine I P γ).Step (x n) w (x (n+1)) ∧ w.filterMap id = es n ∧
    2 ≤ w.length + 1 ∧ w.length + 1 ≤ budget P ∧
    s n = Stream'.appendStream' w (Stream'.cons none (s (n+1)))

end SSA.Closure.Paths.Source
