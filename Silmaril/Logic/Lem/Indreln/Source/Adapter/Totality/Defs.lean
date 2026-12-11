module

public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Generated.Defs
public import Silmaril.Logic.Lem.Indreln.Generation.Finite.Thms

/-! # A finite totality check for modes on Boolean inputs -/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln.Source.Adapter.Totality

open Core Generation

variable {T : TypeModel} {n k m : Nat} {F : Fragment} {σ : Signature n m}
  {δ : TyEnv n} {i : Fin m}

/-- At most 256 input assignments. A pure result additionally needs
a singleton answer and a group with one rule per member. -/
def gate (mode : Mode (σ i).arity) (M : Model F) (eqs : EqualArgs T σ δ)
    (B : Block F σ) (fuel : Nat) : Bool :=
  let ts := Positions.types mode true
  if h : (Positions.order mode true).length ≤ 8 ∧ ∀ j, ts j = .bool then
    (Finite.boolEnvs ts h.2).all fun xs =>
      let ys := Positions.expand mode true xs
      (mode.answers M eqs B fuel ys).toOption.any fun rows =>
        decide (mode.choice = .pure → rows.length = 1 ∧ (B.rules.map (fun r => r.head.rel)).Nodup)
  else false

variable {E : Environment} {w : Elaboration.World} {s : Elaboration.Scope}
  {rs : List Surface.Relation} {rules : List Surface.Rule}
  (b : Linked E w s rs rules) (M : Model w.frag) (level : Fin rs.length → Nat)

/-- The static certificate must justify the evaluator chosen by this mode. -/
def Static (i : Fin rs.length) (j : Functions rs i) : Prop :=
  if (b.mode i j).Covered b.block then Ordered b.block level
  else Schedule.bounded b.block (level i + 1) i (b.mode i j).input = true

instance (i : Fin rs.length) (j : Functions rs i) : Decidable (Static b level i j) := by
  unfold Static; infer_instance

def Checked (δ : TyEnv b.ps.length) (eqs : EqualArgs T b.sig δ) : Prop :=
  ∀ i j, ((b.mode i j).choice = .pure ∨ ¬Static b level i j) →
    gate (b.mode i j) M eqs b.block (level i + 1) = true

instance (δ : TyEnv b.ps.length) (eqs : EqualArgs T b.sig δ) :
    Decidable (Checked b M level δ eqs) := by unfold Checked Functions; infer_instance

def verify (eqs : ∀ δ, EqualArgs T b.sig δ) :
    Option (PLift (∀ δ, Checked b M level δ (eqs δ))) :=
  if h : b.ps.length = 0 then
    let δ₀ : TyEnv b.ps.length := fun i => (i.cast h).elim0
    if ok : Checked b M level δ₀ (eqs δ₀) then
      some ⟨fun δ => (show δ₀ = δ from funext fun i => (i.cast h).elim0) ▸ ok⟩
    else none
  else if no : ∀ i : Fin rs.length, (rs.get i).functions.length = 0 then
    some ⟨fun _ i j => (j.cast (no i)).elim0⟩
  else none

end Silmaril.Logic.Lem.Indreln.Source.Adapter.Totality
