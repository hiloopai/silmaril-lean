module

import Silmaril.SSA.BaseS7.Commute.Thms

/-! S7 of Neel Krishnaswami's *ssa-v2*. Instantiate the two written
orders of the rule on the same singleton, allowing any output grade. -/

open SSA SSA.Ref SSA.Std SSA.BaseS7.Commute

local notation "G" => system ℕ
local notation "E" => HeapTypicality.effects ℕ

private def typed (μ : Mode) (r : RTm (model ℕ) [addr] (.arr .unit) .reg) :=
  ∃ ε, Der G E (.reg μ (finish ℕ) r (input ℕ) ε)

/-- The literal §4.7 implication, quantified over actions, arguments, ghosts
and body. Both choices of direction fail already at the fixed input and exit. -/
example (μ : Mode) (reverse : Bool) :
    ¬ (∀ (f g : SEOp) (v : Tm sig .pure [addr] (sig.esrc f)) (u : Tm sig .pure [addr] (sig.esrc g))
        (e : Tm sig .pure [addr] ((G).sp f).G) (e' : Tm sig .pure [addr] ((G).sp g).G)
        (r : RTm (model ℕ) [sig.etrg g, sig.etrg f, addr] (.arr .unit) .reg),
      (input ℕ).Entails (((((G).sp f).preAt v e).star (((G).sp g).preAt u e')).star .top) →
      let lhs := typed μ (.op f v (.op g u.wk r))
      let rhs := typed μ (.op g u (.op f v.wk (r.ren Ren.swap)))
      if reverse then rhs → lhs else lhs → rhs) := by
  intro transfer
  obtain ⟨d, fails⟩ := independent (N := ℕ) μ
  cases reverse
  · exact fails (transfer .alloc .ch (numT 0) .unit .unit (.inl (.var .z)) (tail ℕ bit addr)
      separate.1 ⟨_, d⟩)
  · exact fails (transfer .ch .alloc .unit (numT 0) (.inl (.var .z)) .unit (tail ℕ addr bit)
      separate.2 ⟨_, d⟩)

example : Heap.single 7 (.num 0) ∈ (input ℕ).sat ((), 7) := inhabited_input 7

example : AgreeReg (allocateFirst ℕ) (chooseFirst ℕ) (input ℕ) ∧
    ¬ typed .part (chooseFirst ℕ) :=
  ⟨equal.2.2, (independent .part).2⟩

example : Der (specs ℕ) E (.reg .tot (finish ℕ) (chooseFirst ℕ) (input ℕ) (actFx .ch)) ∧
    ¬ Der (contracts ℕ) E (.reg .tot (finish ℕ) (chooseFirst ℕ) (input ℕ) (actFx .ch)) :=
  ⟨original, (any_equations (specs ℕ)).2 E .tot _ _⟩
