module

import Silmaril.Logic.Lem.Indreln.Positive.Thms
import Silmaril.Logic.Lem.Indreln.Examples.Thms
meta import Lean.Util.CollectAxioms

/-! # Finite mutual induction and a failed monotonicity condition -/

namespace Silmaril.Logic.Lem.Indreln.Positive.Tests
open Core Binders

variable {T : TypeModel}

private theorem parity (i : Fin 2) (x : Nat) :
    let B := Examples.parity
    (fun _ => x) ∈ denotes (Compile.model (@Data.model T)) Fin.elim0 (B.rules.map ofRule)
      (monotone_ofRule Data.model Fin.elim0 B) i ↔ x % 2 = i.val := by
  dsimp only
  rw [denotes_ofRule]
  exact Examples.parity_iff i x

private abbrev sig : Signature 0 1 := fun _ => ⟨1, fun _ => .bool⟩

/-- An unconditional rule producing the row P (P false). The premise
is constant, but growing P from empty to full loses the false row. -/
private def moving : Clause Data.fragment sig :=
  ⟨⟨0, Fin.elim0⟩, .bool true, ⟨0, fun _ => .app (.var (0 : Fin 1)) (.bool false)⟩⟩

private theorem moves (X : Relations T sig Fin.elim0) (b : Bool) :
    (fun _ => b) ∈ consequences Data.model Fin.elim0 [moving] X 0 ↔
    characteristic X 0 false = b := by
  constructor
  · rintro ⟨r, hr, ρ, _, he⟩
    obtain rfl := List.mem_singleton.mp hr
    exact congrArg (fun a : Fact T sig Fin.elim0 => a.2 0) he
  · intro hb
    exact ⟨moving, by simp, fun i => i.elim0, rfl, by rw [← hb]; rfl⟩

private theorem rejects : ¬ Monotone (consequences (@Data.model T) Fin.elim0 [moving]) := by
  intro mono
  have view (X : Relations T sig Fin.elim0) :
      characteristic X 0 false = true ↔ (fun _ => false) ∈ X 0 := by
    change (fun _ => false) ∈ relations (characteristic X) 0 ↔ _
    rw [relations_characteristic]
  have lo := Bool.eq_false_iff.mpr (mt (view ⊥).mp (fun h => h))
  have hi := (view ⊤).mpr True.intro
  have h := mono (show (⊥ : Relations T sig Fin.elim0) ≤ ⊤ from bot_le) 0 ((moves ⊥ false).mpr lo)
  exact Bool.noConfusion (hi.symm.trans ((moves ⊤ false).mp h))

run_elab do
  for name in [``monotone_of, ``isLeast, ``strong_induction, ``model_iff, ``model_rel,
      ``model_ofRule, ``parity, ``rejects] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"

end Silmaril.Logic.Lem.Indreln.Positive.Tests
