module

public import Silmaril.Logic.Smt.DPLLT.Mixed.Example.Defs

public section

namespace Silmaril.Logic.Smt.DPLLT.Mixed.Example.Proofs

open Uflia (SortCode)

theorem name_eq {s : SortCode Empty} (p : Uflia.Term signature s) {j : Nat}
    (h : name p = some j) :
    ∃ symbol : Symbol 0 Fin.elim0 s, p = .app (.uf symbol) (fun i => i.elim0) ∧
      symbol.code = j := by
  cases p with
  | var i => exact i.elim0
  | app op args =>
    change Uflia.Operation signature _ _ _ at op
    cases op with
    | uf symbol =>
      change Symbol _ _ _ at symbol
      cases symbol <;>
        exact ⟨_, congrArg _ (funext fun i => i.elim0), by simpa [name] using h⟩
    | boolean | integer | add | sub | scale | le | lt | eq | not | and | or | ite =>
      simp [name] at h

theorem name_injective {s : SortCode Empty} {p q : Uflia.Term signature s} {j : Nat}
    (hp : name p = some j) (hq : name q = some j) : p = q := by
  obtain ⟨sp, rfl, cp⟩ := name_eq p hp
  obtain ⟨sq, rfl, cq⟩ := name_eq q hq
  cases sp <;> cases sq <;> simp only [Symbol.code] at cp cq <;> first | rfl | omega

theorem sameName_sound {s : SortCode Empty} {p q : Uflia.Term signature s}
    (h : sameName p q = true) : p = q := by
  unfold sameName at h
  split at h
  · rename_i i j hp hq
    exact name_injective hp ((beq_iff_eq.mp h) ▸ hq)
  · exact absurd h Bool.false_ne_true

theorem symbol_same_sound {n inputs output n' inputs' output'}
    {f : Symbol n inputs output} {g : Symbol n' inputs' output'}
    (h : (f.code == g.code) = true) : n = n' ∧ inputs ≍ inputs' ∧ output = output' ∧ f ≍ g := by
  cases f <;> cases g <;> simp [Symbol.code] at h ⊢

end Silmaril.Logic.Smt.DPLLT.Mixed.Example.Proofs
