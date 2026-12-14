module

public import Silmaril.Calculi.Forth.Institution.Languages.Thms

public section

namespace Silmaril.Calculi.Forth.Variants.Maps.Proofs

open Institution

theorem literals {X : Alphabet} (M : Model X Presentation.sig) (x y : X.Atom) :
    M.Sat legacy (.eq [.lit x] [.lit y]) ↔ M.names.atom x = M.names.atom y := by
  constructor
  · intro he
    change M.behavior legacy [.lit x] = M.behavior legacy [.lit y] at he
    have hx : ([], .ok [M.names.atom x]) ∈ M.behavior legacy [.lit x] :=
      run_sound (n := 2) rfl
    rw [he] at hx
    have hy : Eval M.target.machine ⟨[.lit (M.names.atom y)], [], []⟩ (.ok [M.names.atom y]) :=
      run_sound (n := 2) rfl
    exact List.cons.inj (Except.ok.inj (Eval.deterministic hx hy)) |>.1
  · intro eq
    change legacy.behavior M.target [.lit (M.names.atom x)] =
      legacy.behavior M.target [.lit (M.names.atom y)]
    rw [eq]

end Silmaril.Calculi.Forth.Variants.Maps.Proofs
