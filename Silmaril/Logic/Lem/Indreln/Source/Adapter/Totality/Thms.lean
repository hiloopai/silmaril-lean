module

public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Totality.Defs
import Silmaril.Proofs.Logic.Lem.Indreln.Source.Adapter.Totality

/-! # The checked Boolean assignments cover all calls of a monomorphic function -/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln.Source.Adapter.Totality

open Core Generation

variable {E : Environment} {w : Elaboration.World} {s : Elaboration.Scope}
  {rs : List Surface.Relation} {rules : List Surface.Rule} {T : TypeModel}
  (b : Linked E w s rs rules) (M : Model w.frag) (δ : TyEnv b.ps.length) (eqs : EqualArgs T b.sig δ)
  (level : Fin rs.length → Nat) (hm : ModesReady b) (hp : Checked b M level δ eqs)

include hm hp in
theorem mode_total (i : Fin rs.length) (j : Functions rs i) (xs : (b.mode i j).Tuple T δ true) :
    ∃ v, (b.mode i j).execute M eqs b.block (level i + 1) xs = .ok v :=
  Proofs.mode_total b M δ eqs level hm hp i j xs

end Silmaril.Logic.Lem.Indreln.Source.Adapter.Totality
