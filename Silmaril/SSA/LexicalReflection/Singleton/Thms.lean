module

public import Silmaril.SSA.LexicalReflection.Preservation.Thms
import Silmaril.Proofs.SSA.LexicalReflection.Singleton

/-! Direct decoding of a singleton lexical group. -/

public section

namespace SSA.LexicalReflection

open Rgn LexEquations

variable {S : Sig} {Γ K L : Ctx S} {A B : S.Ty}

/-- Present a single recursive block at its argument arrow. -/
theorem tr_singleton (r : Rgn S Γ (A :: L)) (W : Blocks S Γ L [A]) :
    LEqv (.wh [A] r W : Rgn S Γ L).tr
      (.slet (.pair .stoup (.fix .stoup (.lam (W .z).tr))) r.tr) :=
  Proofs.tr_singleton r W

/-- Decode the entry tag first. A local jump starts a single loop
on the bare parameter type. An external jump returns immediately. -/
theorem D_singleton (r : Rgn S Γ (A :: L)) (W : Blocks S Γ L [A]) :
    SSA.Eqv (.wh [A] r W : Rgn S Γ L).tr.D
      (.case r.tr.D (.var .z) (.iter (.var .z) (W .z).tr.D.wk₁)) :=
  Proofs.D_singleton r W

end SSA.LexicalReflection
