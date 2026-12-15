module

public import Silmaril.SSA.IndexedKrishnaswami.Lex
public import Silmaril.SSA.IndexedKrishnaswami.Substitution

/-! # Capture-avoiding substitution under lexical SSA blocks -/

@[expose] public section

namespace SSA.Indexed

variable {S : Sig} {d : Dialect} {Γ Ξ L : Ctx S}

/-- Each recursive block binds one parameter. Value substitution leaves
the declared labels and each switch's arity and spelling unchanged. -/
def Region.subst {Γ Ξ L : Ctx S} (σ : Subst Γ Ξ) : Region d S Γ L → Region d S Ξ L
  | .br x v => .br x (v.subst σ)
  | .let_ v t => .let_ (v.subst σ) (t.subst σ.lift)
  | .letpair v t => .letpair (v.subst σ) (t.subst σ.lift.lift)
  | .wh N t W => .wh N (t.subst σ) (fun _ i => (W i).subst σ.lift)
  | .cases f A v k => .cases f A (v.subst σ) (fun i => (k i).subst σ.lift)

end SSA.Indexed
