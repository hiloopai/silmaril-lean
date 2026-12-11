module

public import Silmaril.Logic.Lem.Directives.Family.Priority.Defs

/-! # From declaration-ordered callbacks to source-ordered rows -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Family.Priority.Winner
open Core Elaboration Pattern

variable {ns names ty t z pats} {col : Column ns names ty pats}
  {hist : List (CrossTarget.Scheduled.Site z)} (a : Winner col t hist)
  {n : Nat} (σ : Fin a.checked.params.length → Ty n) {r : Ty n} {l : Locals n}

abbrev layout := a.checked.atTypes σ

variable {path} (has : a.checked.casePath = some path)
  (u : Term z.frag l.ctx (a.layout σ).carrier)
  (bs : ∀ i, Term z.frag l.ctx ((a.layout σ).branch r i))
  (alt : Layout.Default a.checked.exhaustive (Term z.frag l.ctx r))

def call : Term z.frag l.ctx r :=
  (a.layout σ).call ((a.checked.elim σ has r).map a.site.through.hom) u bs alt

variable {D : TypeModel} {O : @Observations D} {M : Model z.frag}

/-- Verify callbacks on constructor inputs and the default off their
union against the *first* original matching row, including its bindings.
Neither obligation refers to the selected eliminator or the lowered call. -/
def Branches (cs : List (Clause M l (a.layout σ).carrier r)) : Prop :=
  ∀ δ ρ,
    let make := a.checked.make σ (M.reduct a.site.through.hom) δ
    (∀ p, ∃ i, First δ ρ (make p) cs i ((a.layout σ).applyBranch δ (fun j => (bs j).eval M δ ρ) p)) ∧
    (∀ h x, x ∉ Set.range make → ∃ i, First δ ρ x cs i ((alt h).eval M δ ρ))

end Silmaril.Logic.Lem.Directives.Family.Priority.Winner
