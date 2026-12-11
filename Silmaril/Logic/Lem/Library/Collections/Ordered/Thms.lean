module

public import Silmaril.Logic.Lem.Standard.Thms
public import Silmaril.Logic.Lem.Library.Collections.Client.Defs
public import Silmaril.Logic.Lem.Library.Collections.Ordered.Defs
import Silmaril.Proofs.Logic.Lem.Library.Collections.Ordered.Imports

/-! # Exact effect and recovery of the optional HOL4 import -/

public section
namespace Silmaril.Logic.Lem.Library.Collections.Ordered
open Core Elaboration

variable (p : Standard.Prepared .hol) (arb : Arbitrary)

theorem unchanged {o : Op} (ne : o ≠ .ordered) : supply p arb o = p.collections o :=
  Proofs.unchanged p arb ne

theorem preserves {o : Op} {f} (found : p.collections o = some f) : supply p arb o = some f :=
  Supply.supplement_preserves _ _ found

theorem ordered : supply p arb .ordered = some (value p.carriers arb) :=
  Proofs.ordered p arb

variable {inputs} (b : DevelopmentWith (policy p arb) p.types inputs) {s l x ascii ty}

theorem installed {o : Op}
    (job : Job.install s ⟨l, .spec x ascii ty⟩ o.publication ∈ b.files.jobs)
    (key : s.key x.val = o.slot.key) :
    ∃ cs f, Origin .hol s cs o (.spec x ascii ty) ∧
      supply p arb o = some f ∧ Realized o f b.world.frame :=
  Proofs.installed p arb b job key

theorem imported
    (has : b.files.jobs.any (Client.installs .ordered)) :
    Realized .ordered (value p.carriers arb) b.world.frame :=
  Proofs.imported p arb b has

/-- Quantify over the actual target interpretation at the entire
function type. Agreement for all operands is equivalent to agreement
of the selected arbitrary elements at that instance. -/
theorem agrees_iff {path} (u : Shallow.Value b path Op.ordered.profile.lower)
    (yes : Realized .ordered (value p.carriers arb) b.world.frame)
    (key : u.key = Op.ordered.slot.key) (δ : TyEnv 1) (target : FunctionAt (δ 0)) :
    (∀ cmp s, u.apply δ cmp ((p.carriers.pred δ (.param 0)).symm s) = target cmp s) ↔ arb (δ 0) = target := by
  have eq : u.apply δ = value p.carriers arb δ := yes.shallow u key δ (fun i => i.elim0)
  simp only [eq, value, Equiv.apply_symm_apply, funext_iff]
  rfl

end Silmaril.Logic.Lem.Library.Collections.Ordered
