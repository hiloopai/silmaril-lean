module

public import Silmaril.Logic.Lem.Recursion.Unfold.Written.Contract
public import Silmaril.Logic.Lem.Library.Collections.Ordered.Defs
import Silmaril.Proofs.Logic.Lem.Recursion.Unfold.Written.Install

/-! # Local inversion in the presence of the opt-in guarded rule -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Unfold.Written
open Elaboration Reconstruction Library.Lists
open Recursion.Source.Written (decl)
variable {w v : World} {s : Scope} {span : Surface.Span} {ts : Surface.Targets}
  {t : Surface.Target} {b : Source.Binding} {pub : Publication}

theorem installed (e : Extension w v)
    (h : (Unfoldr.rules t).declaration w.frame s (decl span ts [b]) pub v.frame) :
    ∃ x : Whole.Installation (Contract t) e s (decl span ts [b]) pub, Aligned t x :=
  Proofs.installed e h

/-- Restrict both kinds of recursive installations. Plain declarations
may use the guarded rule. Steps with operands must use Standard. -/
def Governed (r : Elaboration.Rules) : Prop :=
  (∀ w s span ts bs p v, r.declaration w s (decl span ts bs) p v →
    (Unfoldr.rules r.target).declaration w s (decl span ts bs) p v ∨
      (Source.policy r.target).declaration w s (decl span ts bs) p v) ∧
  (∀ w s span ts bs p v cs, r.declarationStep w s (decl span ts bs) p v cs →
    Source.Step r.target w s (decl span ts bs) p v cs)

theorem guarded_policy (r : Elaboration.Rules) (g : ∀ ts bs, Source.Governed r (.value (.recursive ts bs))) :
    Governed ((Unfoldr.rules r.target).union r rfl) :=
  ⟨fun _ _ _ ts bs _ _ h => h.imp_right ((g ts bs).1 _ _ _ _ _),
   fun _ _ _ ts bs _ _ _ h => h.elim False.elim ((g ts bs).2 _ _ _ _ _ _)⟩

theorem standard_policy (p : Lem.Standard.Prepared t) : Governed ((Unfoldr.rules t).union p.rules rfl) :=
  guarded_policy p.rules p.governsRecursion

end Silmaril.Logic.Lem.Recursion.Unfold.Written
