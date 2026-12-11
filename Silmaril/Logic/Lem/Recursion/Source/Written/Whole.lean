module

public import Silmaril.Logic.Lem.Recursion.Source.Written.Contract
import Silmaril.Proofs.Logic.Lem.Recursion.Source.Written.Whole

/-! # Reconstruction at the original recursive job -/

public section
namespace Silmaril.Logic.Lem.Recursion.Source.Written
open Reconstruction
open Elaboration (World Scope Extension)

variable {w v : World} {d : Surface.Decl} {s : Scope} (f : Extension w v)
  {p : Elaboration.Publication} {t : Surface.Target}

theorem installed (src : GroupDeclares t w.frame s d p v.frame) :
    Nonempty (Whole.Installation (GroupContract t) f s d p) :=
  Proofs.installed f src

theorem covered_iff : Whole.Covered (GroupContract t) f s d p ↔ GroupDeclares t w.frame s d p v.frame := by
  constructor
  · rintro ⟨_, ⟨_, _, active, prior, inputs, rows, total, next⟩, _⟩
    exact ⟨_, _, _, ⟨_, _, _⟩, _, prior, rfl, active, rfl, inputs, rows, total, next⟩
  · intro src; obtain ⟨x⟩ := installed f src; exact ⟨x.plan, x.authorized, fun i j => (x.trees i j).typing⟩

/-- The inclusion can be into a union. The result retains the same trees
and interpretations regardless of the other contracts in that union. -/
theorem aligned {C : Whole.Contract} (inc : ∀ q, GroupContract t f s d p q → C f s d p q)
    (std : Standard w.frame) (src : GroupDeclares t w.frame s d p v.frame) :
    ∃ x : Whole.Installation C f s d p, Aligned t x :=
  Proofs.aligned f inc std src

theorem selected {ps} (x : Selected w s t d ps) (on : w.rules.isSome) :
    ∃ u : Whole.Installation (GroupContract t) (.install w x.accepted.primitives on) s d
      {values := x.accepted.header.names}, Aligned t u :=
  aligned _ (fun _ h => h) ⟨w.dataLaw on, w.listsLaw on⟩ (x.declares rfl)

/-- At a script job with several exported members, no single-function
step of the standard recursion policy can be the justification. -/
theorem mutual_job {span ts bs r} (hr : w.rules = some r) (only : Governed r (.value (.recursive ts bs)))
    (multi : 1 < p.values.length) (auth : Authorized w v s (decl span ts bs) p) :
    ∃ x : Whole.Installation (GroupContract r.target) f s (decl span ts bs) p, Aligned r.target x :=
  let on : w.rules.isSome := by simp [hr]
  aligned f (fun _ h => h) ⟨w.dataLaw on, w.listsLaw on⟩ (Proofs.mutual_group hr only multi auth)

end Silmaril.Logic.Lem.Recursion.Source.Written
