module

public import Silmaril.Logic.HOL4.FromLem.Mapping.Thms
public import Silmaril.Logic.Lem.Elaboration.Thms

@[expose] public section

namespace Silmaril.Logic.HOL4.FromLem.Mapping

open Lem Elaboration

variable {w v : World}

/-- Transport a canonical identity through a linker extension. -/
def move (e : Extension w v) (ids : Identities w) (s : Core.Scheme) (c : w.frag.Const s) :
    Option {k : Key // v.lookup k = some ⟨s, e.hom s c⟩} :=
  e.moveKey ids s c

/-- Use the linker's canonical identity history, including its handling
of primitive slots without an inverse name map. -/
def track {w v : World} (e : Extension w v) : Identities w → Identities v :=
  e.trackKeys

variable {O : TypeOps} {inputs : List Surface.File} (p : Plan) (B : Library O) (S : HOL4.Signature O)

/-- Initial primitive slots without a public key are deliberately
unavailable. This check fails only when an unavailable slot is used. -/
def checkClaim {reg start} (d : Build .hol reg start inputs) (c : Claim d.world) :
    Option (Annotated p B S c.term) :=
  annotate (lookup p d.world B S (track d.files.extension (fun _ _ => none))) c.term

private theorem claim_eval {T : Core.TypeModel} (M : @Core.Model T w.frag)
    (c : Claim w) (u : Annotated p B S c.term) (N : Model S)
    (std : Standard B N.families) (ok : Compatible M N Fin.elim0 u) :
    ((closed (link p w B S) u.val).subst Fin.elim0).closed N = c.term.value M Fin.elim0 := by
  have h := eq_of_heq (value M N Fin.elim0 u std ok)
  have e : params N.families Fin.elim0 = Fin.elim0 := funext fun i => i.elim0
  exact h.trans (congrArg (c.term.value M) e)

/-- The certificate identifies the same term as the linker. Satisfaction
under this interpretation needs only the actual instances in the claim. -/
theorem claim_value {T : Core.TypeModel} (c : Claim w) (u : Annotated p B S c.term)
    (N : Model S) (std : Standard B N.families)
    (ok : Compatible (@w.model T) N Fin.elim0 u) :
    ((closed (link p w B S) u.val).subst Fin.elim0).closed N = @Claim.value _ T c :=
  claim_eval p B S (@w.model T) c u N std ok

/-- File adapters interpret primitives in the designated runtime. Their
abstract model on arbitrary carriers can assign different values. -/
theorem claim_run (c : Claim w) (u : Annotated p B S c.term) (N : Model S)
    (std : @Standard O w.types B N.families) (ok : Compatible w.runtime N Fin.elim0 u) :
    ((closed (link p w B S) u.val).subst Fin.elim0).closed N = c.run :=
  claim_eval p B S w.runtime c u N std ok

end Silmaril.Logic.HOL4.FromLem.Mapping
