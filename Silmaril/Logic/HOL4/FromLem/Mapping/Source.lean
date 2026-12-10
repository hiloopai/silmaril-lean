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
  (ids s c).map fun ⟨k, h⟩ => ⟨k, e.lookup h⟩

/-- Inspect the linker's actual addition history. Distinct canonical
identities remain separate even after shadowing, opening and re-export. -/
def track {w v : World} : Extension w v → Identities w → Identities v
  | .id _, ids => ids
  | .comp f g, ids => track g (track f ids)
  | .add w k s t fresh, ids =>
      fun
      | _, .inl c => move (.add w k s t fresh) ids _ c
      | _, .inr .fresh => some ⟨k, by simp [World.extend]⟩

variable {O : TypeOps} {inputs : List Surface.File} (p : Plan) (B : Library O) (S : HOL4.Signature O)

/-- Initial primitive slots without a public key are deliberately
unavailable. This check fails only when an unavailable slot is used. -/
def checkClaim (d : Development .hol inputs) (c : Claim d.world) : Option (Annotated p B S c.term) :=
  annotate (lookup p d.world B S (track d.files.extension (fun _ _ => none))) c.term

/-- The certificate identifies the same term as the linker. Satisfaction
under this interpretation needs only the actual instances in the claim. -/
theorem claim_value {T : Core.TypeModel} (c : Claim w) (u : Annotated p B S c.term)
    (N : Model S) (std : Standard B N.families)
    (ok : Compatible (@w.model T) N Fin.elim0 u) :
    ((closed (link p w B S) u.val).subst Fin.elim0).closed N = @Claim.value _ T c := by
  have h := eq_of_heq (value (@w.model T) N Fin.elim0 u std ok)
  have e : params N.families Fin.elim0 = Fin.elim0 := funext fun i => i.elim0
  exact h.trans (congrArg (c.term.value (@w.model T)) e)

end Silmaril.Logic.HOL4.FromLem.Mapping
