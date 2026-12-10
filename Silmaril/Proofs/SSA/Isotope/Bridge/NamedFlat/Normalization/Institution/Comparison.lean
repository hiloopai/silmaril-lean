module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Normalization.Institution.Defs
import Silmaril.SSA.Isotope.LambdaSSA.Semantics.Erasure.InstructionMap.Thms

/-! # Agreement and relabelling on the open normalization image -/

public section

namespace Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Normalization.Institution

open CategoryTheory Silmaril.Isotope Silmaril.Isotope.Bridge.NamedFlat
open Silmaril.Isotope.Bridge.NamedFlat.Normalization
open Silmaril.Isotope.Bridge.NamedFlat.Normalization.Institution
open Silmaril.SSA.LambdaRTL (CFG)
open Silmaril.Elgot (Iterate LawfulElgotMonad)
open LambdaSSA.Semantics
open Interaction.Typed (AtomValues typeModel)
open Interaction.Typed.Ordered

universe u v
variable {κ V K : Type (u + 1)} [DecidableEq V] [DecidableEq K] [AtomValues κ] {I : Entry.Interface κ V K}
  {P Q : FlatInstitution.Signature.{u, v} κ}
  {m : Type (u + 1) → Type (u + 1)} [Monad m] [Iterate m] [LawfulMonad m] [LawfulElgotMonad m]
  (zero : Failure m)
attribute [local instance] typeModel

theorem rtl_named (a : Entry.RTL P I) : rtlTransfer zero a = namedTransfer zero a.versioned := by
  funext M ρ
  let xs := toRecord I.context ρ
  let store := Entry.store I.version.names I.context xs
  have eq : (fun r => store (r, 0)) = Entry.store I.names I.context xs :=
    funext (Entry.store_version_zero I.names I.context xs)
  change rtlRun zero M.raw a.source I.exits _ = ssaRun zero M.raw a.versioned.source I.exits store
  rw [a.compiled, ← version_eq, eq]

private theorem admitted (a : Entry.RTL P I) (M : Normalization.Institution.Model m P) (ρ : Input I)
    (count : Nat) (len : (CFG.Cyclic.Versioning.compile a.source).blocks.length = count)
    (code : LambdaSSA.FiniteCFG P.Instr count I.exits.length I.slots)
    (ok : elaborateAt (CFG.Cyclic.Versioning.compile a.source) I.exits I.version.names count len = some code) :
    rtlTransfer zero a M ρ = Erasure.region zero.bad zero.bad M.raw
      (Entry.inputEnv I.context (toRecord I.context ρ)) code.erase := by
  subst count
  rw [elaborateAt_eq] at ok
  exact compile_erased zero M.raw ok fun i =>
    (Entry.store_at I.names I.distinct I.context (toRecord I.context ρ) i).symm

theorem rtl_positional (a : Entry.RTL P I) :
    rtlTransfer zero a = positionalDen (I := I) (normalize a).val := by
  funext M ρ
  rw [positionalDen, denoteAt_eq zero M.compatible _ (record_encodes I.context ρ)]
  obtain ⟨g, ⟨s, table, len, ok⟩, compiled⟩ := a
  change s = CFG.Cyclic.Versioning.compile g at compiled
  subst s
  exact admitted zero _ M ρ _ len table.code ok

omit [DecidableEq V] [DecidableEq K] in
include zero in
theorem positional_map (f : P ⟶ Q) (t : EntryInstitution.Table P I.context I.external) :
    positionalDen (I := I) (m := m) (t.map f) = rename f (positionalDen (I := I) t) := by
  funext M ρ
  unfold rename positionalDen
  rw [denoteAt_eq zero M.compatible _ (record_encodes I.context ρ),
    denoteAt_eq zero (reduct f M).compatible _ (record_encodes I.context ρ)]
  change Erasure.region _ _ _ _ (t.code.mapInstr f.toSignatureMap.instr).erase = _
  rw [LambdaSSA.FiniteCFG.erase_mapInstr, Erasure.region_mapInstr]
  rfl

end Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Normalization.Institution
