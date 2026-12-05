module

public import Silmaril.Cerberus.Bmc.LoadedValues.Defs
import Silmaril.Cerberus.Bmc.BaseWitness.Thms
import Silmaril.Cerberus.Bmc.Cat.Closure.Thms

public section

namespace Silmaril.Proofs.Cerberus.Bmc.LoadedValues

open Silmaril.Cerberus.Bmc
open Silmaril.Cerberus.Bmc.LoadedValues Silmaril.Cerberus.Bmc.BaseWitness
open Silmaril.Cerberus.Bmc.Cat

variable {n : Nat} {τ : Type} [DecidableEq τ]

private theorem facts_allows_iff (d : Snapshot n τ) (r s : Fin n)
    (rd : Read τ) (wr : Write τ) (ix : Scalar τ)
    (hr : d.read r = some rd) (hw : d.write s = some wr)
    (hi : wr.indexed (d.diff r s) = some ix) :
    d.facts.Allows r s ↔ LoadedValues.Allows rd wr ix := by
  simp [Snapshot.facts, ValueFacts.Allows, LoadedValues.Allows, Snapshot.indexed, hr, hw, hi]

omit [DecidableEq τ] in
private theorem resolve (d : Snapshot n τ) (kind : Fin n → Kind) (r s : Fin n)
    (cov : d.covers kind = true) (hr : (kind r).isRead = true) (hs : (kind s).isWrite = true) :
    ∃ rd wr ix, d.read r = some rd ∧ d.write s = some wr ∧
      wr.indexed (d.diff r s) = some ix := by
  simp [Snapshot.covers] at cov
  obtain ⟨⟨reads, writes⟩, pairs⟩ := cov
  have rd := reads r
  have wr := writes s
  have ix := pairs r s
  cases er : d.read r <;> cases ew : d.write s <;>
    simp_all [Snapshot.indexed, Option.isSome_iff_exists]

theorem checkRead_iff (d : Snapshot n τ) (w : Witness n) (active : Fin n → Bool) (r : Fin n)
    (h : build d w.kind = some w.value) :
    w.checkRead active r = true ↔ ReadFrom d w active r := by
  have cov : d.covers w.kind = true := by
    unfold build at h
    split at h <;> simp_all
  have hf : w.value = d.facts := by simpa [build, cov, eq_comm] using h
  rw [BaseWitness.checkRead_iff]
  unfold ReadFrom
  apply forall_congr'
  intro hr
  dsimp
  let s := w.rfInv r
  change ((w.kind s).isWrite = true ∧ _) ↔ ((w.kind s).isWrite = true ∧ _)
  by_cases hs : (w.kind s).isWrite = true
  · obtain ⟨rd, wr, ix, er, ew, ei⟩ := resolve d w.kind r s cov hr.1 hs
    have hv := facts_allows_iff d r s rd wr ix er ew ei
    dsimp [s] at ew ei hv
    simp [hf, er, ew, ei, hv]
  · simp [hs]

theorem buildCandidate_checkRead_iff (d : Snapshot n τ) (c out : ConcreteRC11.Candidate n)
    (h : buildCandidate d c = some out) (active : Fin n → Bool) (r : Fin n) :
    out.witness.checkRead active r = true ↔ ReadFrom d out.witness active r := by
  unfold buildCandidate at h
  cases hf : build d c.witness.kind with
  | none => simp [hf] at h
  | some f =>
    simp [hf] at h
    subst out
    exact checkRead_iff d _ active r hf

end Silmaril.Proofs.Cerberus.Bmc.LoadedValues
