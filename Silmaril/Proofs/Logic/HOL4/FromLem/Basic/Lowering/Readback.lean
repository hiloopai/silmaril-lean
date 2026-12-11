module

public import Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Readback.Linked

public section
namespace Silmaril.Proofs.Logic.HOL4.FromLem.Basic.Lowering.Readback

open Silmaril.Logic Lem HOL4 HOL4.FromLem HOL4.FromLem.Basic
open HOL4.FromLem.Basic.Lowering HOL4.FromLem.Basic.Lowering.Readback
open Lem.Standard.VerifiedTargets.Emitted (Fields)

variable {ss : Elaboration.Sources} {d : Lem.Standard.Linked .hol ss}
  {O : TypeOps} {L : Library O} (u : Wrapper d)

attribute [local irreducible] Readback.checked Readback.batch

theorem native_value (K : KernelModel O)
    (adm : ∀ p ∈ theory L, (kernelRoom O).Sat (.mk K) p) (call v : Bool) :
    (native L call v).closed (K.restrict _) = v := by
  let _ := K.families.toHOL
  let _ := K.terms
  let ν := HOL.defaultFreeEnv (Sig := Symbol O)
  let q := Lem.Standard.fullPredicates
  have h : HOL.Eval HOL.emptyBound ν HOL.emptyBoundEnv (checked q L call v).native.lower.tm .boolTy v := by
    cases call
    · simpa only [run_value] using observe_kernel q L K ν v (adm _ (.inl rfl))
    · simpa only [run_value] using client_kernel q L K ν v (adm _ (.inr (.inr rfl))) (adm _ (.inr (.inl rfl)))
  have eq := ((checked q L call v).native.eval_lower_iff K ν _ _).1 h
  cases call
  · rwa [observed] at eq
  · rwa [client] at eq

include u in
theorem witness (sep : L.Separated) :
    ∃ K : KernelModel O, (∀ p ∈ theory L, (kernelRoom O).Sat (.mk K) p) ∧
      ∀ {k} (q : Shallow.NamedClaim d.development k) rs xs
        (r : ReadClaim Client.plan L (Source.functionDecl L).target q rs xs),
        r.native.closed (K.restrict _) = q.claim.run := by
  let f := Source.functionDecl L
  obtain ⟨K, std, hw, hp, hr⟩ := Comparator.Checked.models L f.scheme.covers f.name u (p := Client.plan) rfl sep
  refine ⟨K, ?_, ?_⟩
  · rintro p (rfl | rfl | rfl)
    · exact hp _ _
    · exact hp _ _
    · exact hw _
  · intro k q rs xs r
    exact r.expands.claim_run ⟨r.term, rfl⟩ std ((Mapping.onUses_iff _ _).mpr (fun t _ => hr 0 _ t))

variable {u} {call v : Bool} {xs : Fields} (r : Observation L u call v xs)

theorem result (sep : L.Separated) : r.source.claim.run = v := by
  obtain ⟨K, adm, h⟩ := witness u sep
  rw [← h r.source _ _ r.read, r.shape]
  exact native_value K adm call v

theorem entails (sep : L.Separated) : (kernelRoom O).Entails (theory L) r.read.native.lower ↔ r.source.Holds := by
  change _ ↔ r.source.claim.run = true
  rw [result r sep, r.shape]
  constructor
  · intro valid
    obtain ⟨K, adm, _⟩ := witness u sep
    exact (native_value K adm call v).symm.trans ((sat_lower K _).mp (valid (.mk K) adm))
  · intro h K adm
    exact (sat_lower K.as _).mpr ((native_value K.as adm call v).trans h)

end Silmaril.Proofs.Logic.HOL4.FromLem.Basic.Lowering.Readback
