module

public import Silmaril.Semantics.WebTiles.Defs

@[expose] public section

namespace Silmaril.Proofs.Semantics.WebTiles

universe u

open Silmaril.Semantics.WebTiles

theorem absent_grant_cannot_authorize
    (policy : ConnectionPolicy) (grant : ConnectionGrant)
    (endpoint : Endpoint) (h : grant ∉ policy.grants) :
    ¬ (grant ∈ policy.grants ∧ grant.allows endpoint = true) := by
  intro ha
  exact h ha.1

theorem authorized_has_grant
    (policy : ConnectionPolicy) (endpoint : Endpoint)
    (h : policy.authorized endpoint = true) :
    ∃ grant ∈ policy.grants, grant.allows endpoint = true := by
  change policy.grants.any (fun grant => grant.allows endpoint) = true at h
  exact List.any_eq_true.1 h

theorem no_grant_denies
    (policy : ConnectionPolicy) (endpoint : Endpoint)
    (h : ∀ grant ∈ policy.grants, grant.allows endpoint = false) :
    policy.authorized endpoint = false := by
  change policy.grants.any (fun grant => grant.allows endpoint) = false
  rw [List.any_eq_false]
  intro grant hmem hallowed
  have : false = true := (h grant hmem).symm.trans hallowed
  exact Bool.noConfusion this

theorem invoke_denied_of_unauthorized
    {Request Response : Type u} (env : TileEnvironment Request Response)
    (endpoint : Endpoint) (request : Request)
    (h : env.canConnect endpoint = false) :
    env.invoke endpoint request = none := by
  simp [TileEnvironment.invoke, h]

end Silmaril.Proofs.Semantics.WebTiles
