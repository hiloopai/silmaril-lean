module

public import Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Typing.Defs

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Concurrent.Proofs

open _root_.SSA Nom Ref SepAlg
open scoped Pointwise ProdAlg

variable {V : Type} (fresh : BitVec 8 → V) (policy : Bulk.Policy)

theorem w2 : NomSepAlg.W2 Nat (Resource V) := by
  exact fun _ _ _ _ _ j _ _ _ _ => j

theorem deterministic : (model fresh policy).Deterministic Action.bulk := by
  intro c w O run a ha b hb
  have enabled : (machine fresh policy).step ⟨Action.bulk, c⟩ w ≠ none :=
    run.trans_ne (Option.some_ne_none _)
  obtain ⟨ok, own⟩ := (domain fresh policy c w).mp enabled
  have eq := Option.some.inj (run.symm.trans (success fresh policy ok own))
  rw [eq] at ha hb
  exact ha.trans hb.symm

theorem specs_valid (k : sig.EOp) :
    ((specs fresh policy).sp k).Valid ((specs fresh policy).fresh k) := by
  cases k with
  | bulk => exact spec_valid fresh policy
  | choice =>
    rintro a b h eq f w j
    change h = emp at eq
    subst h
    refine ⟨_, rfl, Set.nonempty_iff_ne_empty.mp ⟨_, .inl rfl⟩, ?_⟩
    intro o ret
    have outs : ∃ r : Bulk.Outcome, (r = .ok 0 ∨ r = .ok 1) ∧ o = Res.mk ∅ (r,w) := by
      cases ret with
      | inl e => exact ⟨_, .inl rfl, e⟩
      | inr e => exact ⟨_, .inr rfl, e⟩
    obtain ⟨r, hr, eq⟩ := outs
    refine ⟨∅, r, emp, w, eq, Finset.disjoint_empty_left _, j, ⟨hr, rfl⟩, ?_, False.elim⟩
    have supp0 : supp (𝔸 := Nat) (r, (emp : Resource V)) = ∅ :=
      Finset.subset_empty.mp (supp_subset (t := ∅) fun _ _ => rfl)
    exact supp0.symm ▸ Finset.empty_subset _

theorem valid {T : ThrModel (model fresh policy)} {𝓔 : CEffAlg T} {Ax : CAx T}
    {R : CRule → Prop} (reg : ¬ R .eqEffectReg) (lab : ¬ R .eqEffectLab)
    {j : CJudg T 𝓔} (der : CDerOn (specs fresh policy) 𝓔 Ax R j) :
    j.Valid (EffSem.std (equivariant fresh policy) (noInvent fresh policy) w1
      (localAct fresh policy)) := by
  exact CDerOn.valid_std (equivariant fresh policy) (noInvent fresh policy) w1 w2
    (localAct fresh policy) (specs_valid fresh policy) reg lab der

end Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Concurrent.Proofs
