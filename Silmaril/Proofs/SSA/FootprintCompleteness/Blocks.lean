module

public import Silmaril.SSA.FootprintCompleteness.Basis.Thms
public import Silmaril.SSA.FootprintCompleteness.Cancellation.Thms
public import Silmaril.SSA.LocalOutcomes.Typing.Thms

/- New proofs for Neel Krishnaswami’s ssa-v2, lab-assertions.md §6.4 (C2).
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.FootprintCompleteness

open Nom SepAlg Ref SSA.Std HeapTypicality VectorTypicality
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}
variable {A : sig.Ty} {C P F : Assn (model N) Γ} {U V : Assn (model N) (A :: Γ)}
  {r s : RTm (model N) Γ (.arr A) .reg} {d n e m : ℕ} {φ : Fx}

/-- A block safe on the named core is local there for all external frames. -/
theorem Proofs.local_block (hr : Block A d n r) (hc : Named C)
    (ok : ∀ γ w, w ∈ C.sat γ → ¬ (model N).M.Faults (r.den γ) w) :
    LocalOutcomes.Region r C := by
  have ht : LocalPost n r C .top := fun γ w hw => ⟨ok γ w hw, fun _ _ _ _ _ _ => trivial⟩
  exact LocalOutcomes.region equivariant noInvent Heap.w1 w2 specs_valid (fun _ _ _ _ h => h.elim)
    (LocalOutcomes.i9_of_localAct equivariant Heap.w1 specs_valid localAct) (block_total hr hc ht) trivial

/-- Semantic reflection to the core. This result has no syntax, size
or termination requirement beyond locality. -/
theorem Proofs.reflect {l : sig.LTy} {t u : RTm (model N) Γ l .reg}
    (tested : Tested C P) (hr : LocalOutcomes.Region t C) (hs : LocalOutcomes.Region u C)
    (ha : ∀ γ w, w ∈ P.sat γ → (model N).M.out (t.den γ) w = (model N).M.out (u.den γ) w) :
    AgreeReg t u C := by
  intro γ h hh g w hj
  obtain ⟨k, v, hv, hp⟩ := tested γ h hh
  exact (frame_iff Heap.w1 (hr γ h hh) (hs γ h hh) hv hj).mp (ha γ v hp)

/-- Frame and weaken a core derivation. This step works with either rule table. -/
theorem Proofs.extend {Sg : Specs (model N)}
    (cover : P.Entails (C.star F)) (post : (V.star F.wk).Entails U)
    (he : Der Sg (effects N) (.eqReg (.arr A V φ) r s C)) :
    Der Sg (effects N) (.eqReg (.arr A U φ) r s P) := by
  exact .conseqEq (.narrowEq (.frameEq he F) (.arr post (Fx.le_refl φ))) cover

/-- Remove cores that occur in no admissible input. This equivariant
restriction preserves coverage and the cardinality bound. -/
private theorem trim (hc : Named C) (cover : P.Entails (C.star F)) :
    ∃ D : Assn (model N) Γ, Named D ∧ D.Entails C ∧ Tested D P ∧ P.Entails (D.star F) := by
  let D : Assn (model N) Γ := {
    sat γ := {p | p ∈ C.sat γ ∧ ∃ g w, Join p g w ∧ w ∈ P.sat γ}
    smul_mem π γ p := fun ⟨hp, g, w, hj, hw⟩ =>
      ⟨C.smul_mem π γ p hp, π • g, π • w, NomSepAlg.join_smul π hj, P.smul_mem π γ w hw⟩ }
  obtain ⟨k, hk⟩ := named_iff_bounded.mp hc
  refine ⟨D, named_iff_bounded.mpr ⟨k, fun γ p hp => hk γ p hp.1⟩, fun _ _ hp => hp.1,
    fun _ _ hp => hp.2, fun γ w hw => ?_⟩
  obtain ⟨p, g, hp, hg, hj⟩ := cover γ hw
  exact ⟨p, g, ⟨hp, g, w, hj, hw⟩, hg, hj⟩

/-- Bare comparisons on the large inputs suffice. Test the block actions
for safety on the cores, and specify just the left post there. -/
theorem Proofs.cover_complete (hr : Block A d n r) (hs : Block A e m s)
    (hc : Named C) (cover : P.Entails (C.star F))
    (post : (V.star F.wk).Entails U) (ok : LocalPost n r C V)
    (safe : ∀ γ w, w ∈ C.sat γ → ¬ (model N).M.Faults (s.den γ) w)
    (ha : ∀ γ w, w ∈ P.sat γ → (model N).M.out (r.den γ) w = (model N).M.out (s.den γ) w) :
    Der (vectorSpecs N) (effects N) (.eqReg (.arr A U φ) r s P) := by
  obtain ⟨D, hd, sub, tested, cov⟩ := trim hc cover
  have ok' : LocalPost n r D V := fun γ w hw => ok γ w (sub γ hw)
  have h := Proofs.reflect tested (Proofs.local_block hr hd fun γ w hw => (ok' γ w hw).1)
    (Proofs.local_block hs hd fun γ w hw => safe γ w (sub γ hw)) ha
  exact Proofs.extend cov post (VectorTypicality.complete hr hs hd ok' fun γ w hw =>
    h γ w hw _ _ (join_emp w))

/-- The same conclusion in the pinned calculus when the left block
has at most one live private name on the core. -/
theorem Proofs.pinned_complete (hr : Block A d n r) (hs : Block A e m s)
    (hc : Named C) (cover : P.Entails (C.star F))
    (post : (V.star F.wk).Entails U) (ok : LocalPost n r C V)
    (safe : ∀ γ w, w ∈ C.sat γ → ¬ (model N).M.Faults (s.den γ) w) (hb : OneLive n r C)
    (ha : ∀ γ w, w ∈ P.sat γ → (model N).M.out (r.den γ) w = (model N).M.out (s.den γ) w) :
    Der (specs N) (effects N) (.eqReg (.arr A U φ) r s P) := by
  obtain ⟨D, hd, sub, tested, cov⟩ := trim hc cover
  have ok' : LocalPost n r D V := fun γ w hw => ok γ w (sub γ hw)
  have h := Proofs.reflect tested (Proofs.local_block hr hd fun γ w hw => (ok' γ w hw).1)
    (Proofs.local_block hs hd fun γ w hw => safe γ w (sub γ hw)) ha
  exact Proofs.extend cov post (HeapTypicality.complete hr hs hd (fun γ w hw => hb γ w (sub γ hw)) ok' fun γ w hw =>
    h γ w hw _ _ (join_emp w))

/-- For a bounded basis and an upward post, validity alone suffices.
The precondition need not be upward and may admit arbitrarily large heaps. -/
theorem Proofs.based_iff (hr : Block A d n r) (hs : Block A e m s)
    {k : ℕ} (hp : Based k P) (hu : Upward U) :
    EqReg (.arr A U φ) r s P ↔ Der (vectorSpecs N) (effects N) (.eqReg (.arr A U φ) r s P) := by
  refine ⟨fun eq => ?_, fun he => VectorTypicality.sound he⟩
  have hc : Named (small k P) := named_iff_bounded.mpr ⟨k, fun _ _ h => h.2⟩
  have hsub : (small k P).Entails P := fun _ _ h => h.1
  have he : EqReg (.arr A U φ) r s (small k P) :=
    ⟨eq.1.conseq hsub, eq.2.1.conseq hsub, eq.2.2.conseq hsub⟩
  exact Proofs.extend hp hu ((VectorTypicality.equation_iff hr hs hc).mp he)

end SSA.FootprintCompleteness
