module

public import Silmaril.SSA.MixedDerivations.Relation.Defs
public import Silmaril.SSA.MixedDerivations.Resources.Thms
public import Silmaril.SSA.KrishnaswamiCAS.RA.Atomic.SafeNodes.Thms
import Silmaril.SSA.AssertionPowerset.Refinement.Thms

public section
namespace Silmaril.Proofs.SSA.MixedDerivations
open Silmaril.SSA.MixedDerivations
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg Silmaril.SSA.MixedSafety
open SSA.Guarded.Ref
open scoped ProdAlg Pointwise

variable {𝔸 F : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F]
  {S : Sig} {I : Interpretation 𝔸 S (State 𝔸 F)} (T : ThrModel I)
  (f : ActSig.Hom 𝔸 (SSA.Ref.actSigOf S I.base) (Atomic.asig 𝔸)) (app : F → Val 𝔸 → T.Fml)

open Silmaril.SSA.AssertionPowerset.Spec (star_assoc)

variable {L : Type} [Nominal 𝔸 L] {q : Part 𝔸 (State 𝔸 F) L} {o : Obs}
  {m : WithTop ℕ} {O : Finset ℕ} {A B R : Set (LPart 𝔸 (State 𝔸 F) L)}

private theorem obligation :
    (q, o) ∈ star (obsL 𝔸 (State 𝔸 F) L m O) R ↔ o = Obs.obs m O ∧ (q, Obs.none) ∈ R := by
  constructor
  · rintro ⟨⟨a, t⟩, ⟨b, u⟩, ⟨rfl, rfl⟩, hb, hj, ho⟩
    have eq : q = b := join_func hj (join_comm (join_emp b))
    rcases Obs.join_iff.mp ho with ⟨he, _⟩ | ⟨rfl, he⟩
    · cases he
    · exact ⟨he, eq.symm ▸ hb⟩
  · rintro ⟨rfl, h⟩
    exact ⟨(emp, Obs.obs m O), _, ⟨rfl, rfl⟩, h, join_comm (join_emp q), Obs.join_none_right _⟩

private theorem free_lock :
    (q, o) ∈ star (star (obsL 𝔸 (State 𝔸 F) L m O) A) R ↔
      o = Obs.obs m O ∧ (q, Obs.none) ∈ star A R := by
  rw [star_assoc, obligation]

private theorem held_lock :
    (q, o) ∈ star (star (star (obsL 𝔸 (State 𝔸 F) L m O) A) B) R ↔
      o = Obs.obs m O ∧ (q, Obs.none) ∈ star A (star B R) := by
  rw [star_assoc, free_lock]

/-- Receive the invariant at the publishing view. The held bit and
the obligation set change together. -/
theorem acquire {tot : Prop} : (relation T f app).Acquire tot := by
  rintro Γ l A P R v m O x hx hy γ c _ h ⟨V, p, o⟩ hp D hd hs hk
  obtain ⟨rfl, hp'⟩ := free_lock.mp hp
  obtain ⟨a, b, hj, ha, hb, hcl, hr⟩ := take_left hk hp' fun _ ht => ht.2.1
  let cl : LCell T.Fml := ⟨x, false, P.at γ, hx, hy⟩
  have he : a = SSA.cell (Atomic.CMem 𝔸 F) (T.lckN.nm (I.val v γ)) cl := of_tokens hcl.1
  rw [he] at hj ha
  apply rSafeX_acquire hs hk.2.1 (cl := cl) rfl (join_comm hj)
  intro U q hq b' z h₁ h₂
  have hb' := (known_join h₁).mpr ⟨hb, switch_cell ha true⟩
  have hnext := h (V ⊔ U, z, Obs.obs m (insert P.lv O))
    (held_lock.mpr ⟨rfl, give_left h₂ ⟨hq.1, rfl⟩ (give_left h₁ ⟨rfl, rfl, hcl.2.2⟩ hr)⟩)
    _ ((hd.trans Finset.subset_union_left).trans Finset.subset_union_left) (arrive hb' hq.2 h₂)
  exact hnext

/-- Publish precisely the invariant at the releasing view and keep
the residual frame. -/
theorem release {tot : Prop} : (relation T f app).Release tot := by
  rintro Γ l A P R v m O x hx hy γ c _ h ⟨V, p, o⟩ hp D hd hs hk
  obtain ⟨rfl, hp'⟩ := held_lock.mp hp
  obtain ⟨q, u, hqu, hq, hu, hP, hu'⟩ := take_left hk hp' fun _ ht => ht.2
  obtain ⟨a, b, hj, ha, hb, hcl, hr⟩ := take_left hu hu' fun _ ht => ht.2.1
  let cl : LCell T.Fml := ⟨x, true, P.at γ, hx, hy⟩
  have he : a = SSA.cell (Atomic.CMem 𝔸 F) (T.lckN.nm (I.val v γ)) cl := of_tokens hcl.1
  rw [he] at hj ha
  obtain ⟨u', h₁, h₂⟩ := join_assoc hj (join_comm hqu)
  apply rSafeX_release hs hk.2.1 (cl := cl) rfl (precise hcl.2.2) (join_comm h₂)
    ⟨hP.1, hq.1⟩ (join_comm h₁)
  intro z hz
  exact h (V, z, Obs.obs m (O.erase P.lv))
    (free_lock.mpr ⟨rfl, give_left hz ⟨rfl, rfl, hcl.2.2⟩ hr⟩) D hd
    ((known_join hz).mpr ⟨hb, switch_cell ha false⟩)

end Silmaril.Proofs.SSA.MixedDerivations
