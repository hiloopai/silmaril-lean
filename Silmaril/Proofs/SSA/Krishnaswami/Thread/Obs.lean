module

public import Silmaril.SSA.Krishnaswami.Thread.Obs.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Obs.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

section LParts

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
  [Nominal 𝔸 Fml]

theorem proof_liftP_star (P P' : Set (Part 𝔸 W Fml)) :
    liftP (star P P') = star (liftP P) (liftP P') := by
  ext q
  constructor
  · rintro ⟨⟨p, p', hp, hp', hj⟩, hq⟩
    exact ⟨(p, Obs.none), (p', Obs.none), ⟨hp, rfl⟩, ⟨hp', rfl⟩, hj,
      hq.symm ▸ Obs.join_none_left Obs.none⟩
  · rintro ⟨p, p', ⟨hp, hpo⟩, ⟨hp', hpo'⟩, hj, hjo⟩
    rw [hpo, hpo'] at hjo
    exact ⟨⟨p.1, p'.1, hp, hp', hj⟩, Obs.join_none_left_iff.1 hjo⟩

theorem proof_liftS_star (P P' : Set W) :
    (liftS (star P P') : Set (LPart 𝔸 W Fml)) = star (liftS P) (liftS P') := by
  ext q
  constructor
  · rintro ⟨⟨h, h', hh, hh', hj⟩, hτ, hq⟩
    exact ⟨((h, emp), Obs.none), ((h', emp), Obs.none), ⟨hh, rfl, rfl⟩, ⟨hh', rfl, rfl⟩,
      ⟨hj, hτ.symm ▸ join_emp (emp : Tok 𝔸 Fml)⟩, hq.symm ▸ Obs.join_none_left Obs.none⟩
  · rintro ⟨p, p', ⟨hp, hpτ, hpo⟩, ⟨hp', hpτ', hpo'⟩, ⟨hj, hjτ⟩, hjo⟩
    rw [hpo, hpo'] at hjo
    rw [hpτ, hpτ'] at hjτ
    exact ⟨⟨p.1.1, p'.1.1, hp, hp', hj⟩, join_func hjτ (join_emp emp),
      Obs.join_none_left_iff.1 hjo⟩

end LParts

end SSA
