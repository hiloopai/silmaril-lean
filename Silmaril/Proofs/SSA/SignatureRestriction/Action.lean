module

public import Silmaril.SSA.KrishnaswamiRuns.Thread.Relabel.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Sig.Restrict.Thms

/-! Locality under restriction of Neel Krishnaswami's nominal action machines. -/

public section

namespace SSA.SignatureRestriction.Proofs

open Nom SepAlg Ref

universe u

variable {𝔸 W : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {S U : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (U.Arg k)] [∀ k, Nominal 𝔸 (U.Ret k)]
  {M : Machine 𝔸 U W} {f : ActSig.Hom 𝔸 S U}

/-- Locality of the image action suffices. No injectivity of actions is required. -/
theorem localAct (hf : f.RetBij) {a : S.Act} (ha : M.LocalAct (f.act a)) :
    (M.restrict f).LocalAct a := by
  have safe (w : W) := not_congr (M.restrict_step_eq_none f a w)
  refine ⟨fun hs hj => (safe _).mpr (ha.safe ((safe _).mp hs) hj), ?_, ?_⟩
  · intro h g w O B b w' hs hj he hm hb hd hw
    obtain ⟨r, rfl⟩ := (hf a.kind).2 b
    obtain ⟨_, he', hm', hb', _⟩ :=
      (Machine.restrict_actStep hf).mp ⟨O, he, hm, hb, hw⟩
    exact ha.frame ((safe _).mp hs) hj he' hm' hb' (hd.mono_right (f.supp_act_subset a)) hw
  · intro h g w O B b w' h' g₂ w₂ hs hj he hm hb hd hw hj' hj₂ hd₂
    obtain ⟨r, rfl⟩ := (hf a.kind).2 b
    obtain ⟨_, he', hm', hb', _⟩ :=
      (Machine.restrict_actStep hf).mp ⟨O, he, hm, hb, hw⟩
    obtain ⟨v, R, hv, hR, hr⟩ := ha.move ((safe _).mp hs) hj he' hm' hb'
      (hd.mono_right (f.supp_act_subset a)) hw hj' hj₂ hd₂
    refine ⟨v, _, hv, congrArg (Option.map _) hR, _, hr, ?_⟩
    exact Res.map_mk _ _ _ _

/-- Type preservation already gives bijective replies, even if sorts or opcodes merge. -/
theorem replies {A : Type} [DecidableEq A] [Infinite A] {s t : Sig} (h : Sig.Hom s t)
    (base : t.Base → Type) [∀ b, Nominal A (base b)] :
    (h.actHom (𝔸 := A) base).RetBij := by
  intro k
  let e : TyDen base ((s.etrg k).map h.base) ≃ TyDen (rebase h.base base) (s.etrg k) :=
    ⟨_, _, TyDen.toMap_ofMap h.base base _, TyDen.ofMap_toMap h.base base _⟩
  exact ((Equiv.cast (congrArg (TyDen base) (h.etrg k))).trans e).bijective

end SSA.SignatureRestriction.Proofs
