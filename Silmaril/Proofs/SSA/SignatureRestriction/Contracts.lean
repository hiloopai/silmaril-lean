module

public import Silmaril.SSA.SignatureRestriction.Contracts.Defs

/-! X2 for action contracts including fresh outputs and arbitrary frames. -/

public section

namespace SSA.SignatureRestriction.Proofs

open Nom Designated.Ref
open SSA.Ref (TyDen EnvDen rebase)

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {s t : Sig} {B : s.BaseDes} {C : t.BaseDes} {N : s.ThrDes}
  (h : Sig.Hom s t) (I : Designated.Ref.Model 𝔸 C W)
  (hf : h.eop B.flip.op = C.flip.op) (hl : h.base B.loc = C.loc)

local notation "I₀" => reduct h I hf hl
local notation "hom" => h.actHom (𝔸 := 𝔸) I.base

variable {k : s.EOp}

private theorem step_eq (a : (I₀).ty (s.esrc k)) (w : W) :
    (I₀).mach.step ⟨k, a⟩ w = (I.mach.step ⟨h.eop k, (hom).arg k a⟩ w).map
      (fun O => Res.map (X := I.ty (t.etrg (h.eop k)) × W) (Y := (I₀).ty (s.etrg k) × W)
        (Machine.backOut hom k) (Machine.backOut_smul hom k) '' O) := rfl

/-- The reduct validates the whole framed specification, including existence. -/
theorem spec_valid {S : Spec (I₀).toInterpretation k} {U : Spec I.toInterpretation (h.eop k)}
    {fresh fresh' : Prop} (c : Contract h I hf hl S U) (fr : fresh → fresh') (hv : U.Valid fresh') :
    S.Valid fresh := by
  intro a b w hw g z hj
  obtain ⟨b', hm, he, hp⟩ := c a b w hw
  obtain ⟨O, ho, hn, ht⟩ := hv _ b' w hm g z hj
  rw [step_eq h I hf hl, ho]
  refine ⟨_, rfl, (Set.nonempty_iff_ne_empty.mpr hn).image _ |>.ne_empty, ?_⟩
  rintro _ ⟨o, hh, rfl⟩
  obtain ⟨D, x, w', z', rfl, hd, hj', hw', hb, hfr⟩ := ht o hh
  have ex := ActSig.Hom.supp_ret (replies (A := 𝔸) h I.base) k x
  erw [he] at hd hb
  refine ⟨D, (hom).ret k x, w', z', Res.map_mk _ _ _ _, hd, hj', hp x hw', ?_, ?_⟩
  · erw [supp_prod, ex, ← supp_prod]
    exact hb
  · intro hx
    erw [ex]
    exact hfr (fr hx)

theorem readOnly (hr : I.ReadOnly (h.eop k)) : (I₀).ReadOnly k := by
  intro a w O he
  rw [step_eq h I hf hl] at he
  obtain ⟨O', he', rfl⟩ := Option.map_eq_some_iff.mp he
  obtain ⟨x, rfl⟩ := hr _ _ _ he'
  refine ⟨(hom).ret k x, ?_⟩
  erw [Set.image_singleton, Res.map_mk]
  rfl

theorem deterministic (hd : I.Deterministic (h.eop k)) : (I₀).Deterministic k := by
  intro a w O he
  rw [step_eq h I hf hl] at he
  obtain ⟨O', he', rfl⟩ := Option.map_eq_some_iff.mp he
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact congrArg _ (hd _ _ _ he' x hx y hy)

variable (T : ThrModel I.toInterpretation (h.thr N))
  {S : CEffAlg (threads h I hf hl T)} {U : CEffAlg T}

theorem actValid (hr : Reports h I hf hl T S U .ro) (hd : Reports h I hf hl T S U .det)
    (hu : U.ActValid) : S.ActValid := by
  constructor
  · intro Γ k v hv
    obtain ⟨_, v', hv'⟩ := hr k v hv
    exact readOnly h I hf hl (hu.ro_act _ v' hv')
  · intro Γ k v hv
    obtain ⟨_, v', hv'⟩ := hd k v hv
    exact deterministic h I hf hl (hu.det_act _ v' hv')

end SSA.SignatureRestriction.Proofs
