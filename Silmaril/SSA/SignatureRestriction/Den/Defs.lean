module

public import Silmaril.SSA.SignatureRestriction.Syntax.Thms

/-! Tree comparison at reindexed exits. -/

@[expose] public section

namespace SSA.SignatureRestriction

open Nom Designated.Ref
open SSA.Ref (TyDen EnvDen rebase)

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {s t : Sig} {B : s.BaseDes} {C : t.BaseDes} {N : s.ThrDes}
  (h : Sig.Hom s t) (I : Designated.Ref.Model 𝔸 C W)
  (hf : h.eop B.flip.op = C.flip.op) (hl : h.base B.loc = C.loc)

variable (T : ThrModel I.toInterpretation (h.thr N))
  {Γ : Ctx s} {ξ : Comp Γ} {L : s.LTy} {P : s.CTy}

local notation "I₀" => reduct h I hf hl
local notation "T₀" => threads h I hf hl T

/-- Relabel action nodes and identify the nominal carriers of the exits. -/
noncomputable def tree {S U : ActSig} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [∀ k, Nominal 𝔸 (U.Arg k)] [∀ k, Nominal 𝔸 (U.Ret k)] {f : ActSig.Hom 𝔸 S U}
    (hb : f.RetBij) {X Y : NomCat.{0,0} 𝔸} (e : X = Y) {F : Type}
    (c : Tree (thrSigF 𝔸 F S).R X) : Tree (thrSigF 𝔸 F U).R Y :=
  e ▸ Tree.relabel f hb c

/-- Equality of the relabelled regions, pointwise at corresponding inputs for labels. -/
@[reducible]
def DenEq (L : s.LTy) : (P : s.CTy) →
    CSem T₀ L P → CSem T (h.lty L) (h.cty P) → Prop
  | .reg, c, d => tree (actionReplies h I hf hl) (labEq h I.base L) c = d
  | .lab M, c, d => ∀ x, tree (actionReplies h I hf hl) (labEq h I.base L) (c x) =
      d (elem (labEq (𝔸 := 𝔸) h I.base M) x)

end SSA.SignatureRestriction
