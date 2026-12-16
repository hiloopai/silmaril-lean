module

public import Silmaril.SSA.Krishnaswami.Conc.EffRo.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EffValid.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.ValidTot.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.Ends.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.EffRo

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EffRo.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {Es : EffSem I} {l k : S.LTy}
  {L : LTyR T.parts Γ l}

/-! ### then -/

theorem CValidRegRev.then_ {P : CAssn T Γ} {r : CTm T Γ l .reg} (h : CValidRegRev L r P) (φ : Fx) :
    CValidRegRev (L.seq φ) r P :=
  h.narrow fun γ e => by rw [LTyR.at_seq]

theorem CValidLabRev.then_ {M : LTyR T.parts Γ k} {t : CTm T Γ l (.lab k)} (h : CValidLabRev L t M)
    (φ : Fx) : CValidLabRev (L.seq φ) t (M.seq φ) :=
  (h.sub fun γ e => by rw [LTyR.at_seq]).narrow fun γ e => by rw [LTyR.at_seq]

theorem CValidRegTRev.then_ {P : CAssn T Γ} {r : CTm T Γ l .reg} (h : CValidRegTRev L r P) (φ : Fx) :
    CValidRegTRev (L.seq φ) r P :=
  h.narrow fun γ e => by rw [LTyR.at_seq]

theorem CValidLabTRev.then_ {M : LTyR T.parts Γ k} {t : CTm T Γ l (.lab k)} (h : CValidLabTRev L t M)
    (φ : Fx) : CValidLabTRev (L.seq φ) t (M.seq φ) :=
  (h.sub fun γ e => by rw [LTyR.at_seq]).narrow fun γ e => by rw [LTyR.at_seq]

theorem EffAtRev.then_ {π : Pred} {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} (h : EffAtRev Es π L γ D c q) {φ : Fx} (hφ : φ.has π) :
    EffAtRev Es π (L.seq φ) γ D c q :=
  EffAtRev.proof_then_ h hφ

theorem CEffRegRev.then_ {P : CAssn T Γ} {r : CTm T Γ l .reg} {δ : Fx} (h : CEffRegRev Es L r P δ)
    (φ : Fx) : CEffRegRev Es (L.seq φ) r P (δ.both φ) := fun π hπ γ q hq D hD hqD =>
  (h π (Fx.has_both.1 hπ).1 γ q hq D hD hqD).then_ (Fx.has_both.1 hπ).2

theorem CEffLabRev.then_ {M : LTyR T.parts Γ k} {t : CTm T Γ l (.lab k)} (h : CEffLabRev Es L t M)
    (φ : Fx) : CEffLabRev Es (L.seq φ) t (M.seq φ) :=
  CEffLabRev.proof_then_ h φ

/-! ### ro-inv -/

/-- The ends of a read-only region: each is an exit of the stoup, at a label whose effect has
`ro`, with the part of the entry. -/
theorem EffAtRev.ro_ends {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml}
    (h : EffAtRev Es .ro L γ D c q) (hqD : supp q.1 ⊆ D) :
    I.Mt.EndsIn (fun _ => {y : I.lab l × W |
      (y.1, ((y.2, q.1.2) : Part 𝔸 W T.Fml)) ∈ postE L γ q.2 .ro ∧ y.2 = q.1.1}) D c q.1.1 :=
  EffAtRev.proof_ro_ends h hqD

variable (hW1 : NomSepAlg.W1 𝔸 W)

include hW1

/-- ro-inv, the safety clause in the partial mode. -/
theorem CValidRegRev.roInv {P F' F : CAssn T Γ} {r : CTm T Γ l .reg} {δ : Fx}
    (hs : CValidRegRev L r P) (he : CEffRegRev Es L r P δ) (hro : δ.ro) (φ : Fx) :
    CValidRegRev (((L.and F').star F).seq φ) r ((P.and F').star F) :=
  CValidRegRev.proof_roInv hW1 hs he hro φ

/-- ro-inv, the safety clause in the total mode. -/
theorem CValidRegTRev.roInv {P F' F : CAssn T Γ} {r : CTm T Γ l .reg} {δ : Fx}
    (hs : CValidRegTRev L r P) (he : CEffRegRev Es L r P δ) (hro : δ.ro) (φ : Fx) :
    CValidRegTRev (((L.and F').star F).seq φ) r ((P.and F').star F) :=
  CValidRegTRev.proof_roInv hW1 hs he hro φ

/-- ro-inv, the effect clause. -/
theorem CEffRegRev.roInv (hLoc : ∀ a, I.mach.LocalAct a) {P F' F : CAssn T Γ}
    {r : CTm T Γ l .reg} {δ : Fx} (he : CEffRegRev Es L r P δ) (hro : δ.ro) (φ : Fx) :
    CEffRegRev Es (((L.and F').star F).seq φ) r ((P.and F').star F) (δ.both φ) :=
  CEffRegRev.proof_roInv hW1 hLoc he hro φ

end Ref

end SSA
