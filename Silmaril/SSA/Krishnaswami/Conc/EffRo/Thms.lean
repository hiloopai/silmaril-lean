module

public import Silmaril.SSA.Krishnaswami.Conc.EffValid.Thms
public import Silmaril.SSA.Krishnaswami.Conc.ValidTot.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Ends.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Conc.EffRo

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EffRo.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The rules `then` and `ro-inv` with threads (notes/concurrent/syntax.md 3.9, proofs-laws.md L3 (b))

* `CValidReg.then_`, `CValidLab.then_`, and the same in the total mode: the exits do `φ` after.  The
  assertions of the exits are the same.
* `CEffReg.then_`, `CEffLab.then_`: a label with `π` of its effect, and `π(φ)`, has `π` of its effect
  and then `φ`.
* `EffAt.ro_ends`: a read-only region has one segment, since no thread generator has `ro`, and
  each end of it is an exit of the stoup, with the part of the entry.
* `CValidReg.roInv`, `CValidRegT.roInv`, `CEffReg.roInv`: the rule `ro-inv`.  An assertion `F'` that
  holds of the part at the entry holds of it at each exit.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {Es : EffSem I} {l k : S.LTy}
  {L : LTyR T.parts Γ l}

/-! ### then -/

theorem CValidReg.then_ {P : CAssn T Γ} {r : CTm T Γ l .reg} (h : CValidReg L r P) (φ : Fx) :
    CValidReg (L.seq φ) r P :=
  h.narrow fun γ e => by rw [LTyR.at_seq]

theorem CValidLab.then_ {M : LTyR T.parts Γ k} {t : CTm T Γ l (.lab k)} (h : CValidLab L t M)
    (φ : Fx) : CValidLab (L.seq φ) t (M.seq φ) :=
  (h.sub fun γ e => by rw [LTyR.at_seq]).narrow fun γ e => by rw [LTyR.at_seq]

theorem CValidRegT.then_ {P : CAssn T Γ} {r : CTm T Γ l .reg} (h : CValidRegT L r P) (φ : Fx) :
    CValidRegT (L.seq φ) r P :=
  h.narrow fun γ e => by rw [LTyR.at_seq]

theorem CValidLabT.then_ {M : LTyR T.parts Γ k} {t : CTm T Γ l (.lab k)} (h : CValidLabT L t M)
    (φ : Fx) : CValidLabT (L.seq φ) t (M.seq φ) :=
  (h.sub fun γ e => by rw [LTyR.at_seq]).narrow fun γ e => by rw [LTyR.at_seq]

theorem EffAt.then_ {π : Pred} {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} (h : EffAt Es π L γ D c q) {φ : Fx} (hφ : φ.has π) :
    EffAt Es π (L.seq φ) γ D c q :=
  EffAt.proof_then_ h hφ

theorem CEffReg.then_ {P : CAssn T Γ} {r : CTm T Γ l .reg} {δ : Fx} (h : CEffReg Es L r P δ)
    (φ : Fx) : CEffReg Es (L.seq φ) r P (δ.both φ) := fun π hπ γ q hq D hD hqD =>
  (h π (Fx.has_both.1 hπ).1 γ q hq D hD hqD).then_ (Fx.has_both.1 hπ).2

theorem CEffLab.then_ {M : LTyR T.parts Γ k} {t : CTm T Γ l (.lab k)} (h : CEffLab Es L t M)
    (φ : Fx) : CEffLab Es (L.seq φ) t (M.seq φ) :=
  CEffLab.proof_then_ h φ

/-! ### ro-inv -/

/-- The ends of a read-only region: each is an exit of the stoup, at a label whose effect has
`ro`, with the part of the entry. -/
theorem EffAt.ro_ends {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml}
    (h : EffAt Es .ro L γ D c q) (hqD : supp q.1 ⊆ D) :
    I.Mt.EndsIn (fun _ => {y : I.lab l × W |
      (y.1, ((y.2, q.1.2) : Part 𝔸 W T.Fml)) ∈ postE L γ q.2 .ro ∧ y.2 = q.1.1}) D c q.1.1 :=
  EffAt.proof_ro_ends h hqD

variable (hW1 : NomSepAlg.W1 𝔸 W)

include hW1

/-- ro-inv, the safety clause in the partial mode. -/
theorem CValidReg.roInv {P F' F : CAssn T Γ} {r : CTm T Γ l .reg} {δ : Fx}
    (hs : CValidReg L r P) (he : CEffReg Es L r P δ) (hro : δ.ro) (φ : Fx) :
    CValidReg (((L.and F').star F).seq φ) r ((P.and F').star F) :=
  CValidReg.proof_roInv hW1 hs he hro φ

/-- ro-inv, the safety clause in the total mode. -/
theorem CValidRegT.roInv {P F' F : CAssn T Γ} {r : CTm T Γ l .reg} {δ : Fx}
    (hs : CValidRegT L r P) (he : CEffReg Es L r P δ) (hro : δ.ro) (φ : Fx) :
    CValidRegT (((L.and F').star F).seq φ) r ((P.and F').star F) :=
  CValidRegT.proof_roInv hW1 hs he hro φ

/-- ro-inv, the effect clause. -/
theorem CEffReg.roInv (hLoc : ∀ a, I.mach.LocalAct a) {P F' F : CAssn T Γ}
    {r : CTm T Γ l .reg} {δ : Fx} (he : CEffReg Es L r P δ) (hro : δ.ro) (φ : Fx) :
    CEffReg Es (((L.and F').star F).seq φ) r ((P.and F').star F) (δ.both φ) :=
  CEffReg.proof_roInv hW1 hLoc he hro φ

end Ref

end SSA
