module

public import Silmaril.SSA.Krishnaswami.Conc.EffValid.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.Valid.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Run.Holds.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.Parts.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PiSafeNames.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PiSafe.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EffValid.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S}

variable (Es : EffSem I)

/-- The tree `c` is `π`-safe with the part of `q`, knowing `D`, for the exits of `L` at the labels
whose effect has `π`. -/
def EffAtRev (π : Pred) {l : S.LTy} (L : LTyR T.parts Γ l) (γ : I.env Γ) (D : Finset 𝔸)
    (c : T.Tr (I.lab l)) (q : LPart 𝔸 W T.Fml) : Prop :=
  I.Mt.PiSafeRev T.sem (Es.Ψ π) (thrGen π) (fun _ => postE L γ q.2 π) (fun _ => ∅) D c q.1

/-- The effect clause of `Γ | k : L ⊨ r : P ! δ`. -/
def CEffRegRev {l : S.LTy} (L : LTyR T.parts Γ l) (r : CTm T Γ l .reg) (P : CAssn T Γ) (δ : Fx) :
    Prop :=
  ∀ π : Pred, δ.has π → ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D →
    supp q.1 ⊆ D → EffAtRev Es π L γ D (r.den γ) q

/-- The effect clause of `Γ | k : L ⊨ t : M`: at each exit of `M`, with the effect of the exit. -/
def CEffLabRev {l k : S.LTy} (L : LTyR T.parts Γ l) (t : CTm T Γ l (.lab k))
    (M : LTyR T.parts Γ k) : Prop :=
  ∀ (π : Pred) (γ : I.env Γ) (e : I.lab k), (M.fx e).has π → ∀ q ∈ M.at γ e, ∀ D : Finset 𝔸,
    supp γ ∪ supp e ⊆ D → supp q.1 ⊆ D → EffAtRev Es π L γ D (t.den γ e) q

variable {Es}

section Laws

variable {l k k' : S.LTy} {L : LTyR T.parts Γ l} {π : Pred}

/-- At an exit the names of the part are known, if they are at the start. -/
theorem EffAtRev.names (hW1 : NomSepAlg.W1 𝔸 W) {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} (h : EffAtRev Es π L γ D c q) (hq : supp q.1 ⊆ D) :
    I.Mt.PiSafeRev T.sem (Es.Ψ π) (thrGen π)
      (fun D => {y | y ∈ postE L γ q.2 π ∧ supp y.2 ⊆ D}) (fun _ => ∅) D c q.1 :=
  Machine.PiSafeRev.conseq (Machine.PiSafeRev.names hW1 hq h) (fun _ => subset_rfl) fun _ _ hy => hy.1

end Laws

end Ref

end SSA
