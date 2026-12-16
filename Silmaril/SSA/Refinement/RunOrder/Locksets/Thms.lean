module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.LawsRuns.Thms
import Silmaril.Proofs.SSA.Refinement.RunOrder.Locksets

/-!
# Partial posts that can be strengthened on SC runs

Neel Krishnaswami, *ssa-v2*, plan §9, decision 69 at `259dd308`.
These independent results use his designated calculus at `311db28d`.
-/

public section

namespace SSA.Refinement.RunOrder.Locksets

open Designated.Ref Designated.SC Nom SepAlg
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W}
  {T : ThrModel I.toInterpretation N} {l : S.LTy} {D : Finset A}
  {c : T.Tr (I.lab l)} {q : LPart A W T.Fml} {Q : PostL T l} {H : Set (LPart A W T.Fml)}

/-- On an input admitting a run triple, every valid partial post can be
strengthened by `H` exactly when every outbox result satisfies `H` at
every reset of the entry lockset. The criterion imposes no test at unreachable exits. -/
theorem uniform_iff (h : ValidP Q D c q) :
    (∀ P : PostL T l, ValidP P D c q → ValidP (fun x => P x ∩ H) D c q) ↔
      Pool.ValidRuns I.Mt T.sem (fun _ => {y | ∀ O, (y.2, q.2.set O) ∈ H})
        (fun _ => ∅) D c q.1 :=
  Proofs.uniform_iff h

/-- It suffices to restore the pool part and check `H` at every reset of
the input token. Different runs may return different values. -/
theorem unchanged (h : ValidP Q D c q)
    (same : Pool.ValidRuns I.Mt T.sem (fun _ => {y | y.2 = q.1}) (fun _ => ∅) D c q.1)
    (reset : ∀ O, (q.1, q.2.set O) ∈ H) : ValidP (fun x => Q x ∩ H) D c q :=
  Proofs.unchanged h same reset

/-- Framed read-only strengthening from a return-part guarantee on
the strengthened inputs. The added assertion need only allow resets
there. Neither a single return value nor a termination proof is required. -/
theorem region {Γ : Ctx S} {ξ : Comp Γ} {r : CTm T Γ ξ l .reg}
    {L : LTyR T.parts Γ l} {P F' F : CAssn T Γ} (hw : NomSepAlg.W1 A W)
    (valid : (scRuns T).ValidReg L r P)
    (same : ∀ γ : I.env Γ, ∀ q ∈ (P.and F').sat γ, ∀ D : Finset A, supp γ ⊆ D → supp q.1 ⊆ D →
      Pool.ValidRuns I.Mt T.sem (fun _ => {y | y.2 = q.1}) (fun _ => ∅) D (r.den γ) q.1)
    (reset : ∀ γ : I.env Γ, ∀ q ∈ (P.and F').sat γ, ∀ O, (q.1, q.2.set O) ∈ F'.sat γ)
    (φ : Fx) : (scRuns T).ValidReg (((L.and F').star F).seq φ) r ((P.and F').star F) :=
  Proofs.region hw valid same reset φ

end SSA.Refinement.RunOrder.Locksets
