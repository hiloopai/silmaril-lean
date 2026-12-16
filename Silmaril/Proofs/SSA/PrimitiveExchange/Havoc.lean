module

public import Silmaril.SSA.PrimitiveExchange.Defs
import Silmaril.Proofs.SSA.PrimitiveExchange.Model

public section

namespace SSA.PrimitiveExchange.Proofs

open Nom Ref SepAlg

variable {Γ : Ctx sig} {z : sig.LTy} {L : LTyR model Γ z} {P Q : Assn model Γ} {k : Op}

theorem precise_subsingleton {A : Set State}
    (hp : ∀ {u p v q w}, Join u p w → Join v q w → p ∈ A → q ∈ A → u = v) :
    A.Subsingleton := by
  intro p h q j
  exact hp (w := ⟨p.balance + q.balance⟩) rfl (Int.add_comm _ _) j h

theorem precise_exact (h : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate) (γ : model.env Γ) :
    (Q.sat γ).Subsingleton :=
  precise_subsingleton (fun a b hp hq => (h γ (a₁ := PUnit.unit) (a₂ := PUnit.unit) a b hp hq).2)

theorem havoc_id (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (h : P.Entails (Q.star .top)) (r : RTm model Γ z .reg) :
    AgreeReg (RTm.havoc Q r) r P :=
  (AgreeReg.exhaleInhale equivariant noInvent w1 (precise_exact hd) r).conseq h

private theorem keep {A B : Assn model Γ} : (A.star (B.star .top)).Entails (B.star .top) := by
  rintro γ w ⟨_, _, _, ⟨b, _, hb, _, _⟩, _⟩
  exact ⟨b, ⟨w.balance - b.balance⟩, hb, Set.mem_univ _, by change _ + (_ - _) = _; omega⟩

theorem commute_havoc (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (v : Tm sig .pure Γ (sig.esrc k)) (e : Tm sig .pure Γ (spec k).G)
    (h : P.Entails ((Q.star ((spec k).preAt v e)).star .top))
    (r : RTm model (sig.etrg k :: Γ) z .reg) :
    AgreeReg (RTm.havoc Q (.op k v r)) (.op k v (RTm.havoc Q.wk r)) P := by
  have j : AgreeReg (RTm.havoc Q.wk r) r (((spec k).postAt v e).star (Q.star .top).wk) :=
    (AgreeReg.exhaleInhale equivariant noInvent w1 (P := Q.wk (A := sig.etrg k))
      (fun γ => precise_exact hd γ.1) r).conseq
      (keep (B := Q.wk))
  have p := AgreeReg.op equivariant noInvent w1 (spec k) (specs_valid k) e
    (F := Q.star .top) (v := v) (v' := v) (fun _ => rfl) j
  have h' : P.Entails (((spec k).preAt v e).star (Q.star .top)) := by
    intro γ w hw
    obtain ⟨_, f, ⟨q, o, hq, ho, a⟩, hf, b⟩ := h γ hw
    obtain ⟨t, c, d⟩ := join_assoc (join_comm a) b
    exact ⟨o, t, ho, ⟨q, f, hq, hf, c⟩, d⟩
  exact (havoc_id hd (fun γ w hw => keep γ (h' γ hw)) _).trans (p.conseq h').symm

theorem havoc_past (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (v : Tm sig .pure Γ (sig.esrc k)) (h : P.Entails (Q.star .top))
    (r : RTm model (sig.etrg k :: Γ) z .reg) :
    AgreeReg (RTm.havoc Q (.op k v (RTm.havoc Q.wk r))) (.op k v (RTm.havoc Q.wk r)) P :=
  havoc_id hd h _

end SSA.PrimitiveExchange.Proofs
