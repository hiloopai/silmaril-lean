module

public import Silmaril.SSA.ExecutionComparison.Exchange.Defs
import Silmaril.Proofs.SSA.ExecutionComparison.Exchange.Local
import Silmaril.Proofs.SSA.ExecutionComparison.Exchange.Syntax
import Silmaril.Proofs.SSA.ExecutionComparison.Exchange.Transfer

public section

namespace SSA.ExecutionComparison.Exchange.Proofs

open Nom Ref PrimitiveExchange
variable {Γ Δ : Ctx sig} {l k : sig.LTy} {p : sig.CTy} {A : sig.Ty}

open SepAlg

theorem sound {j : Judg I grades} (d : Der shared grades j) : j.Valid :=
  Der.sound equiv names w1 w2 valid (fun _ _ _ _ e => e.1) d

theorem separating {j : Judg I grades} (d : Der shared grades j) : (judge j).Valid :=
  Der.sound equivariant noInvent w1 w2 specs_valid (fun _ _ _ _ e => e) (transfer d)

private theorem progress (k : Op) (w : State) : (returns k w).Nonempty := by
  cases k <;> try exact nonempty _ w
  exact Set.singleton_nonempty _

theorem independence {k f : Op} {X : Type} [Nominal ℕ X]
    (a : I.ty (sig.esrc k)) (b : I.ty (sig.esrc f)) {D : Finset ℕ}
    (d : I.ty (sig.etrg k) × I.ty (sig.etrg f) → I.T X)
    (hd : FunSupports (↑D : Set ℕ) d) (w : State) :
    I.M.out (Tree.bind (I.act k a) fun x => Tree.bind (I.act f b) fun y => d (x,y)) w =
    I.M.out (Tree.bind (I.act f b) fun y => Tree.bind (I.act k a) fun x => d (x,y)) w := by
  have he : I.M.Equivariant := Machine.withGhost_equivariant equiv
  have hl (i : Op) (u : I.ty (sig.esrc i)) : LocalOutcomes.Local I.M (I.act i u) Set.univ :=
    fun _ _ => LocalOutcomes.of_localAct he (Machine.localAct_base (localAct ⟨i,u⟩))
      (Option.some_ne_none _)
  have hn (i : Op) (u : I.ty (sig.esrc i)) (v : State) (_ : v ∈ Set.univ) :
      I.M.Diverges (I.act i u) v ∨ ∃ o, I.M.ExitsTo (I.act i u) v o := by
    obtain ⟨o, ho⟩ := progress i v
    exact .inr ⟨o, Machine.exitsTo_op_iff.mpr ⟨_, rfl, ho⟩⟩
  have e := LocalOutcomes.commute he (Machine.withGhost_noInvent names w1) w1
    (r := fun x y => d (x,y)) (Tree.supports_op (supp_supports (inst k a)))
    (Tree.supports_op (supp_supports (inst f b))) hd (hl k a) (hl f b) (hn k a) (hn f b)
  exact e w ⟨w, emp, Set.mem_univ _, Set.mem_univ _, join_emp w⟩ _ _ (join_emp w)

theorem registered {L : LTyR I Γ l} {P : Assn I Γ} {m : Mode} {ε : grades.E Γ}
    {r s : RTm I Γ l .reg} (ht : Der shared grades (.reg m L r P ε))
    (ha : AgreeReg r s P) (hr : Rule (pred P) (term r) (term s)) : shared.ax L r s P := by
  have t : TypReg L r P := fun γ => (sound ht γ).triple
  exact ⟨⟨validReg_none_iff.mpr t, validReg_none_iff.mpr (fun γ => (t γ).of_agree (ha γ)), ha⟩,
    rules_valid _ _ _ _ ⟨hr, fun γ => (separating ht γ).triple⟩⟩

theorem primitive {k f : Op} {L : LTyR I Γ l} {P : Assn I Γ} {m : Mode} {ε : grades.E Γ}
    (v : Tm sig .pure Γ (sig.esrc k)) (u : Tm sig .pure Γ (sig.esrc f))
    (r : RTm I (sig.etrg f :: sig.etrg k :: Γ) l .reg)
    (ht : Der shared grades (.reg m L (.op k v (.op f (u.ren Ren.wk) r)) P ε)) :
    shared.ax L (.op k v (.op f (u.ren Ren.wk) r))
      (.op f u (.op k (v.ren Ren.wk) (r.ren Ren.swap))) P := by
  apply registered ht
  · intro γ _ _ _ w _
    simp only [RTm.den, Model.val_ren, I.renEnv_wk (A := sig.etrg k) γ,
      I.renEnv_wk (A := sig.etrg f) γ, r.den_swap γ]
    exact independence (I.val v γ) (I.val u γ) _
      (funSupports_cont₂ r γ id id (fun _ _ => rfl) (fun _ _ => rfl)) w
  · simp only [term, term_ren]
    exact .commute v u (term r)

end SSA.ExecutionComparison.Exchange.Proofs
