module

public import Silmaril.SSA.PrimitiveExchange.Typing.Thms
import Silmaril.Proofs.SSA.PrimitiveExchange.Model
import Silmaril.Proofs.SSA.PrimitiveExchange.Rules
import Silmaril.Proofs.SSA.PrimitiveExchange.Heap
import Silmaril.Proofs.SSA.PrimitiveExchange.Havoc
import Silmaril.Proofs.SSA.PrimitiveExchange.Swap

/-! Primitive independence without region locality or exchange.
New results on Neel Krishnaswami’s λ_lab. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.PrimitiveExchange

open Nom Ref SepAlg

/-- Support distributes over joins. -/
theorem w1 : NomSepAlg.W1 ℕ State :=
  Proofs.w1

/-- Fresh renamings preserve compatibility. -/
theorem w2 : NomSepAlg.W2 ℕ State :=
  Proofs.w2

/-- (I0) Every real step is defined with a nonempty outcome set. -/
theorem nonempty (k : Op) (w : State) : (steps k w).Nonempty :=
  Proofs.nonempty k w

/-- (I2) Every primitive satisfies its specification in every frame. -/
theorem specs_valid (k : Op) : (specs.sp k).Valid (specs.fresh k) :=
  Proofs.specs_valid k

/-- (I5) Nonfresh actions have representatives with no bound names. -/
theorem ordinary {k : Op} (hk : k ≠ .alloc) {w : State}
    {o : Res ℕ (TyDen base (sig.etrg k) × State)} (ho : o ∈ steps k w) :
    ∃ x v, o = Res.mk ∅ (x,v) ∧ supp (𝔸 := ℕ) x = ∅ ∧ (footprint k = Set.univ ∨ v = w) :=
  Proofs.ordinary hk ho

/-- Permuting names preserves the steps. -/
theorem equivariant : machine.Equivariant :=
  Proofs.equivariant

/-- (I8) Steps cannot introduce free names. -/
theorem noInvent : machine.NoInvent :=
  Proofs.noInvent

/-- Swapping two commands preserves both returned bits and the final state. -/
theorem edge_swap {a b : Cmd} {x y : Bit} {w u v : Int}
    (h : edge a x w u) (j : edge b y u v) : ∃ t, edge b y w t ∧ edge a x t v :=
  Proofs.edge_swap h j

variable {k l : Op} {Γ : Ctx sig} {z : sig.LTy} {P Q : Assn model Γ}

/-- (I6) Reading is read-only. -/
theorem readOnly : model.ReadOnly Op.read :=
  Proofs.readOnly

/-- (I7) All four heap actions are deterministic modulo name binding. -/
theorem heap_det (hk : k = .read ∨ k = .write ∨ k = .free ∨ k = .alloc) : model.Deterministic k :=
  Proofs.heap_det hk

/-- (I3)–(I5) Each registered equation is valid, including both triples. -/
theorem rules_valid (L : LTyR model Γ z) (r s : RTm model Γ z .reg) (P : Assn model Γ)
    (h : specs.ax L r s P) : EqReg L r s P :=
  Proofs.rules_valid L r s P h

/-- Precision (§5.1) implies strict exactness in this algebra. -/
theorem precise_subsingleton {A : Set State}
    (hp : ∀ {u p v q w}, Join u p w → Join v q w → p ∈ A → q ∈ A → u = v) :
    A.Subsingleton :=
  Proofs.precise_subsingleton hp

/-- Havoc on a precise footprint already present preserves all observations. -/
theorem havoc_id (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (h : P.Entails (Q.star .top)) (r : RTm model Γ z .reg) :
    AgreeReg (RTm.havoc Q r) r P :=
  Proofs.havoc_id hd h r

/-- Agreement for commute-havoc, even when the action frees. -/
theorem commute_havoc (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (v : Tm sig .pure Γ (sig.esrc k)) (e : Tm sig .pure Γ (spec k).G)
    (h : P.Entails ((Q.star ((spec k).preAt v e)).star .top))
    (r : RTm model (sig.etrg k :: Γ) z .reg) :
    AgreeReg (RTm.havoc Q (.op k v r)) (.op k v (RTm.havoc Q.wk r)) P :=
  Proofs.commute_havoc hd v e h r

/-- The earlier havoc is redundant on any state providing the footprint. -/
theorem havoc_past (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (v : Tm sig .pure Γ (sig.esrc k)) (h : P.Entails (Q.star .top))
    (r : RTm model (sig.etrg k :: Γ) z .reg) :
    AgreeReg (RTm.havoc Q (.op k v (RTm.havoc Q.wk r))) (.op k v (RTm.havoc Q.wk r)) P :=
  Proofs.havoc_past hd v h r

/-- The §4.7 equation holds for every pair and any typed left side.
Weakening and the swap keep arguments and results in their original slots. -/
theorem commute {Γ : Ctx sig} {z : sig.LTy} {L : LTyR model Γ z} {P : Assn model Γ}
    (v : Tm sig .pure Γ (sig.esrc k)) (u : Tm sig .pure Γ (sig.esrc l))
    (r : RTm model (sig.etrg l :: sig.etrg k :: Γ) z .reg)
    (ht : TypReg L (.op k v (.op l (u.ren Ren.wk) r)) P) :
    EqReg L (.op k v (.op l (u.ren Ren.wk) r))
      (.op l u (.op k (v.ren Ren.wk) (r.ren Ren.swap))) P :=
  Proofs.commute v u r ht

variable {X : Type} [Nominal ℕ X] (a : model.ty (sig.esrc k)) (b : model.ty (sig.esrc l))

/-- All real primitives commute before any finitely supported continuation
on every state. This includes faults and divergence in the continuation. -/
theorem i3 {D : Finset ℕ} (d : model.ty (sig.etrg k) × model.ty (sig.etrg l) → model.T X)
    (hd : FunSupports (↑D : Set ℕ) d) (w : State) :
    model.M.out (Tree.bind (model.act k a) fun x => Tree.bind (model.act l b) fun y => d (x, y)) w =
    model.M.out (Tree.bind (model.act l b) fun y => Tree.bind (model.act k a) fun x => d (x, y)) w :=
  Proofs.i3 a b d hd w

end SSA.PrimitiveExchange
