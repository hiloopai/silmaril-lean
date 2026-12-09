module

public import Silmaril.Automata.MaurerInstitution.Reasoning.Defs
import Silmaril.Proofs.Automata.MaurerInstitution.Reasoning

/-! Composing triples, borrowing consequence, and least sufficient tables. -/

public section

namespace Silmaril.Automata.MaurerInstitution

open CategoryTheory Silmaril.Semantics

variable {A : Sig} {R : Type}

theorem sat_exact_append (M : Model R A) {p q r v w xs ys}
    (h : Sat M (.exact p v xs q)) (k : Sat M (.exact q w ys r)) :
    Sat M (.exact p (v ++ w) (xs ++ ys) r) :=
  Proofs.Automata.MaurerInstitution.sat_exact_append M h k

/-- The Hoare sequencing rule as semantic consequence in every room. -/
theorem entails_exact_append (p q r : A.Pred) (v w : List A.base.Lb) (xs ys : List R) :
    (room R A).Entails {Sen.exact p v xs q, Sen.exact q w ys r}
      (Sen.exact p (v ++ w) (xs ++ ys) r) :=
  fun M h => sat_exact_append M.as (h _ (Set.mem_insert _ _))
    (h _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

/-- Every state-only model has a Boolean expansion with constant readout. -/
theorem forgetReplies_expansive :
    (observations (fun _ : Bool => ())).ModelExpansive := by
  intro sig M
  exact ⟨Discrete.mk (M.as.observe (fun _ => false)), rfl⟩

theorem forgetReplies_entails_iff (Γ : Set (Sen Unit A)) (φ : Sen Unit A) :
    (room Unit A).Entails Γ φ ↔
      (room Bool A).Entails (Sen.pull (fun _ => ()) '' Γ) (φ.pull (fun _ => ())) :=
  (observations (fun _ : Bool => ())).entails_iff forgetReplies_expansive A Γ φ

theorem computer_triple_requests (C : MaurerUB.Computer) (p q : C.State → Prop)
    (w : List C.Op) :
    Sat (partialComputer C) (.triple p w q) ↔ MaurerWP.Satisfies C.step (requests p w q) :=
  Proofs.Automata.MaurerInstitution.triple_requests C.step _ p q w

/-- Interpret a room sentence as strict WP requests with a reply test. -/
theorem machine_check_requests (H : MaurerUB.Machine) (p q : H.State → Prop)
    (w : List H.A) (k : List Bool → Prop) :
    Sat (partialMachine H) (.check p w k q) ↔
      MaurerWP.Partial.SatisfiesWithReplies H (requests p w q) (fun _ _ => k) :=
  Proofs.Automata.MaurerInstitution.machine_check_requests H p q w k

/-- Below the reference, the accepted tables form an interval when the
reference passes. Otherwise none of its submodels passes. -/
theorem computer_check_iff (C : MaurerUB.Computer) {m : MaurerWP.Model C.Op C.State}
    (h : MaurerWP.Submodel m C.step) (p q : C.State → Prop) (w : List C.Op) (k : List Unit → Prop) :
    Sat (partialComputer (C.withStep m)) (.check p w k q) ↔
      Sat (partialComputer C) (.check p w k q) ∧
        MaurerWP.Submodel (C.least (requests p w q)).step m :=
  Proofs.Automata.MaurerInstitution.computer_check_iff C h p q w k

/-- For action specifications the interval consists of operation tables.
Aliases share entries even when the specification checks every reply. -/
theorem machine_check_iff (H : MaurerUB.Machine) {m : MaurerWP.Model H.computer.Op H.State}
    (h : MaurerWP.Submodel m H.computer.step) (p q : H.State → Prop) (w : List H.A)
    (k : List Bool → Prop) :
    Sat (partialMachine (H.withStep m)) (.check p w k q) ↔
      Sat (partialMachine H) (.check p w k q) ∧
        MaurerWP.Submodel (H.least (requests p w q)).computer.step m :=
  Proofs.Automata.MaurerInstitution.machine_check_iff H h p q w k

/-! Maurer category morphisms preserve and reflect UB. To pull back a
target guarantee, pull back its predicates and use the source word. -/

theorem computer_triple_hom {C D : MaurerUB.Computer} (f : MaurerUB.Computer.Hom C D)
    (p q : D.State → Prop) (w : List C.Op)
    (h : Sat (partialComputer D) (.triple p (w.map f.op) q)) :
    Sat (partialComputer C) (.triple (p ∘ f.state) w (q ∘ f.state)) :=
  Proofs.Automata.MaurerInstitution.computer_triple_hom f p q w h

theorem machine_check_hom {H K : MaurerUB.Machine} (f : MaurerUB.Machine.Hom H K)
    (p q : K.State → Prop) (w : List H.A) (k : List Bool → Prop)
    (h : Sat (partialMachine K) (.check p (w.map f.action) k q)) :
    Sat (partialMachine H) (.check (p ∘ f.toHom.state) w k (q ∘ f.toHom.state)) :=
  Proofs.Automata.MaurerInstitution.machine_check_hom f p q w k h

end Silmaril.Automata.MaurerInstitution
