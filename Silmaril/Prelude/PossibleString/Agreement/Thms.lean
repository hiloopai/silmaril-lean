module

public import Silmaril.Prelude.PossibleString.Agreement.Defs
import Silmaril.Proofs.Prelude.PossibleString.Agreement.Basic

@[expose] public section

namespace Silmaril.PossibleString

universe u

variable {α : Type u}

theorem agreeOn_refl (region : Set Nat) (point : Point α) : AgreeOn region point point :=
  Proofs.agreeOn_refl region point

theorem agreeOn_symm {region : Set Nat} {left right : Point α} :
    AgreeOn region left right → AgreeOn region right left := Proofs.agreeOn_symm

theorem agreeOn_trans {region : Set Nat} {left middle right : Point α} :
    AgreeOn region left middle → AgreeOn region middle right → AgreeOn region left right :=
  Proofs.agreeOn_trans

theorem agreeOn_union {left right : Point α} {a b : Set Nat} :
    AgreeOn (a ∪ b) left right ↔ AgreeOn a left right ∧ AgreeOn b left right :=
  Proofs.agreeOn_union

theorem agreeOn_mono {left right : Point α} {small large : Set Nat}
    (h : small ⊆ large) (agreement : AgreeOn large left right) :
    AgreeOn small left right := Proofs.agreeOn_mono h agreement

theorem agreeOn_range_empty (left right : Point α) (start : Nat) :
    AgreeOn (Range start start) left right := Proofs.agreeOn_range_empty left right start

theorem agreeOn_range_split (left right : Point α) (start middle stop : Nat)
    (h₁ : start ≤ middle) (h₂ : middle ≤ stop) :
    AgreeOn (Range start stop) left right ↔
      AgreeOn (Range start middle) left right ∧ AgreeOn (Range middle stop) left right :=
  Proofs.agreeOn_range_split left right start middle stop h₁ h₂

theorem agreeOn_range_adjacent (left right : Point α) (start middle stop : Nat) :
    start ≤ middle → middle ≤ stop →
    AgreeOn (Range start middle) left right → AgreeOn (Range middle stop) left right →
      AgreeOn (Range start stop) left right :=
  Proofs.agreeOn_range_adjacent left right start middle stop

theorem agreeOn_range_of_le (left right : Point α) {start stop : Nat} (h : stop ≤ start) :
    AgreeOn (Range start stop) left right := Proofs.agreeOn_range_of_le left right h

theorem agreeOn_restrict_iff {region : Set Nat} {left right : Point α} :
    AgreeOn region left right ↔ restrict region left = restrict region right :=
  Proofs.agreeOn_restrict_iff

theorem subOn_refl (region : Set Nat) (point : Point α) : SubOn region point point :=
  Proofs.subOn_refl region point

theorem subOn_trans {region : Set Nat} {left middle right : Point α} :
    SubOn region left middle → SubOn region middle right → SubOn region left right :=
  Proofs.subOn_trans

theorem sameDefinedOn_refl (region : Set Nat) (point : Point α) :
    SameDefinedOn region point point := Proofs.sameDefinedOn_refl region point

theorem sameDefinedOn_symm {region : Set Nat} {left right : Point α} :
    SameDefinedOn region left right → SameDefinedOn region right left := Proofs.sameDefinedOn_symm

theorem sameDefinedOn_trans {region : Set Nat} {left middle right : Point α} :
    SameDefinedOn region left middle → SameDefinedOn region middle right →
      SameDefinedOn region left right := Proofs.sameDefinedOn_trans

theorem agreeOn_of_sameDefinedOn_overlap {region : Set Nat} {left right : Point α}
    (hs : SameDefinedOn region left right) (ho : OverlapAgreesOn region left right) :
    AgreeOn region left right := Proofs.agreeOn_of_sameDefinedOn_overlap hs ho

theorem agreeOn_univ_iff_eq {left right : Point α} :
    AgreeOn Set.univ left right ↔ left = right := Proofs.agreeOn_univ_iff_eq

theorem agreeOn_iff_singleton_restrictions {region : Set Nat} {left right : Point α} :
    AgreeOn region left right ↔ ∀ i, i ∈ region → AgreeOn ({i} : Set Nat) left right :=
  Proofs.agreeOn_iff_singleton_restrictions

theorem agreeOn_of_compatibleOn_sameDefined {region : Set Nat} {left right : Point α}
    (hs : SameDefinedOn region left right) (hc : CompatibleOn region left right) :
    AgreeOn region left right := Proofs.agreeOn_of_compatibleOn_sameDefined hs hc

theorem agreeOn_of_compatibleOn_total {region : Set Nat} {left right : Point α}
    (hc : CompatibleOn region left right) (tl : TotalOn region left) (tr : TotalOn region right) :
    AgreeOn region left right := Proofs.agreeOn_of_compatibleOn_total hc tl tr

theorem agreeOn_of_refinesOnSameSupport {region : Set Nat} {left right : Point α}
    (h : RefinesOnSameSupport region left right) (reverse : SubOn region right left) :
    AgreeOn region left right := Proofs.agreeOn_of_refinesOnSameSupport h reverse

theorem agreeOn_iff_subOn_of_deterministic {region : Set Nat} {left right : Point α}
    (dl : Deterministic left) (dr : Deterministic right)
    (hs : SameDefinedOn region left right) :
    AgreeOn region left right ↔ SubOn region left right :=
  Proofs.agreeOn_iff_subOn_of_deterministic dl dr hs

theorem agreeOn_singleton_iff {left right : Point α} {i : Nat} :
    AgreeOn ({i} : Set Nat) left right ↔ left i = right i := Proofs.agreeOn_singleton_iff

theorem product_eq_without_agreement :
    ∃ (p r : Point Bool) (q : Point Unit),
      product p q = product r q ∧ ¬ AgreeOn ({0} : Set Nat) p r :=
  Proofs.product_eq_without_agreement

end Silmaril.PossibleString
