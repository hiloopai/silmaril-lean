module

public import Silmaril.Prelude.Cellwise.Agreement.Defs
import Silmaril.Proofs.Prelude.Cellwise.Agreement.Basic

@[expose] public section

namespace Silmaril.Cellwise

open Silmaril.Proofs.Prelude.Cellwise.Agreement

universe u

variable {α : Type u}

theorem agreeOn_refl (region : Set Nat) (point : Point α) : AgreeOn region point point :=
  Silmaril.Proofs.Prelude.Cellwise.Agreement.agreeOn_refl region point

theorem agreeOn_symm {region : Set Nat} {left right : Point α} :
    AgreeOn region left right → AgreeOn region right left := Silmaril.Proofs.Prelude.Cellwise.Agreement.agreeOn_symm

theorem agreeOn_trans {region : Set Nat} {left middle right : Point α} :
    AgreeOn region left middle → AgreeOn region middle right → AgreeOn region left right :=
  Silmaril.Proofs.Prelude.Cellwise.Agreement.agreeOn_trans

theorem agreeOn_union {left right : Point α} {a b : Set Nat} :
    AgreeOn (a ∪ b) left right ↔ AgreeOn a left right ∧ AgreeOn b left right :=
  Silmaril.Proofs.Prelude.Cellwise.Agreement.agreeOn_union

theorem agreeOn_mono {left right : Point α} {small large : Set Nat}
    (h : small ⊆ large) (agreement : AgreeOn large left right) :
    AgreeOn small left right := Silmaril.Proofs.Prelude.Cellwise.Agreement.agreeOn_mono h agreement

theorem agreeOn_range_empty (left right : Point α) (start : Nat) :
    AgreeOn (Range start start) left right := Silmaril.Proofs.Prelude.Cellwise.Agreement.agreeOn_range_empty left right start

theorem agreeOn_range_split (left right : Point α) (start middle stop : Nat)
    (h₁ : start ≤ middle) (h₂ : middle ≤ stop) :
    AgreeOn (Range start stop) left right ↔
      AgreeOn (Range start middle) left right ∧ AgreeOn (Range middle stop) left right :=
  Silmaril.Proofs.Prelude.Cellwise.Agreement.agreeOn_range_split left right start middle stop h₁ h₂

theorem agreeOn_range_adjacent (left right : Point α) (start middle stop : Nat) :
    start ≤ middle → middle ≤ stop →
    AgreeOn (Range start middle) left right → AgreeOn (Range middle stop) left right →
      AgreeOn (Range start stop) left right :=
  Silmaril.Proofs.Prelude.Cellwise.Agreement.agreeOn_range_adjacent left right start middle stop

theorem agreeOn_range_of_le (left right : Point α) {start stop : Nat} (h : stop ≤ start) :
    AgreeOn (Range start stop) left right := Silmaril.Proofs.Prelude.Cellwise.Agreement.agreeOn_range_of_le left right h

theorem agreeOn_restrict_iff {region : Set Nat} {left right : Point α} :
    AgreeOn region left right ↔ restrict region left = restrict region right :=
  Silmaril.Proofs.Prelude.Cellwise.Agreement.agreeOn_restrict_iff

theorem subOn_refl (region : Set Nat) (point : Point α) : SubOn region point point :=
  Silmaril.Proofs.Prelude.Cellwise.Agreement.subOn_refl region point

theorem subOn_trans {region : Set Nat} {left middle right : Point α} :
    SubOn region left middle → SubOn region middle right → SubOn region left right :=
  Silmaril.Proofs.Prelude.Cellwise.Agreement.subOn_trans

theorem sameDefinedOn_refl (region : Set Nat) (point : Point α) :
    SameDefinedOn region point point := Silmaril.Proofs.Prelude.Cellwise.Agreement.sameDefinedOn_refl region point

theorem sameDefinedOn_symm {region : Set Nat} {left right : Point α} :
    SameDefinedOn region left right → SameDefinedOn region right left := Silmaril.Proofs.Prelude.Cellwise.Agreement.sameDefinedOn_symm

theorem sameDefinedOn_trans {region : Set Nat} {left middle right : Point α} :
    SameDefinedOn region left middle → SameDefinedOn region middle right →
      SameDefinedOn region left right := Silmaril.Proofs.Prelude.Cellwise.Agreement.sameDefinedOn_trans

theorem agreeOn_of_sameDefinedOn_overlap {region : Set Nat} {left right : Point α}
    (hs : SameDefinedOn region left right) (ho : OverlapAgreesOn region left right) :
    AgreeOn region left right := Silmaril.Proofs.Prelude.Cellwise.Agreement.agreeOn_of_sameDefinedOn_overlap hs ho

theorem agreeOn_univ_iff_eq {left right : Point α} :
    AgreeOn Set.univ left right ↔ left = right := Silmaril.Proofs.Prelude.Cellwise.Agreement.agreeOn_univ_iff_eq

theorem agreeOn_iff_singleton_restrictions {region : Set Nat} {left right : Point α} :
    AgreeOn region left right ↔ ∀ i, i ∈ region → AgreeOn ({i} : Set Nat) left right :=
  Silmaril.Proofs.Prelude.Cellwise.Agreement.agreeOn_iff_singleton_restrictions

theorem agreeOn_of_compatibleOn_sameDefined {region : Set Nat} {left right : Point α}
    (hs : SameDefinedOn region left right) (hc : CompatibleOn region left right) :
    AgreeOn region left right := Silmaril.Proofs.Prelude.Cellwise.Agreement.agreeOn_of_compatibleOn_sameDefined hs hc

theorem agreeOn_of_compatibleOn_total {region : Set Nat} {left right : Point α}
    (hc : CompatibleOn region left right) (tl : TotalOn region left) (tr : TotalOn region right) :
    AgreeOn region left right := Silmaril.Proofs.Prelude.Cellwise.Agreement.agreeOn_of_compatibleOn_total hc tl tr

theorem agreeOn_of_refinesOnSameSupport {region : Set Nat} {left right : Point α}
    (h : RefinesOnSameSupport region left right) (reverse : SubOn region right left) :
    AgreeOn region left right := Silmaril.Proofs.Prelude.Cellwise.Agreement.agreeOn_of_refinesOnSameSupport h reverse

theorem agreeOn_iff_subOn_of_deterministic {region : Set Nat} {left right : Point α}
    (dl : Deterministic left) (dr : Deterministic right)
    (hs : SameDefinedOn region left right) :
    AgreeOn region left right ↔ SubOn region left right :=
  Silmaril.Proofs.Prelude.Cellwise.Agreement.agreeOn_iff_subOn_of_deterministic dl dr hs

theorem agreeOn_singleton_iff {left right : Point α} {i : Nat} :
    AgreeOn ({i} : Set Nat) left right ↔ left i = right i := Silmaril.Proofs.Prelude.Cellwise.Agreement.agreeOn_singleton_iff

theorem agreeOn_iff_mutual_subOn {region : Set Nat} {left right : Point α} :
    AgreeOn region left right ↔ SubOn region left right ∧ SubOn region right left :=
  Silmaril.Proofs.Prelude.Cellwise.Agreement.agreeOn_iff_mutual_subOn

theorem sameDefinedOn_iff_sameActualSupport {region : Set Nat} {left right : Point α} :
    SameDefinedOn region left right ↔ SameActualSupportOn region left right :=
  Silmaril.Proofs.Prelude.Cellwise.Agreement.sameDefinedOn_iff_sameActualSupport

theorem refinesOnSameSupport_iff_subOn_sameActualSupport {region : Set Nat}
    {left right : Point α} :
    RefinesOnSameSupport region left right ↔
      SubOn region left right ∧ SameActualSupportOn region left right :=
  Silmaril.Proofs.Prelude.Cellwise.Agreement.refinesOnSameSupport_iff_subOn_sameActualSupport

theorem agreeOn_iff_sameDefinedOn_onDefinedLeft {region : Set Nat} {left right : Point α} :
    AgreeOn region left right ↔
      SameDefinedOn region left right ∧ OnDefinedLeft region left right :=
  Silmaril.Proofs.Prelude.Cellwise.Agreement.agreeOn_iff_sameDefinedOn_onDefinedLeft

theorem onDefinedLeft_iff_overlapAgreesOn_actualSupportSubOn
    {region : Set Nat} {left right : Point α} :
    OnDefinedLeft region left right ↔
      OverlapAgreesOn region left right ∧ ActualSupportSubOn region left right :=
  Silmaril.Proofs.Prelude.Cellwise.Agreement.onDefinedLeft_iff_overlapAgreesOn_actualSupportSubOn

theorem agreeOn_iff_sameDefinedOn_overlapAgreesOn {region : Set Nat}
    {left right : Point α} :
    AgreeOn region left right ↔
      SameDefinedOn region left right ∧ OverlapAgreesOn region left right :=
  Silmaril.Proofs.Prelude.Cellwise.Agreement.agreeOn_iff_sameDefinedOn_overlapAgreesOn

theorem agreeOn_iff_sameDefinedOn_mutual_subOn {region : Set Nat}
    {left right : Point α} :
    AgreeOn region left right ↔
      SameDefinedOn region left right ∧ SubOn region left right ∧ SubOn region right left :=
  Silmaril.Proofs.Prelude.Cellwise.Agreement.agreeOn_iff_sameDefinedOn_mutual_subOn

theorem onDefinedLeft_iff_subOn_of_deterministic {region : Set Nat}
    {left right : Point α} (dr : Deterministic right) :
    OnDefinedLeft region left right ↔ SubOn region left right :=
  Silmaril.Proofs.Prelude.Cellwise.Agreement.onDefinedLeft_iff_subOn_of_deterministic dr

theorem overlapAgreesOn_iff_subOn_of_actualSupportSubOn_of_deterministic
    {region : Set Nat} {left right : Point α} (dr : Deterministic right)
    (hs : ActualSupportSubOn region left right) :
    OverlapAgreesOn region left right ↔ SubOn region left right :=
  Silmaril.Proofs.Prelude.Cellwise.Agreement.overlapAgreesOn_iff_subOn_of_actualSupportSubOn_of_deterministic dr hs

theorem refinesOnSameSupport_iff_agreeOn_of_deterministic
    {region : Set Nat} {left right : Point α}
    (dl : Deterministic left) (dr : Deterministic right) :
    RefinesOnSameSupport region left right ↔ AgreeOn region left right :=
  Silmaril.Proofs.Prelude.Cellwise.Agreement.refinesOnSameSupport_iff_agreeOn_of_deterministic dl dr

theorem subOn_union {a b : Set Nat} {left right : Point α} :
    SubOn (a ∪ b) left right ↔ SubOn a left right ∧ SubOn b left right :=
  Silmaril.Proofs.Prelude.Cellwise.Agreement.subOn_union

theorem sameDefinedOn_union {a b : Set Nat} {left right : Point α} :
    SameDefinedOn (a ∪ b) left right ↔ SameDefinedOn a left right ∧ SameDefinedOn b left right :=
  Silmaril.Proofs.Prelude.Cellwise.Agreement.sameDefinedOn_union

theorem optionPoint_some_mem_iff {point : Point α} {i : Nat} {x : α} :
    some x ∈ optionPoint point i ↔ x ∈ point i := Silmaril.Proofs.Prelude.Cellwise.Agreement.optionPoint_some_mem_iff

theorem optionPoint_none_mem_iff {point : Point α} {i : Nat} :
    none ∈ optionPoint point i ↔ ¬(point i).Nonempty := Silmaril.Proofs.Prelude.Cellwise.Agreement.optionPoint_none_mem_iff

theorem sameDeclaredFootprint_not_sameActualSupport :
    ∃ (region : Set Nat) (left right : Point Bool),
      SameDeclaredFootprint region region ∧ ¬SameActualSupportOn region left right :=
  Silmaril.Proofs.Prelude.Cellwise.Agreement.sameDeclaredFootprint_not_sameActualSupport

theorem sameActualSupport_not_agree :
    ∃ (region : Set Nat) (left right : Point Bool),
      SameActualSupportOn region left right ∧ ¬AgreeOn region left right :=
  Silmaril.Proofs.Prelude.Cellwise.Agreement.sameActualSupport_not_agree

theorem byteAgreeOn_iff_mutual_subOn {region : Set Nat} {left right : BytePoint} :
    ByteAgreeOn region left right ↔ ByteSubOn region left right ∧ ByteSubOn region right left :=
  agreeOn_iff_mutual_subOn

theorem agreeOnRange_split (left right : Point α) (start middle stop : Nat)
    (h₁ : start ≤ middle) (h₂ : middle ≤ stop) :
    AgreeOnRange start stop left right ↔
      AgreeOnRange start middle left right ∧ AgreeOnRange middle stop left right :=
  agreeOn_range_split left right start middle stop h₁ h₂

theorem product_eq_without_agreement :
    ∃ (p r : Point Bool) (q : Point Unit),
      product p q = product r q ∧ ¬ AgreeOn ({0} : Set Nat) p r :=
  Silmaril.Proofs.Prelude.Cellwise.Agreement.product_eq_without_agreement

end Silmaril.Cellwise
