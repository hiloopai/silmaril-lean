module

public import Silmaril.Logic.Temporal.TLA.Data.Tagged.TLC.Defs
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Functions.Thms
import Silmaril.Proofs.Logic.Temporal.TLA.Data.Tagged.TLC

/-! Laws for the mathematical `:>` and `@@` graphs of the pinned `TLC` module. -/

public section

namespace Silmaril.Logic.Temporal.TLA.Data.Tagged

universe u

namespace Graph

variable {g h k : Graph.{u}} {x y : Value.{u}}

/-! ### `d :> e` -/

@[simp] theorem domain_singleton (d e : Value.{u}) : (singleton d e).domain = SetData.enum [d] := by
  simp [singleton]

open Classical in
theorem lookup_singleton (d e x : Value.{u}) :
    (singleton d e).lookup x = if x = d then some e else none :=
  TLCProofs.lookup_singleton d e x

/-! ### `f @@ g` -/

@[simp] theorem domain_overlay (g h : Graph.{u}) : (overlay g h).domain = g.domain.union h.domain := by
  simp [overlay]

/-- The left operand has priority: its lookup if defined, else the right one. -/
theorem lookup_overlay (g h : Graph.{u}) (x : Value.{u}) :
    (overlay g h).lookup x = (g.lookup x).or (h.lookup x) :=
  TLCProofs.lookup_overlay g h x

/-- A key of the left operand, whether or not the right operand shares it. -/
theorem lookup_overlay_of_mem_left (hx : g.domain.mem x) : (overlay g h).lookup x = g.lookup x := by
  obtain ⟨y, hy⟩ := mem_domain.mp hx
  simp [lookup_overlay, lookup_eq_some.mpr hy]

/-- A key outside the left operand, including one outside both domains. -/
theorem lookup_overlay_of_not_mem_left (hx : ¬ g.domain.mem x) :
    (overlay g h).lookup x = h.lookup x := by
  simp [lookup_overlay, lookup_eq_none.mpr hx]

theorem relates_overlay : (overlay g h).relates x y ↔ g.relates x y ∨ (¬ g.domain.mem x ∧ h.relates x y) :=
  TLCProofs.relates_overlay

open Classical in
/-- The pinned body `[x \in DOMAIN f \cup DOMAIN g |-> IF x \in DOMAIN f THEN f[x] ELSE g[x]]`,
for every policy on missing application keys. The policy is never reached. -/
theorem overlay_reference (unspecified : Unspecified.{u}) (g h : Graph.{u}) :
    overlay g h = ofFn (g.domain.union h.domain) fun x =>
      if g.domain.mem x then Value.apply unspecified (.function g) x
      else Value.apply unspecified (.function h) x :=
  TLCProofs.overlay_reference unspecified g h

/-! ### Algebra -/

theorem overlay_assoc (g h k : Graph.{u}) : overlay (overlay g h) k = overlay g (overlay h k) :=
  ext fun x => by simp [lookup_overlay, Option.or_assoc]

theorem overlay_self (g : Graph.{u}) : overlay g g = g :=
  ext fun x => by simp [lookup_overlay]

/-- A graph with an empty domain is a left identity. -/
theorem overlay_of_domain_empty_left (hg : g.domain = SetData.empty) : overlay g h = h :=
  ext fun x => by simp [lookup_overlay, TLCProofs.lookup_eq_none_of_domain_empty hg]

/-- A graph with an empty domain is a right identity. -/
theorem overlay_of_domain_empty_right (hh : h.domain = SetData.empty) : overlay g h = g :=
  ext fun x => by simp [lookup_overlay, TLCProofs.lookup_eq_none_of_domain_empty hh]

/-- A right operand whose keys all belong to the left operand is ignored. -/
theorem overlay_of_subset (hs : ∀ x, h.domain.mem x → g.domain.mem x) : overlay g h = g :=
  TLCProofs.overlay_of_subset hs

/-- The operands commute when their domains are disjoint. -/
theorem overlay_comm_of_disjoint (hd : ∀ x, g.domain.mem x → ¬ h.domain.mem x) :
    overlay g h = overlay h g :=
  TLCProofs.overlay_comm_of_disjoint hd

end Graph

end Silmaril.Logic.Temporal.TLA.Data.Tagged
