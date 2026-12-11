module

public import Silmaril.Logic.Lem.Library.Strings.SetDisplay.Defs
import all Silmaril.Logic.Lem.Library.Strings.SetDisplay.Defs
import all Silmaril.Logic.Lem.Library.Strings.ListDisplay.Defs

/-! # The original Show and SetType arguments and finite enumeration -/

namespace Silmaril.Logic.Lem.Library.Strings.SetDisplay.Proofs
open Core Shallow Collections
set_option maxRecDepth 60000
variable (t : Surface.Target) (on : t = .hol ∨ t = .isabelle)
variable (δ : TyEnv 1) (d : Bool) (g : (δ 0).carrier → Bytes) (s : Input δ)
attribute [local irreducible] linked display client ListDisplay.aux Source.append

private theorem read : (display t on).apply δ d g s =
    123 :: Source.append t on ((ListDisplay.aux t on).apply δ g (enum δ s)) [125] := by
  rcases on with rfl | rfl <;> lem_rfl

private theorem method (b : Bool) :
    (client t on).apply δ (g, b) d s = (display t on).apply δ d g s := by
  rcases on with rfl | rfl <;> lem_rfl

attribute [local irreducible] prep enum Source.quote

public theorem display_eq : (display t on).apply δ d g s = format g (enum δ s) := by
  erw [read, ListDisplay.aux_eq t on δ g (enum δ s), Source.append_eq]
  rfl

public theorem client_eq : (client t on).apply δ = formatted δ := by
  funext p d s
  obtain ⟨g, b⟩ := p
  exact (method t on δ d g s b).trans (display_eq t on δ d g s)

local instance : TypeModel := D

public theorem observe_iff (test : Term (world t on).frag Fin.elim0 (.arr clientScheme.body .bool)) :
    letI := D
    (observe t on test).holds (model t on) ↔
      ∀ (δ : TyEnv 1) (ρ : @Env _ _ D δ Fin.elim0),
        test.eval (model t on).terms δ ρ (formatted δ) = true := by
  refine forall_congr' fun δ => forall_congr' fun ρ => ?_
  have h : (render t on).eval (model t on).terms δ ρ = (client t on).apply δ :=
    eq_of_heq (Ref.eval_term _ _ _ _ _)
  exact (congrArg (fun f => test.eval (model t on).terms δ ρ f = true) (h.trans (client_eq t on δ))).to_iff

attribute [local irreducible] Source.after

private def quote (x : Bytes) : Bytes := 34 :: (x ++ [34])

private theorem items_spec {s : Set Bytes} (fin : s.Finite) : Sets.Enumerates s (items s) := by
  have e := carriers.elts_encode strings (.param 0) s
  have h := carriers.toList_spec strings (carriers.encode strings (.param 0) s)
    ((Standard.collectionDefaults D .toList).get rfl) (e.symm ▸ fin)
  erw [e] at h
  unfold items enum
  exact h

private theorem print_eq (s : Set Bytes) : printSet t on s = format quote (items s) := by
  unfold printSet
  rw [client_eq]
  have q : @Eq (Bytes → Bytes) ((Source.quote t on).apply Fin.elim0) quote := funext (Source.quote_eq t on)
  exact congrArg (fun g => format g (items s)) q

private theorem quoted_iff (xs ys : List Bytes) (hx : ∀ x ∈ xs, 34 ∉ x) (hy : ∀ y ∈ ys, 34 ∉ y) :
    format quote xs = format quote ys ↔ xs = ys := by
  have h := ListDisplay.eq_iff .hol (.inl rfl) xs ys hx hy
  rw [ListDisplay.client_eq, ListDisplay.client_eq] at h
  change ListDisplay.formatted xs = ListDisplay.formatted ys ↔ xs = ys at h
  unfold quote
  simpa [format, ListDisplay.formatted] using h

private theorem reflects {s u : Set Bytes} {xs ys : List Bytes}
    (hx : Sets.Enumerates s xs) (hy : Sets.Enumerates u ys)
    (hs : ∀ x ∈ s, 34 ∉ x) (hu : ∀ y ∈ u, 34 ∉ y)
    (eq : format quote xs = format quote ys) : s = u := by
  have h := (quoted_iff xs ys (fun x a => hs x ((hx.2 x).mp a))
    (fun y b => hu y ((hy.2 y).mp b))).mp eq
  subst ys
  exact Set.ext fun x => (hx.2 x).symm.trans (hy.2 x)

private theorem collision {s : Set Bytes} {xs : List Bytes} (h : Sets.Enumerates s xs) (size : s.ncard = 2) :
    ∃ z, s ≠ {z} ∧ ∀ ys, Sets.Enumerates {z} ys → format quote xs = format quote ys := by
  obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp (h.length.trans size)
  let z := x ++ [34, 59, 32, 34] ++ y
  refine ⟨z, fun eq => ?_, fun ys e => ?_⟩
  · rw [eq, Set.ncard_singleton] at size
    cases size
  · have ez : Sets.Enumerates {z} [z] := ⟨by simp, by simp⟩
    rw [List.perm_singleton.mp (e.perm ez)]
    simp [format, quote, z, List.intercalate_cons_cons, List.append_assoc]

public theorem agrees_iff {s : Set Bytes} {xs : List Bytes}
    (e : Sets.Enumerates s xs) (hs : ∀ x ∈ s, 34 ∉ x) :
    printSet t on s = format (fun x => 34 :: (x ++ [34])) xs ↔ items s = xs := by
  have h := items_spec (Sets.enumerates_iff.mp ⟨xs, e⟩)
  rw [print_eq]
  exact quoted_iff _ _ (fun x a => hs x ((h.2 x).mp a)) (fun y b => hs y ((e.2 y).mp b))

public theorem printSet_inj {s u : Set Bytes} (fs : s.Finite) (fu : u.Finite)
    (hs : ∀ x ∈ s, 34 ∉ x) (hu : ∀ y ∈ u, 34 ∉ y) :
    printSet t on s = printSet t on u ↔ s = u := by
  rw [print_eq, print_eq]
  exact ⟨reflects (items_spec fs) (items_spec fu) hs hu, fun e => by rw [e]⟩

public theorem printSet_collision {s : Set Bytes} (fin : s.Finite) (size : s.ncard = 2) :
    ∃ z, s ≠ {z} ∧ printSet t on s = printSet t on {z} := by
  obtain ⟨z, ne, e⟩ := collision (items_spec fin) size
  exact ⟨z, ne, by rw [print_eq, print_eq]; exact e _ (items_spec (Set.finite_singleton z))⟩

end Silmaril.Logic.Lem.Library.Strings.SetDisplay.Proofs
