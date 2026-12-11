module

public import Silmaril.Logic.Lem.Directives.Linker.Use
public import Silmaril.Logic.Lem.Inference.Thms

/-! # Application hints and principal elaborations -/

public section
namespace Silmaril.Logic.Lem.Directives.Linker.Proofs
open Core Elaboration
variable {F : Fragment} {n d : Nat} {Γ : Ctx n d} {u : Inference.Expr F d}
  {hint : Option (Ty n)} {a b : Ty n} {p : Inference.Result F n d}

private theorem unique_instance (h : Inference.infer Γ u hint = some p)
    (empty : p.residuals = []) {l c}
    (input : Inference.forget l = u) (typed : HasType F Γ l c) (expected : ∀ t ∈ hint, c = t) :
    l = p.link Ty.param (fun _ => .bool) := by
  obtain ⟨ρ, rfl, _⟩ := (Inference.infer_principal h l c).mp ⟨input, typed, expected⟩
  exact (Inference.Result.link_eq_iff h _ _ _).mpr (by simp [empty])

private theorem read_arrow {fn arg} (h : Inference.infer Γ u hint = some p) (empty : p.residuals = [])
    (eq : p.link Ty.param (fun _ => .bool) = .app fn arg) (head : HasType F Γ fn (.arr a b)) :
    applicationTypes Γ u hint = some (a, b) := by
  obtain ⟨t, ht⟩ := hasType_iff_infer.mp head
  simp [applicationTypes, h, empty, eq, ht]

theorem applicationTypes_iff : applicationTypes Γ u hint = some (a, b) ↔
    DeterminedApplication Γ u hint a b := by
  constructor
  · intro got
    cases h : Inference.infer Γ u hint with
    | none => simp [applicationTypes, h] at got
    | some p =>
      by_cases empty : p.residuals = []
      · have htyped := (Inference.infer_principal h _ _).mpr ⟨fun _ => Ty.bool, rfl, rfl⟩
        generalize eq : p.link Ty.param (fun _ => Ty.bool) = l at htyped
        generalize Inference.Pattern.decode Ty.param (fun _ => Ty.bool) p.type = ty at htyped
        obtain ⟨input, typed, expected⟩ := htyped
        cases typed with
        | app head arg =>
          have types := read_arrow h empty eq head
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (got.symm.trans types))
          exact ⟨_, _, input, head, arg, expected,
            fun _ _ e ty ok => (unique_instance h empty e ty ok).trans eq⟩
        | _ => simp [applicationTypes, h, empty, eq] at got
      · simp [applicationTypes, h, empty] at got
  · rintro ⟨fn, arg, input, head, typed, expected, unique⟩
    obtain ⟨p, h⟩ := Option.isSome_iff_exists.mp
      ((Inference.infer_isSome_iff Γ u hint).mpr ⟨_, _, input, .app head typed, expected⟩)
    have inst (ρ : Nat → Ty n) : p.link Ty.param ρ = .app fn arg := by
      obtain ⟨e, ty, ok⟩ := (Inference.infer_principal h _ _).mpr ⟨ρ, rfl, rfl⟩
      exact unique _ _ e ty ok
    -- Any residual variable would give two different elaborations.
    have fixed := (Inference.Result.link_eq_iff h Ty.param (fun _ => .bool) (fun _ => .nat)).mp
      ((inst _).trans (inst _).symm)
    have empty : p.residuals = [] := by
      cases e : p.residuals with
      | nil => rfl
      | cons i is => cases fixed i (e.symm ▸ List.mem_cons_self ..)
    exact read_arrow h empty (inst _) head

theorem arrowHint_sound {w : World} {ns : Namespace} {ps ls : List String}
    {ctx : Ctx ps.length ls.length} {f x : Surface.Expr} {expected dom cod}
    (h : arrowHint w ns ps ls ctx f x expected = some (dom, cod)) :
    ∃ u v, Resolved (ordinaryWorld w) ns ls f.val u ∧ Resolved (ordinaryWorld w) ns ls x.val v ∧
      DeterminedApplication ctx (.app u v) expected dom cod := by
  obtain ⟨⟨_, resolved⟩, _, found⟩ := Option.bind_eq_some_iff.mp h
  cases resolved with
  | app hf hx => exact ⟨_, _, hf, hx, applicationTypes_iff.mp found⟩

end Silmaril.Logic.Lem.Directives.Linker.Proofs
