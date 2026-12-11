module

public import Silmaril.Logic.Lem.Indreln.Generation.Search.Defs
public import Silmaril.Logic.Lem.Indreln.Generation.Thms
import Silmaril.Proofs.Logic.Lem.Indreln.Generation.Search

/-! # Exactness on success and a sufficient condition for success -/

public section

namespace Silmaril.Logic.Lem.Indreln.Generation

open Core

variable {F : Fragment} {n m d : Nat} {σ : Signature n m} {Γ : Ctx n d}
  {T : TypeModel} {δ : TyEnv n} {B : Block F σ} {i : Fin m} (M : Model F)

theorem mem_combinations {k : Nat} {α : Fin k → Type}
    (f : ∀ j, List (α j)) (x : ∀ j, α j) : x ∈ combinations f ↔ ∀ j, x j ∈ f j :=
  Proofs.mem_combinations f x

theorem bindVar_eq {a : Ty n} (t : Term F Γ a) (ρ : @Env n d T δ Γ) (j : Fin d)
    {y : Val δ (Γ j)} (h : bindVar j t (t.eval M δ ρ) = some y) : ρ j = y :=
  Proofs.bindVar_eq M t ρ j h

theorem bindVar_some {a : Ty n} (t : Term F Γ a) (j : Fin d)
    (h : patternVar t = some j) (x : @Val n T δ a) : (bindVar j t x).isSome :=
  Proofs.bindVar_some t j h x

theorem bindings_unique (r : Rule F σ) {q : Inputs T σ δ r.head.rel} {ρ η : Env δ r.locals.types}
    (h : bindings r q = .ok ρ) (fits : Fits q (r.head.fact M δ η).2) : η = ρ :=
  Proofs.bindings_unique M r h fits

theorem bindings_cover {r : Rule F σ} {q : Inputs T σ δ r.head.rel} {ρ}
    (h : bindings r q = .ok ρ) : Covers r (fun j => (q j).isSome) :=
  Proofs.bindings_cover h

theorem bindings_exist {r : Rule F σ} {dirs : Directions σ} (hc : Covers r (dirs r.head.rel))
    {q : Inputs T σ δ r.head.rel} (hq : HasInputs dirs q) :
    ∃ ρ, bindings r q = .ok ρ :=
  Proofs.bindings_exist hc hq

/-- Variable coverage and a decreasing order on members suffice without
inspecting any semantic values. Recursive cycles may instead use Ranking. -/
@[expose] def orderedRanking (dirs : Directions σ) (level : Fin m → Nat)
    (hc : ∀ r ∈ B.rules, conjunctive r.premise = true ∧ Covers r (dirs r.head.rel))
    (hd : ∀ r ∈ B.rules, ∀ j : Child r, level (child r j).rel < level r.head.rel) :
    Ranking (δ := δ) M B where
  domain _ q := HasInputs dirs q
  rank i _ := level i
  bound r hr _ hq := ⟨(hc r hr).1, bindings_exist (hc r hr).2 hq⟩
  descends r hr _ _ _ _ _ j := ⟨fun _ _ => rfl, hd r hr j⟩

variable (eqs : EqualArgs T σ δ)

theorem run_iff {k : Nat} {q : Inputs T σ δ i} {ws} (h : run M eqs B k i q = .ok ws)
    (w : Witness T δ B i) : w ∈ ws ↔ ∃ xs, check M eqs w = some xs ∧ Fits q xs :=
  Proofs.run_iff M eqs h w

/-- On success all larger heights denote the very same ordered list. -/
theorem run_derivations {fuel : Nat} {q : Inputs T σ δ i} {ws}
    (h : run M eqs B fuel i q = .ok ws) {d : Nat} (hd : fuel ≤ d) :
    derivations M B d i q = ws :=
  Proofs.run_derivations M eqs h hd

theorem terminates (R : Ranking (δ := δ) M B) (fuel : Nat) (q : Inputs T σ δ i)
    (hq : R.domain i q) (hf : R.rank i q < fuel) : ∃ ws, run M eqs B fuel i q = .ok ws :=
  Proofs.terminates M eqs R fuel q hq hf

end Silmaril.Logic.Lem.Indreln.Generation
