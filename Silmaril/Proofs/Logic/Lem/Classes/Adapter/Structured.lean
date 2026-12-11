module

public import Silmaril.Logic.Lem.Classes.Adapter.Structured.Defs

/-! # Specialization of a solved pattern and body -/

public section
namespace Silmaril.Logic.Lem.Classes.Adapter.Structured.Proofs
open Core
open Inference.Pattern (decode)
open Pattern.Linker.Constraints (context)
variable {F : Fragment} {p : Problem F} (s : Solved p) {m : Nat}

theorem instances (a : Ty m) :
    (∃ args, s.scheme.body.subst args = a) ↔
      ∃ μ ρ, Inference.Solves μ p.equations ∧ decode Fin.elim0 ρ (p.arrow.subst μ) = a := by
  rw [Solved.scheme, Inference.Pattern.scheme_instances]
  constructor
  · rintro ⟨ρ, h⟩
    exact ⟨s.subst, ρ, s.principal.1, h⟩
  · rintro ⟨μ, ρ, h, he⟩
    rw [← s.principal.2 μ h, Inference.Mono.subst_seq, Inference.Pattern.decode_subst] at he
    exact ⟨_, he⟩

theorem typed (ρ : Nat → Ty m) :
    let τ := decode Fin.elim0 (s.assign ρ)
    let l := p.generated.link (s.assign ρ)
    (∀ c ∈ p.shape.equations, τ c.1 = τ c.2) ∧ Inference.forget l = p.body ∧
      HasType (source F) (fun i => τ (context p.locals i)) l (τ p.generated.type) := by
  have eqs : ∀ c ∈ p.equations, decode Fin.elim0 (s.assign ρ) c.1 = decode Fin.elim0 (s.assign ρ) c.2 := by
    intro c hc
    unfold Solved.assign
    rw [← Inference.Pattern.decode_subst, ← Inference.Pattern.decode_subst, s.principal.1 c hc]
  exact ⟨fun c hc => eqs c (List.mem_append_left _ hc), Inference.generate_forget ..,
    Inference.generate_typed _ _ _ _ _ (fun c hc => eqs c (List.mem_append_right _ hc))⟩

theorem determines (ρ τ : Nat → Ty m)
    (eq : decode Fin.elim0 ρ (p.arrow.subst s.subst) = decode Fin.elim0 τ (p.arrow.subst s.subst)) :
    p.generated.link (s.assign ρ) = p.generated.link (s.assign τ) := by
  apply Inference.generate_link_congr
  intro i _ hi
  apply (Inference.Pattern.decode_eq_iff ..).mpr
  intro x hx
  apply (Inference.Pattern.decode_eq_iff ..).mp eq
  exact List.mem_eraseDups.mp (s.visible i (List.mem_range.mpr hi) hx)

theorem term (s : Solved p) :
    ∃ t, s.term = some t ∧ Inference.forget t.erase = p.body := by
  obtain ⟨_, h, ht⟩ := typed s (Inference.Pattern.quantify (Inference.Pattern.parameters (p.arrow.subst s.subst)))
  obtain ⟨t, he⟩ := ht.exists_term
  exact ⟨t, (Linked.check_eq_some_iff t).mpr he, he ▸ h⟩

theorem exact_needs {B : Backend F} {q : Qualified} (h : infer B p = some q) :
    ∃ (s : Solved p) (t : Term (source F) s.ctx (s.decode p.generated.type)) (needs : List (Requirement s.scheme.arity)),
      q = ⟨s.scheme, needs⟩ ∧ t.erase = p.generated.link s.args ∧
        ∀ (k : Nat) (Δ : Ctx s.scheme.arity k) (r : Indreln.Binders.Ren s.ctx Δ) (b : Bindings Δ),
          (∃ u, Translates B.data B.instances r b t u) ↔ ∀ g ∈ needs, (b g).isSome := by
  obtain ⟨s, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨xs, hx, h⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨s, t, xs.eraseDups, (Option.some.inj h).symm, (Linked.check_eq_some_iff _).mp ht, ?_⟩
  intro k Δ r b
  simpa only [Option.isSome_iff_exists, B.translate_iff (B.requirements_decided t hx), List.mem_eraseDups]
    using B.requirements_exact t hx r b

end Silmaril.Logic.Lem.Classes.Adapter.Structured.Proofs
