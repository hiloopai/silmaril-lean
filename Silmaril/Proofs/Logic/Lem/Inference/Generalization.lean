module

public import Silmaril.Proofs.Logic.Lem.Inference.Ambiguity

/-! # Closed declarations have principal schemes across parameter scopes -/

public section

namespace Silmaril.Logic.Lem.Inference.Proofs

open Pattern

variable {F : Core.Fragment} {e : Expr F 0} {p : Result F 0 0} {m : Nat}

theorem closed_principal (h : infer Fin.elim0 e = some p) (l : Core.Linked F m 0) (a : Core.Ty m) :
    (forget l = e ∧ Core.HasType F Fin.elim0 l a) ↔
      ∃ ρ, p.link Fin.elim0 ρ = l ∧ decode Fin.elim0 ρ p.type = a := by
  constructor
  · rintro ⟨rfl, ht⟩
    obtain ⟨q, ρ, hq, hl, he⟩ := infer_closed_complete ht
    cases Option.some.inj (hq.symm.trans h)
    exact ⟨ρ, hl, he⟩
  · rintro ⟨ρ, rfl, rfl⟩
    obtain ⟨he, ht, _⟩ := infer_sound h Fin.elim0 ρ
    have hc : (fun i : Fin 0 => (Fin.elim0 i : Core.Ty 0).subst Fin.elim0) =
        (Fin.elim0 : Core.Ctx m 0) := funext fun i => Fin.elim0 i
    rw [hc] at ht
    exact ⟨he, ht⟩

theorem scheme_principal (h : infer Fin.elim0 e = some p) (a : Core.Ty m) :
    (∃ t : Core.Term F Fin.elim0 a, forget t.erase = e) ↔
      ∃ args, p.type.scheme.body.subst args = a := by
  rw [scheme_instances]
  constructor
  · rintro ⟨t, he⟩
    obtain ⟨ρ, _, hr⟩ := (closed_principal h _ _).mp ⟨he, t.erase_typed⟩
    exact ⟨ρ, hr⟩
  · rintro ⟨ρ, rfl⟩
    obtain ⟨he, ht⟩ := (closed_principal h _ _).mpr ⟨ρ, rfl, rfl⟩
    exact ⟨ht.recover, by rw [ht.erase_recover, he]⟩

private theorem closed_unique (h : infer Fin.elim0 e = some p)
    (hs : p.residuals ⊆ p.type.vars) (a : Core.Ty m) : Unambiguous Fin.elim0 e a := by
  intro t u hf hg
  obtain ⟨ρ, er, hr⟩ := (closed_principal h _ _).mp ⟨hf, t.erase_typed⟩
  obtain ⟨τ, et, ht⟩ := (closed_principal h _ _).mp ⟨hg, u.erase_typed⟩
  apply Core.Term.erase_injective
  rw [← er, ← et, link_eq_iff h]
  exact fun x hx => (decode_eq_iff _ _ _ _).mp (hr.trans ht.symm) x (hs hx)

private theorem guard_iff :
    p.residuals.all (p.type.parameters.contains ·) ↔ p.residuals ⊆ p.type.vars := by
  simp [List.all_eq_true, parameters, List.subset_def]

private theorem recovers (h : infer Fin.elim0 e = some p) (hs : p.residuals ⊆ p.type.vars) :
    ∃ t, generalize e = some ⟨p.type.scheme, t⟩ ∧ forget t.erase = e := by
  let ρ := quantify p.type.parameters
  obtain ⟨he, ht⟩ := (closed_principal h _ _).mpr ⟨ρ, rfl, rfl⟩
  obtain ⟨t, het⟩ := ht.exists_term
  have hc := (Core.Linked.check_eq_some_iff t).mpr het
  refine ⟨t, ?_, (congrArg forget het).trans he⟩
  simp only [generalize, h, bind, Option.bind, guard_iff.mpr hs, ↓reduceIte]
  simp only [scheme]
  dsimp only [ρ] at hc
  rw [hc]
  rfl

theorem generalize_spec {decl : Declaration F} (hg : generalize e = some decl) :
    forget decl.2.erase = e ∧
      ∀ n (a : Core.Ty n), Unambiguous Fin.elim0 e a ∧
        ((∃ t : Core.Term F Fin.elim0 a, forget t.erase = e) ↔ ∃ args, decl.1.body.subst args = a) := by
  cases h : infer (n := 0) Fin.elim0 e with
  | none => simp [generalize, h] at hg
  | some p =>
    by_cases hs : p.residuals ⊆ p.type.vars
    · obtain ⟨t, eq, he⟩ := recovers h hs
      cases Option.some.inj (eq.symm.trans hg)
      exact ⟨he, fun _ a => ⟨closed_unique h hs a, scheme_principal h a⟩⟩
    · simp only [generalize, h, bind, Option.bind, guard_iff, hs, ↓reduceIte, reduceCtorEq] at hg

theorem generalize_isSome_iff (e : Expr F 0) :
    (generalize e).isSome ↔
      (∃ n, ∃ a : Core.Ty n, ∃ t : Core.Term F Fin.elim0 a, forget t.erase = e) ∧
        ∀ a : Core.Ty 0, Unambiguous Fin.elim0 e a := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨decl, hd⟩
    obtain ⟨hf, hu⟩ := generalize_spec hd
    exact ⟨⟨_, _, decl.2, hf⟩, fun a => (hu 0 a).1⟩
  · rintro ⟨⟨n, a, t, rfl⟩, hu⟩
    obtain ⟨p, _, h, _⟩ := infer_closed_complete t.erase_typed
    obtain ⟨t, eq, _⟩ := recovers h ((unambiguous_iff h).mp fun a _ => hu a)
    exact ⟨_, eq⟩

end Silmaril.Logic.Lem.Inference.Proofs
