module

public import Silmaril.Proofs.Logic.Lem.Inference.Completeness

/-! # Residual variables measure exactly the freedom in a linked term -/

public section

namespace Silmaril.Logic.Lem.Inference.Proofs

open Pattern

variable {F : Core.Fragment} {n m d : Nat}

private def Consistent (δ : Fin n → Core.Ty m) (ρ : Nat → Core.Ty m)
    (cs : Equations (@Head.arity n)) : Prop :=
  ∀ c ∈ cs, decode δ ρ c.1 = decode δ ρ c.2

/-- Application results are not stored in linked syntax, but are uniquely
recoverable by Core typing. Every other slot is a domain or a global argument. -/
private theorem link_inj (Γ : Fin d → Pattern n) (start : Nat) (e : Expr F d)
    (δ : Fin n → Core.Ty m) (ρ τ : Nat → Core.Ty m)
    (hΓ : ∀ i, decode δ ρ (Γ i) = decode δ τ (Γ i))
    (hr : Consistent δ ρ (generate Γ start e).constraints)
    (ht : Consistent δ τ (generate Γ start e).constraints)
    (he : (generate Γ start e).link ρ = (generate Γ start e).link τ)
    (x : Nat) (hl : start ≤ x) (hu : x < (generate Γ start e).next) : ρ x = τ x := by
  induction e generalizing start with
  | var | bool => simp only [generate] at hu; omega
  | @global d s c =>
    simp only [generate, Core.nominalArgs_eq, Core.Linked.global.injEq, Core.Ref.mk.injEq] at he
    change x < start + s.arity at hu
    have hf : (fun i : Fin s.arity => ρ (start + i.val)) =
        (fun i => τ (start + i.val)) := eq_of_heq he.2.2
    simpa only [Nat.add_sub_of_le hl] using congrFun hf ⟨x - start, by omega⟩
  | lam body ih =>
    obtain ⟨ha, hb⟩ := Core.Linked.lam.inj he
    by_cases hx : x = start
    · exact hx ▸ ha
    · apply ih (Fin.cases (.var start) Γ) (start + 1) _ hr ht hb (by omega) hu
      intro i
      cases i using Fin.cases with
      | zero => exact ha
      | succ i => exact hΓ i
  | app fn arg hf ha =>
    by_cases hx : x = start
    · subst x
      have h₁ := generated_typed Γ start (.app fn arg) δ ρ hr
      have h₂ := generated_typed Γ start (.app fn arg) δ τ ht
      rw [he, funext hΓ] at h₁
      exact h₁.unique h₂
    · obtain ⟨ef, ea⟩ := Core.Linked.app.inj he
      simp only [Consistent, generate, List.forall_mem_cons, List.forall_mem_append] at hr ht
      by_cases hm : x < (generate Γ (start + 1) fn).next
      · exact hf Γ _ hΓ hr.2.1 ht.2.1 ef (by omega) hm
      · exact ha Γ _ hΓ hr.2.2 ht.2.2 ea (by omega) hu

theorem link_eq_iff {Γ : Core.Ctx n d} {e : Expr F d} {expected : Option (Core.Ty n)}
    {p : Result F n d} (h : infer Γ e expected = some p)
    (δ : Fin n → Core.Ty m) (ρ τ : Nat → Core.Ty m) :
    p.link δ ρ = p.link δ τ ↔ ∀ x ∈ p.residuals, ρ x = τ x := by
  simp only [infer, Option.map_eq_some_iff] at h
  obtain ⟨μ, hs, rfl⟩ := h
  let ctx := fun i => encode rigid (Γ i)
  let g := generate ctx 0 e
  have consistent (v : Nat → Core.Ty m) :
      Consistent δ (fun x => decode δ v (μ x)) g.constraints := by
    intro c hc
    rw [← decode_subst, ← decode_subst, ((problem_iff _ _ μ).mp (solve_sound hs)).1 c hc]
  simp only [Result.residuals, List.mem_eraseDups, List.mem_flatMap, List.mem_range]
  constructor
  · rintro he x ⟨y, hy, hx⟩
    have hh := link_inj ctx 0 e δ _ _ (by simp only [ctx, decode_rigid, implies_true])
      (consistent ρ) (consistent τ) he y (Nat.zero_le y) hy
    exact (decode_eq_iff δ ρ τ (μ y)).mp hh x hx
  · intro ha
    exact link_congr ctx 0 e _ _ fun y _ hy =>
      (decode_eq_iff δ ρ τ (μ y)).mpr fun x hx => ha x ⟨y, hy, hx⟩

variable {Γ : Core.Ctx n d} {e : Expr F d} {expected : Option (Core.Ty n)}
  {p : Result F n d} {a : Core.Ty n}

private theorem unique_link (hu : Unambiguous Γ e a) {t u : Core.Linked F n d}
    (ht : Core.HasType F Γ t a) (he : forget t = e)
    (hu' : Core.HasType F Γ u a) (he' : forget u = e) : t = u := by
  obtain ⟨t, rfl⟩ := ht.exists_term
  obtain ⟨u, rfl⟩ := hu'.exists_term
  rw [hu t u he he']

theorem unambiguous_iff (h : infer Γ e expected = some p) :
    (∀ a, (∀ b ∈ expected, a = b) → Unambiguous Γ e a) ↔ p.residuals ⊆ p.type.vars := by
  constructor
  · intro hu x hx
    apply Classical.byContradiction
    intro hn
    let ρ : Nat → Core.Ty n := fun _ => .bool
    let τ : Nat → Core.Ty n := fun y => if y = x then .nat else .bool
    have he : decode Core.Ty.param ρ p.type = decode Core.Ty.param τ p.type :=
      (decode_eq_iff _ _ _ _).mpr fun y hy => by
        simp [ρ, τ, show y ≠ x from fun e => hn (e ▸ hy)]
    obtain ⟨ef, ht, ha⟩ := (infer_principal h _ _).mpr ⟨ρ, rfl, rfl⟩
    obtain ⟨eg, ht', _⟩ := (infer_principal h _ _).mpr ⟨τ, rfl, he.symm⟩
    have eq := (link_eq_iff h Core.Ty.param ρ τ).mp (unique_link (hu _ ha) ht ef ht' eg) x hx
    simp [ρ, τ] at eq
  · intro hs a ha t u hf hg
    obtain ⟨ρ, er, hr⟩ := (infer_principal h t.erase a).mp ⟨hf, t.erase_typed, ha⟩
    obtain ⟨τ, et, ht⟩ := (infer_principal h u.erase a).mp ⟨hg, u.erase_typed, ha⟩
    apply Core.Term.erase_injective
    rw [← er, ← et, link_eq_iff h]
    exact fun x hx => (decode_eq_iff _ _ _ _).mp (hr.trans ht.symm) x (hs hx)

private theorem rigid_vars (a : Core.Ty n) : (encode rigid a).vars = [] := by
  let ρ : Nat → Core.Ty n := fun _ => .bool
  let τ : Nat → Core.Ty n := fun _ => .nat
  have he : decode Core.Ty.param ρ (encode rigid a) = decode Core.Ty.param τ (encode rigid a) :=
    (decode_rigid _ _ a).trans (decode_rigid _ _ a).symm
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hx
  cases (decode_eq_iff _ _ _ _).mp he x hx

private theorem no_residuals (h : infer Γ e (some a) = some p) :
    p.residuals.isEmpty ↔ Unambiguous Γ e a := by
  have he := (infer_sound h Core.Ty.param (fun _ => .bool)).2.2 a (by simp)
  simpa [he, rigid_vars] using (unambiguous_iff h).symm

theorem check_iff (t : Core.Term F Γ a) :
    check Γ e a = some t ↔ forget t.erase = e ∧ Unambiguous Γ e a := by
  cases h : infer Γ e (some a) with
  | none =>
    simp only [check, h, bind, Option.bind, reduceCtorEq, false_iff]
    rintro ⟨he, _⟩
    have hm := (infer_isSome_iff Γ e (some a)).mpr ⟨t.erase, a, he, t.erase_typed, by simp⟩
    simp [h] at hm
  | some p =>
    let ρ : Nat → Core.Ty n := fun _ => .bool
    obtain ⟨hf, ht, ha⟩ := (infer_principal h _ _).mpr ⟨ρ, rfl, rfl⟩
    rw [ha a (by simp)] at ht
    by_cases hu : Unambiguous Γ e a
    · simp only [check, h, bind, Option.bind, (no_residuals h).mpr hu, ↓reduceIte,
        Core.Linked.check_eq_some_iff, hu, and_true]
      exact ⟨fun eq => eq ▸ hf, fun eq => unique_link hu t.erase_typed eq ht hf⟩
    · have hn := mt (no_residuals h).mp hu
      rw [List.isEmpty_iff] at hn
      simp [check, h, hu, hn]

end Silmaril.Logic.Lem.Inference.Proofs
