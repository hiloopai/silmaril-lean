module

public import Silmaril.Logic.Lem.Pattern.Linker.Constraints.Defs

public section
namespace Silmaril.Logic.Lem.Pattern.Linker.Constraints.Proofs
open Core Elaboration
open Inference.Pattern (decode decode_subst decode_eq_iff)

variable {n : Nat} {w : World} {ns : Namespace} {rows : Expression.Rows}
  {t : Table w ns n rows} {extra : Equations n} (s : Solution t extra)
  {ps : List String} (δ : Fin n → Ty ps.length) (ρ : Nat → Ty ps.length)

theorem equation (c : TypeExpr n × TypeExpr n) (h : c ∈ extra ++ t.equations) :
    decode δ (s.assign δ ρ) c.1 = decode δ (s.assign δ ρ) c.2 := by
  unfold Solution.assign
  rw [← decode_subst, ← decode_subst, s.principal.1 c h]

theorem use_typed {e : Surface.Expr} (u : Use w ns n e) (a : TypeExpr n)
    (h : u.atType a ⊆ extra ++ t.equations) :
    let τ := decode δ (s.assign δ ρ)
    let Γ := fun i => τ (context u.locals i)
    let code := u.generate.link (s.assign δ ρ)
    HasType w.frag Γ code (τ a) ∧ Lowers w ns ps (u.locals.map Prod.fst) Γ e.val (τ a) code := by
  have out := equation s δ ρ (u.generate.type, a) (h (List.mem_cons_self ..))
  have ht := Inference.generate_typed (context u.locals) u.start u.expr δ (s.assign δ ρ)
    (fun c hc => equation s δ ρ c (h (List.mem_cons_of_mem _ hc)))
  change decode δ _ (Inference.generate _ _ _).type = _ at out
  rw [out] at ht
  exact ⟨ht, u.source.lowers ht (Inference.generate_forget ..)⟩

theorem all_rows (row : Surface.Pattern × Surface.Expr) (h : row ∈ rows) :
    ∃ a ∈ t.arms, a.row = row ∧
      let τ := decode δ (s.assign δ ρ)
      let Γ := fun i => τ (context a.body.locals i)
      let code := a.body.generate.link (s.assign δ ρ)
      (∀ c ∈ a.shape, τ c.1 = τ c.2) ∧ HasType w.frag Γ code (τ result) ∧
        Lowers w ns ps (a.body.locals.map Prod.fst) Γ row.2.val (τ result) code := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (t.original.symm ▸ h)
  have hall : a.equations ⊆ extra ++ t.equations := by
    intro c hc
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, ha, hc⟩)
  exact ⟨a, ha, rfl, fun c hc => equation s δ ρ c (hall (List.mem_append_left _ hc)),
    use_typed s δ ρ a.body result (fun _ hc => hall (List.mem_append_right _ hc))⟩

theorem determines (a : TypeExpr n) (h : s.visible a) (σ : Nat → Ty ps.length)
    (eq : decode δ (s.assign δ ρ) a = decode δ (s.assign δ σ) a) :
    ∀ i < t.next, s.assign δ ρ i = s.assign δ σ i := by
  unfold Solution.assign at eq ⊢
  rw [← decode_subst, ← decode_subst, decode_eq_iff] at eq
  simp only [Solution.visible, List.all_eq_true, List.mem_range, List.contains_iff_mem] at h
  intro i hi
  exact (decode_eq_iff _ _ _ _).mpr fun x hx => eq x (h i hi x hx)

private theorem subst_decode {m k : Nat} (a : TypeExpr 0) (ρ : Nat → Ty m)
    (args : Fin m → Ty k) :
    (decode Fin.elim0 ρ a).subst args = decode Fin.elim0 (fun i => (ρ i).subst args) a := by
  induction a with
  | var x => rfl
  | con h ts ih =>
    cases h with
    | param i => exact i.elim0
    | _ => simp only [decode, Inference.Pattern.applyHead, Ty.subst, nominalArgs_eq, mappedArgs_eq, ih]

theorem specialize {t : Table w ns 0 rows} {extra : Equations 0}
    (s : Solution t extra) (a : TypeExpr 0)
    (args : Fin (Inference.Pattern.scheme (a.subst s.subst)).arity → Ty ps.length) :
    ∃ ρ : Nat → Ty ps.length, decode Fin.elim0 (s.assign Fin.elim0 ρ) a =
      (Inference.Pattern.scheme (a.subst s.subst)).body.subst args := by
  let xs := Inference.Pattern.parameters (a.subst s.subst)
  refine ⟨fun x => (Inference.Pattern.quantify xs x).subst args, ?_⟩
  unfold Solution.assign
  rw [← decode_subst]
  exact (subst_decode (a.subst s.subst) _ args).symm

end Silmaril.Logic.Lem.Pattern.Linker.Constraints.Proofs
