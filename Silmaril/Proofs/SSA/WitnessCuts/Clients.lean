module

public import Silmaril.Proofs.SSA.WitnessCuts.Backward

public section
namespace SSA.WitnessCuts.Proofs
open Ref SSA.Std Nom SepAlg BasePreservation.Escape BaseStructure
open Silmaril.SSA.RestrictiveExits.Sequential (lift_unit heap_grades)
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
    {L : LTyR (model N) Γ l} {M : LTyR (model N) Γ k} {t u : RTm (model N) Γ l (.lab k)}

theorem fits (a : TypLab L t M) : Fits L t M := by
  intro γ x w h
  obtain ⟨safe, ends⟩ := a γ x w h emp w (join_emp w)
  refine ⟨safe, ?_⟩
  rintro z v ⟨B, y, g, e, eq⟩
  obtain ⟨B', y', d, g', eq', _, _, j, p⟩ := ends _ _ _ e
  have he := (Res.eq_of_mk_eq_mk_empty (eq.trans eq').symm).1
  cases he
  rwa [join_func j (join_emp d)]

theorem move (a : Fits L t M) (e : AgreeLab t u M) : Fits L u M := by
  intro γ x w h
  obtain ⟨safe, ends⟩ := a γ x w h
  obtain ⟨f, g⟩ := Machine.out_eq_iff.mp (e γ x w h emp w (join_emp w))
  exact ⟨mt f.mpr safe, fun z v h => ends z v (((g safe).1 _).mpr h)⟩

theorem typing (t₀ : Nonallocating t) (h : Fits L t M) : Proven (.lab .part L t (M.set .none)) := by
  obtain ⟨v, ok, rfl⟩ := t₀
  have a := lift_unit (heapSubst N) (heap_order N) heap_grades (LEqv.refl v) (admits ok h)
  exact (BasePreservation.Endpoints.label (fun _ _ _ _ h => h) a).1

theorem rename {p : sig.CTy} {Δ : Ctx sig} {s : RTm (model N) Γ l p}
    (h : Nonallocating s) (ρ : Ren Γ Δ) : Nonallocating (s.ren ρ) := by
  obtain ⟨v, ok, rfl⟩ := h
  refine ⟨v.ren ρ, ?_, Conservativity.Sequential.embed_ren ..⟩
  induction v generalizing Δ <;> simp_all only [ConcurrentSyntax.Within, LTm.ren, and_true]
  exact ok.1

end SSA.WitnessCuts.Proofs
