module

public import Silmaril.Proofs.SSA.BasePreservation.CallDomain.Restrict

/-! Reduce unrestricted base S2 to sites where every input is callable
and every outcome contains a live name. -/

public section

namespace SSA.BasePreservation.CallDomain.Proofs

open Ref Nom SSA.Std BaseStructure BaseStructure.Standard Escape SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Δ : Ctx sig} (s : Site N)

theorem core_iff (d : s.produce.Valid) (γ : (model N).env s.Γ) (p : Heap N) :
    p ∈ (core s).P.sat γ ↔ p ∈ s.P.sat γ ∧
      (∃ f w, f ∈ s.F.sat γ ∧ Join p f w) ∧ ¬ Live.Unbound s γ p := by
  let σ := Subst.ofRen (Ren.wk (Γ := s.Γ) (A := Addr))
  have atSlot (hp : p ∈ s.P.sat γ) (a : N) :
      p ∈ (changed s σ).sat (γ, a) ↔ a ∉ supp γ ∧ ¬ Live.Unbound s γ p := by
    have he : (model N).substEnv σ (γ, a) = γ := by rw [Model.substEnv_ofRen, Model.renEnv_wk]
    have h : p ∈ (s.P.substS σ).sat (γ, a) := by
      change p ∈ s.P.sat ((model N).substEnv σ (γ, a))
      rwa [he]
    rw [changed_iff s σ d (γ, a) h, he, supp_cons γ (A := Addr) a, supp_name]
    constructor
    · rintro ⟨⟨b, hb, hn⟩, hu⟩
      have := Finset.mem_singleton.mp ((Finset.mem_union.mp hb).resolve_left hn)
      exact ⟨this ▸ hn, hu⟩
    · exact fun h => ⟨⟨a, Finset.mem_union_right _ (Finset.mem_singleton_self _), h.1⟩, h.2⟩
  constructor
  · rintro ⟨⟨hp, w, q, f, hq, hf, j⟩, a, ha⟩
    exact ⟨hp, ⟨f, w, hf, s.exactPre γ hq hp ▸ j⟩, ((atSlot hp a).mp ha).2⟩
  · rintro ⟨hp, ⟨f, w, hf, j⟩, hu⟩
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (supp (𝔸 := N) γ)
    exact ⟨⟨hp, w, p, f, hp, hf, j⟩, a, (atSlot hp a).mpr ⟨ha, hu⟩⟩

variable (σ : Subst s.Γ Δ)

private theorem smallerInput : (input (core s) σ).Entails (input s σ) :=
  fun _ _ ⟨p, f, hp, hf, j⟩ => ⟨p, f, hp.1.1, hf, j⟩

private theorem sameInput (d : s.produce.Valid) :
    (input (core s) σ).and (changed (core s) σ) = (input s σ).and (changed s σ) := by
  refine Assn.ext fun δ => Set.ext fun w => ⟨fun h => ⟨smallerInput s σ δ h.1, h.2⟩, ?_⟩
  rintro ⟨⟨p, f, hp, hf, j⟩, hm⟩
  have hu := ((changed_iff s σ d δ hp w).mp hm).2
  exact ⟨⟨p, f, (core_iff s d _ _).mpr ⟨hp, ⟨f, w, hf, j⟩, hu⟩, hf, j⟩, hm⟩

private theorem adjust (hr : Proven (subst (heapSubst N) s.right σ)) :
    Proven (subst (heapSubst N) (core s).right σ) ∧
      Proven (.eqReg (s.L.substS σ) ((statement s.P s.Q s.r).subst σ)
        ((statement (core s).P s.Q s.r).subst σ) (input (core s) σ)) := by
  simp only [Site.right, subst, ctx, statement, RTm.subst, csubst, subst_skip, subst_ren_wk_lift] at hr
  have t := restrictStatement (Q := s.Q.substS σ.lift.lift) (r := s.r.subst σ.lift)
    (T := (core s).P.substS σ) (fun _ _ h => h.1.1) (fun _ => s.exactPre _) (.conseq hr (smallerInput s σ))
  simpa only [input, core, Site.right, subst, ctx, statement, RTm.subst, csubst, subst_skip, subst_ren_wk_lift] using t

theorem core_premises (hc : Proven (subst (heapSubst N) s.produce σ))
    (hl : Proven (subst (heapSubst N) s.left σ)) (hr : Proven (subst (heapSubst N) s.right σ)) :
    Proven (subst (heapSubst N) (core s).produce σ) ∧
    Proven (subst (heapSubst N) (core s).left σ) ∧ Proven (subst (heapSubst N) (core s).right σ) := by
  refine ⟨?_, ?_, (adjust s σ hr).1⟩
  · exact .conseq hc (fun _ _ h => h.1.1)
  · exact .conseq hl (smallerInput s σ)

theorem core_test (d : s.produce.Valid) (hc : Proven (subst (heapSubst N) s.produce σ))
    (hl : Proven (subst (heapSubst N) s.left σ)) (hr : Proven (subst (heapSubst N) s.right σ)) :
    Proven (subst (heapSubst N) s.equation σ) ↔ Proven (remaining (core s) σ) := by
  rw [remaining_iff s σ hc hl hr]
  have eq := Der.conseqEq (adjust s σ hr).2 (P' := (input (core s) σ).and (changed (core s) σ))
    (fun _ _ h => h.1)
  unfold remaining
  rw [← sameInput s σ d]
  exact ⟨fun h => .transReg h eq, fun h => .transReg h (.symmReg eq)⟩

end SSA.BasePreservation.CallDomain.Proofs
