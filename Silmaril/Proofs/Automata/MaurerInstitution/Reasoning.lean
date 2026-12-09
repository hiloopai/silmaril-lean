module

public import Silmaril.Automata.MaurerInstitution.Reasoning.Defs

public section

namespace Silmaril.Proofs.Automata.MaurerInstitution

open Silmaril.Automata.MaurerInstitution Silmaril.Semantics

variable {A : Sig} {R : Type}

theorem sat_exact_append (M : Model R A) {p q r v w xs ys}
    (h : Sat M (.exact p v xs q)) (k : Sat M (.exact q w ys r)) :
    Sat M (.exact p (v ++ w) (xs ++ ys) r) := by
  rw [sat_exact_iff] at h k ⊢
  intro s hp
  obtain ⟨t, hv, hq⟩ := h s hp
  obtain ⟨u, hw, hr⟩ := k t hq
  exact ⟨u, M.run_append hv hw, hr⟩

/-- Among submodels of a reference, an additional trace constraint affects
feasibility but cannot change the least footprint of a feasible triple. -/
theorem check_interval (M : Model R A) {n : MaurerWP.Model A.base.Lb M.S}
    (h : MaurerWP.Submodel M.step n) (p w k q) (L : Prop)
    (bound : Sat M (.triple p w q) ↔ Sat { M with step := n } (.triple p w q) ∧ L) :
    Sat M (.check p w k q) ↔ Sat { M with step := n } (.check p w k q) ∧ L := by
  have forget (N : Model R A) (hn : Sat N (.check p w k q)) : Sat N (.triple p w q) := by
    intro s hp
    obtain ⟨t, rs, r, _, hq⟩ := hn s hp
    exact ⟨t, rs, r, trivial, hq⟩
  constructor
  · intro hm
    exact ⟨sat_check_mono M h hm, (bound.mp (forget M hm)).2⟩
  · rintro ⟨hn, hl⟩ s hp
    obtain ⟨t, rs, r, _, hq⟩ := bound.mpr ⟨forget _ hn, hl⟩ s hp
    obtain ⟨u, ys, r', hk, _⟩ := hn s hp
    have e : rs = ys := congrArg Prod.snd (Option.some.inj ((M.run_mono h r).symm.trans r'))
    exact ⟨t, rs, r, e.symm ▸ hk, hq⟩

theorem triple_requests {S L : Type} (m : MaurerWP.Model L S) (f : L → S → R)
    (p q : S → Prop) (w : List L) :
    Sat (⟨S, id, id, m, f⟩ : Model R (sigOf S L)) (.triple p w q) ↔
      MaurerWP.Satisfies m (requests p w q) := by
  rw [sat_triple_iff]
  exact ⟨fun h s => h s.val s.property, fun h s hp => h ⟨s, hp⟩⟩

theorem machine_check_requests (H : MaurerUB.Machine) (p q : H.State → Prop)
    (w : List H.A) (k : List Bool → Prop) :
    Sat (partialMachine H) (.check p w k q) ↔
      MaurerWP.Partial.SatisfiesWithReplies H (requests p w q) (fun _ _ => k) := by
  constructor
  · intro h i
    obtain ⟨t, rs, r, hk, hq⟩ := h i.val i.property
    obtain ⟨ht, hr⟩ := (partialMachine_success H ..).mp r
    exact ⟨t, rs, ht, hr, hq, hk⟩
  · intro h s hp
    obtain ⟨t, rs, ht, hr, hq, hk⟩ := h ⟨s, hp⟩
    exact ⟨t, rs, (partialMachine_success H ..).mpr ⟨ht, hr⟩, hk, hq⟩

theorem computer_check_iff (C : MaurerUB.Computer) {m : MaurerWP.Model C.Op C.State}
    (h : MaurerWP.Submodel m C.step) (p q : C.State → Prop) (w : List C.Op) (k : List Unit → Prop) :
    Sat (partialComputer (C.withStep m)) (.check p w k q) ↔
      Sat (partialComputer C) (.check p w k q) ∧
        MaurerWP.Submodel (C.least (requests p w q)).step m := by
  refine check_interval (partialComputer (C.withStep m)) h p w k q _ ?_
  exact (triple_requests m _ p q w).trans ((MaurerWP.satisfies_iff h).trans
    (and_congr_left' (triple_requests C.step _ p q w).symm))

theorem machine_check_iff (H : MaurerUB.Machine) {m : MaurerWP.Model H.computer.Op H.State}
    (h : MaurerWP.Submodel m H.computer.step) (p q : H.State → Prop) (w : List H.A)
    (k : List Bool → Prop) :
    Sat (partialMachine (H.withStep m)) (.check p w k q) ↔
      Sat (partialMachine H) (.check p w k q) ∧
        MaurerWP.Submodel (H.least (requests p w q)).computer.step m := by
  refine check_interval (partialMachine (H.withStep m)) (H.step_refine (n := H.computer.step) h) p w k q _ ?_
  exact (triple_requests _ _ p q w).trans ((H.satisfies_iff (requests p w q) h).trans
    (and_congr_left' (triple_requests H.step _ p q w).symm))

theorem computer_triple_hom {C D : MaurerUB.Computer} (f : MaurerUB.Computer.Hom C D)
    (p q : D.State → Prop) (w : List C.Op)
    (h : Sat (partialComputer D) (.triple p (w.map f.op) q)) :
    Sat (partialComputer C) (.triple (p ∘ f.state) w (q ∘ f.state)) := by
  rw [sat_triple_iff] at h ⊢
  intro s hp
  obtain ⟨u, e, hq⟩ := h (f.state s) hp
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp ((f.map_run w s).trans e)
  exact ⟨t, ht, hq⟩

theorem machine_check_hom {H K : MaurerUB.Machine} (f : MaurerUB.Machine.Hom H K)
    (p q : K.State → Prop) (w : List H.A) (k : List Bool → Prop)
    (h : Sat (partialMachine K) (.check p (w.map f.action) k q)) :
    Sat (partialMachine H) (.check (p ∘ f.toHom.state) w k (q ∘ f.toHom.state)) := by
  intro s hp
  obtain ⟨u, rs, e, hk, hq⟩ := h (f.toHom.state s) hp
  obtain ⟨hu, hr⟩ := (partialMachine_success K ..).mp e
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp ((f.map_run w s).trans hu)
  exact ⟨t, rs, (partialMachine_success H ..).mpr ⟨ht, (f.map_replies w s).trans hr⟩, hk, hq⟩

end Silmaril.Proofs.Automata.MaurerInstitution
