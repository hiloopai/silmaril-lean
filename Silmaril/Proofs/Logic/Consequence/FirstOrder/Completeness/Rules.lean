module

public import Silmaril.Proofs.Logic.Consequence.FirstOrder.Completeness.Replacement

/-! Rule applications and admissibility of simultaneous replacement for ND trees. -/

@[expose] public section

namespace Silmaril.Proofs.Logic.Consequence.FirstOrder.Completeness

open Silmaril.Logic.Institution.Examples.UFOL
open Silmaril.Consequence.FirstOrder

variable {S : Signature} {k l m : ℕ}

variable [∀ n, DecidableEq (S.Op n)] [∀ n, DecidableEq (S.Rel n)]

abbrev Proves (g : List (Formula S k)) (a : Formula S k) :=
  (ND.system S).derives [] ⟨k, g, a⟩

theorem infer (r : ND.Rule S k) (hs : r.side = true) (hp : ∀ j ∈ r.prems, (ND.system S).derives [] j) :
    (ND.system S).derives [] r.concl := by
  obtain ⟨ts, ht, he⟩ := Silmaril.Consequence.DerivationSystem.exists_trees hp
  exact ⟨.infer ⟨k, r⟩ _ ts, .infer ⟨hs, he.symm, rfl⟩ ht, rfl⟩

variable {g d : List (Formula S k)} {a b p : Formula S k}

theorem hyp (h : a ∈ g) : Proves g a :=
  infer (.hyp g a) (decide_eq_true h) (fun _ hm => (List.not_mem_nil hm).elim)

theorem weak (w : g ⊆ d) (h : Proves g a) : Proves d a :=
  infer (.weaken g d a) (decide_eq_true w) (List.forall_mem_singleton.mpr h)

theorem tt : Proves g .tt := infer (.ttIntro g) rfl (fun _ hm => (List.not_mem_nil hm).elim)

theorem negI (h : Proves (a :: g) b) (hn : Proves (a :: g) (.not b)) : Proves g (.not a) :=
  infer (.notIntro g a b) rfl (List.forall_mem_cons.mpr ⟨h, List.forall_mem_singleton.mpr hn⟩)

theorem negE (h : Proves g a) (hn : Proves g (.not a)) : Proves g p :=
  infer (.notElim g a p) rfl (List.forall_mem_cons.mpr ⟨h, List.forall_mem_singleton.mpr hn⟩)

theorem dne (h : Proves g (.not (.not a))) : Proves g a :=
  infer (.dne g a) rfl (List.forall_mem_singleton.mpr h)

theorem andI (ha : Proves g a) (hb : Proves g b) : Proves g (.and a b) :=
  infer (.andIntro g a b) rfl (List.forall_mem_cons.mpr ⟨ha, List.forall_mem_singleton.mpr hb⟩)

theorem andL (h : Proves g (.and a b)) : Proves g a :=
  infer (.andLeft g a b) rfl (List.forall_mem_singleton.mpr h)

theorem andR (h : Proves g (.and a b)) : Proves g b :=
  infer (.andRight g a b) rfl (List.forall_mem_singleton.mpr h)

theorem gen {q : Formula S (k + 1)} (h : Proves (g.map Formula.shift) q) : Proves g (.all q) :=
  infer (.allIntro g q) rfl (List.forall_mem_singleton.mpr h)

theorem spec {q : Formula S (k + 1)} (t : Term S k) (h : Proves g (.all q)) : Proves g (q.inst t) :=
  infer (.allElim g q t) rfl (List.forall_mem_singleton.mpr h)

theorem refl (t : Term S k) : Proves g (.eq t t) :=
  infer (.eqRefl g t) rfl (fun _ hm => (List.not_mem_nil hm).elim)

theorem eqE {s t : Term S k} (q : Formula S (k + 1)) (he : Proves g (.eq s t))
    (h : Proves g (q.inst s)) : Proves g (q.inst t) :=
  infer (.eqElim g q s t) rfl (List.forall_mem_cons.mpr ⟨he, List.forall_mem_singleton.mpr h⟩)

private def stable (j : ND.Seq S) :=
  ∀ {l} (σ : Sub S j.k l), Proves (j.ctx.map σ.form) (σ.form j.goal)

private theorem stable_step (r : ND.Rule S k) (hs : r.side = true)
    (hp : ∀ j ∈ r.prems, stable j) : stable r.concl := by
  cases r <;> simp only [ND.Rule.prems, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true] at hp <;> intro l σ <;> change Sub S k l at σ <;>
    simp only [ND.Rule.concl, Sub.form, Sub.form_inst]
  case hyp => exact hyp (List.mem_map_of_mem (of_decide_eq_true hs))
  case weaken g d a =>
    have h : g ⊆ d := of_decide_eq_true hs
    exact weak (by grind) (hp σ)
  case ttIntro => exact tt
  case notIntro => exact negI (hp.1 σ) (hp.2 σ)
  case notElim => exact negE (hp.1 σ) (hp.2 σ)
  case dne => exact dne (hp σ)
  case andIntro => exact andI (hp.1 σ) (hp.2 σ)
  case andLeft => exact andL (hp σ)
  case andRight => exact andR (hp σ)
  case allIntro =>
    apply gen
    simpa only [List.map_map, Function.comp_def, Sub.form_shift] using hp σ.lift
  case allElim => exact spec _ (hp σ)
  case eqRefl => exact refl _
  case eqElim =>
    exact eqE _ (hp.1 σ) (by simpa only [Sub.form_inst] using hp.2 σ)

theorem replace (σ : Sub S k l) (h : Proves g a) : Proves (g.map σ.form) (σ.form a) := by
  have sound : (ND.system S).LocallySound (fun (_ : Unit) => stable) :=
    fun _ r _ _ ⟨hs, hp, hc⟩ prem => hc ▸ stable_step r.2 hs (hp ▸ prem)
  exact Silmaril.Consequence.DerivationSystem.derives_soundFor sound _ _ h ()
    (fun _ hm => (List.not_mem_nil hm).elim) σ

end Silmaril.Proofs.Logic.Consequence.FirstOrder.Completeness
