module

public import Silmaril.SSA.AssertionCompleteness.Schema.Defs
import Silmaril.Proofs.SSA.AssertionCompleteness.Schema.Search
import Silmaril.Proofs.SSA.AssertionCompleteness.Search
import Silmaril.Proofs.SSA.AssertionCompleteness.Observation

public section

namespace Silmaril.SSA.AssertionCompleteness.Schema.Proofs

open _root_.SSA
open Nat.Partrec (Code)
open AssertionCompleteness.Proofs (spin_den equivalent_iff re_down)

private noncomputable def template (p : Prog V .unit) : Template :=
  ⟨zero.code [], inc.code [], p.code []⟩

private theorem literal_good (p : Prog V .unit) (w : World) (n : ℕ) :
    Good w ((realize w.model ((template p).literal n)).den .unit .unit) (Depth w n) := by
  induction n with
  | zero =>
    simpa only [Template.literal, template, Prog.den] using zero_good w
  | succ n ih =>
    simp only [Template.literal, realize, Ref.RTm.den, template, Prog.den]
    exact ih.bind (inc_good w n)

private theorem pure_region (p : Prog V .unit) (n : ℕ) : Pure ((template p).region n) := by
  have hl : Pure ((template p).literal n) := by
    induction n with
    | zero => exact zero.pure []
    | succ _ ih => exact ⟨inc.pure [], ih⟩
  exact ⟨p.pure [], hl⟩

theorem universal_template :
    ∃ t : Template, (∀ n, Pure (t.region n)) ∧
      ∀ (K : World → Prop), K naturals →
        ∀ n, t.Valid K n ↔ ¬ ((Denumerable.ofNat Code n).eval 0).Dom := by
  obtain ⟨p, hp⟩ := exists_search
  refine ⟨template p, pure_region p, ?_⟩
  intro K hK n
  have eq (w : World) :
      (realize w.model ((template p).region n)).den .unit =
      Tree.bind ((realize w.model ((template p).literal n)).den .unit .unit) (p.run w) := by
    simp only [Template.region, template, realize, Ref.RTm.den, Ref.Model.val, Prog.den]
  constructor
  · intro valid hd
    have hr : (realize naturals.model ((template p).region n)).den .unit = Tree.ret .unit := by
      rw [eq]
      rcases (literal_good p naturals n).bind (fun x hx => (hp naturals n x hx).1 hd) with
        ⟨hn, _⟩ | ⟨u, hy, _⟩
      · exact (hn honest_naturals).elim
      · exact hy
    have same := (equivalent_iff _ (fun _ => .inl hr) (fun γ => .inr (spin_den γ))).mp
      (valid naturals hK) .unit ⟨SepAlg.emp, trivial⟩
    exact Tree.bot_ne_ret _ ((spin_den _).symm.trans (same.symm.trans hr))
  · intro hn w _
    have hb : (realize w.model ((template p).region n)).den .unit = ⊥ := by
      rw [eq]
      exact (literal_good p w n).bind_bot fun x hx => (hp w n x hx).2 hn
    exact (equivalent_iff _ (fun _ => .inr hb) (fun γ => .inr (spin_den γ))).mpr
      (fun γ _ => hb.trans (spin_den γ).symm)

theorem schematic_limit :
    ∃ t : Template, (∀ n, Pure (t.region n)) ∧
      ∀ (K : World → Prop), K naturals → ¬ REPred (t.Valid K) := by
  obtain ⟨t, ht, hv⟩ := universal_template
  refine ⟨t, ht, fun K hK re => ComputablePred.halting_problem_not_re 0 (re_down ?_ re)⟩
  refine ⟨Encodable.encode, Primrec.encode.to_comp, fun c => ?_⟩
  rw [hv K hK, Denumerable.ofNat_encode]

theorem effective_gap :
    ∃ t : Template, (∀ n, Pure (t.region n)) ∧
      ∀ (K : World → Prop), K naturals → ∀ proves : ℕ → Prop, REPred proves →
        (∀ n, proves n → Equivalent (realize naturals.model (t.region n)) spin) →
        ∃ n, t.Valid K n ∧ ¬ proves n := by
  obtain ⟨t, ht, hv⟩ := universal_template
  refine ⟨t, ht, fun K hK p hRe sound => ?_⟩
  by_contra! complete
  apply ComputablePred.halting_problem_not_re 0 (re_down ?_ hRe)
  refine ⟨Encodable.encode, Primrec.encode.to_comp, fun c => ?_⟩
  have spec := hv K hK (Encodable.encode c)
  have one := hv (fun w => w = naturals) rfl (Encodable.encode c)
  rw [Denumerable.ofNat_encode] at spec one
  exact ⟨fun h => complete _ (spec.mpr h), fun h => one.mp (fun _ hw => hw.symm ▸ sound _ h)⟩

theorem computable_region (t : Template) {α β : Type} [Primcodable α] [Primcodable β]
    (a : Arrow .unit V → α) (b : Reg S [] (.arr .unit) → β) {s : α → α} {f : α → β}
    (hs : Computable s) (hf : Computable f)
    (hs' : ∀ u, a (.slet t.succ u) = s (a u))
    (hf' : ∀ u, b (.app (.slet t.run u) .unit) = f (a u)) :
    Computable (fun n => b (t.region n)) := by
  have h : Computable (fun n : ℕ => n.rec (motive := fun _ => α) (a t.zero) (fun _ x => s x)) :=
    Computable.nat_rec Computable.id (Computable.const _)
      (hs.comp (Computable.snd.comp Computable.snd)).to₂
  have eq (n : ℕ) : n.rec (motive := fun _ => α) (a t.zero) (fun _ x => s x) = a (t.literal n) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Template.literal, hs', ih]
  exact (hf.comp (h.of_eq eq)).of_eq (fun n => (hf' (t.literal n)).symm)

end Silmaril.SSA.AssertionCompleteness.Schema.Proofs
