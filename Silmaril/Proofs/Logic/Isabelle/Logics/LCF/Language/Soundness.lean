module

public import Silmaril.Logic.Isabelle.Logics.LCF.Language.Laws

public section
namespace Silmaril.Proofs.Logic.Isabelle.Logics.LCF

open Silmaril.Logic.Isabelle.Logics.LCF OmegaCompletePartialOrder Silmaril.Semantics.Domain

variable {g a b : Ty} (M : Model) (ρ : M.D g)

private theorem slice (t : Tm (.prod g a) b) :
    ωScottContinuous (fun x : M.D a => denote M t (ρ, x)) :=
  (curry (denote M t) ρ).ωScottContinuous

private theorem chain_imp {A : DomainCat.{0}} {p q : A → Prop}
    (h : ChainClosed {x | ¬ p x}) (k : ChainClosed {x | q x}) :
    ChainClosed {x | p x → q x} := by
  have e : {x | p x → q x} = {x | ¬ p x} ∪ {x | q x} := by ext; simp [imp_iff_not_or]
  rw [e]
  exact h.union k

theorem law_sound {p : Form g} (h : Law p) : holds M p ρ := by
  cases h with
  | eq_def => exact ⟨fun e => ⟨e.le, e.ge⟩, fun k => le_antisymm k.1 k.2⟩
  | less_trans => exact fun h k => le_trans h k
  | less_ext => exact fun h => h
  | @mono a b f h x y =>
    let H : M.D a →𝒄 M.D b := denote M h ρ
    exact fun k e => (k (denote M x ρ)).trans (H.monotone e)
  | minimal => exact bot_le
  | fix_eq f => exact fix_eq (denote M f ρ)
  | tr_cases p => exact Flat.bool_cases (denote M p ρ)
  | not_less_other b =>
    intro h
    have e : (!b) = b := Part.some_injective (Flat.eq_of_some_le h)
    cases b <;> cases e
  | not_less_uu b => exact fun h => Part.some_ne_none b (Flat.eq_of_some_le h).symm
  | cond_uu => exact condFun_none _ _
  | cond_tt => exact condFun_true _ _
  | cond_ff => exact condFun_false _ _
  | surj_pairing | fst | snd | inl_strict | inr_strict | beta | eta => rfl
  | input_sub | sub_input => rfl
  | @inl_def a b => exact fun h e => h (congrArg (fun z : StrictSum (M.D a) (M.D b) => z.val.1) e)
  | @inr_def a b => exact fun h e => h (congrArg (fun z : StrictSum (M.D a) (M.D b) => z.val.2) e)
  | when_uu f h => exact when_bot (denote M f ρ) (denote M h ρ)
  | when_inl f h => exact fun k => when_inl (denote M f ρ) (denote M h ρ) k
  | when_inr f h => exact fun k => when_inr (denote M f ρ) (denote M h ρ) k
  | exhaustion z => exact exhaustion (denote M z ρ)
  | void_cases => exact Part.eq_none_iff.mpr fun x => Empty.elim x
  | induct p f =>
    exact fun h k e => fix_induction (P := fun x => holds M p (ρ, x)) (f := denote M f ρ) k h e
  | adm_less t u => exact ChainClosed.le_of_continuous (slice M ρ t) (slice M ρ u)
  | adm_not_less t _ =>
    exact fun c h k => h 0 (((slice M ρ t).monotone (le_ωSup c 0)).trans k)
  | adm_not_free => exact fun _ h => h 0
  | adm_subst p t =>
    exact fun h => ChainClosed.preimage (slice M ρ t) (S := {x | holds M p (ρ, x)}) h
  | adm_conj => exact fun h k => ChainClosed.inter h k
  | adm_disj => exact fun h k => ChainClosed.union h k
  | @adm_imp a p q =>
    exact chain_imp (A := M.D a) (p := fun x => holds M p (ρ, x)) (q := fun x => holds M q (ρ, x))
  | adm_all => exact fun h c k y => h y c (fun n => k n y)

theorem fixedPoint_iff (A : DomainCat.{0}) (f : A →𝒄 A) (z : A) :
    (f z = z ∧ ∀ P : Set A, ChainClosed P → ⊥ ∈ P → (∀ x ∈ P, f x ∈ P) → z ∈ P) ↔
      z = fix f := by
  constructor
  · rintro ⟨hf, ind⟩
    apply le_antisymm _ (fix_le hf.le)
    exact ind {x | x ≤ fix f} (ChainClosed.le_of_continuous ωScottContinuous.id
      ωScottContinuous.const) bot_le (fun _ h => (f.monotone h).trans (fix_eq f).le)
  · rintro rfl
    exact ⟨fix_eq f, fun _ h b step => fix_mem ⟨b, h⟩ step⟩

end Silmaril.Proofs.Logic.Isabelle.Logics.LCF
