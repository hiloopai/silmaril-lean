module

public import Silmaril.Proofs.Logic.Consequence.FirstOrder.Completeness.Model
public import Silmaril.Proofs.Logic.Consequence.FirstOrder.Completeness.Countable

/-! Retract a countable language onto the finitely many symbols used by the end sequent. -/

@[expose] public section

namespace Silmaril.Proofs.Logic.Consequence.FirstOrder.Completeness

open Silmaril.Logic.Institution.Examples.UFOL
open Silmaril.Consequence.FirstOrder

variable {S : Signature} {k l m : ℕ}

open CategoryTheory

/-- Each inhabited symbol family gets a countable supply of names. -/
private abbrev Names (α : Type) := {_i : ℕ // Nonempty α}
private def language (S : Signature) : Signature :=
  ⟨fun n => Names (S.Op n), fun n => Names (S.Rel n)⟩

abbrev Symbol (S : Signature) := (Σ n, S.Op n) ⊕ (Σ n, S.Rel n)
private def op {n} (x : S.Op n) : Symbol S := .inl ⟨n, x⟩
private def rel {n} (x : S.Rel n) : Symbol S := .inr ⟨n, x⟩

private def ops : Term S k → List (Symbol S)
  | .var _ => []
  | .app o xs => op o :: (List.ofFn fun i => ops (xs i)).flatten

private def symbols : {k : ℕ} → Formula S k → List (Symbol S)
  | _, .tt => []
  | _, .eq a b => ops a ++ ops b
  | _, .rel r xs => rel r :: (List.ofFn fun i => ops (xs i)).flatten
  | _, .not p => symbols p
  | _, .and p q => symbols p ++ symbols q
  | _, .all p => symbols p

variable (ls : List (Symbol S))

private noncomputable def label {α : Type} (f : α → Symbol S) (x : α) : Names α :=
  by classical exact ⟨ls.idxOf (f x), ⟨x⟩⟩

private noncomputable def unlabel {α : Type} (f : α → Symbol S) (i : Names α) : α :=
  @Function.invFun α (Names α) i.2 (label ls f) i

private theorem recoverLabel {α : Type} {f : α → Symbol S} (hf : Function.Injective f)
    {x : α} (hx : f x ∈ ls) : unlabel ls f (label ls f x) = x := by
  classical
  have : Nonempty α := ⟨x⟩
  have e := Function.invFun_eq (f := label ls f) ⟨x, rfl⟩
  exact hf ((List.idxOf_inj hx).mp (congrArg Subtype.val e.symm)).symm

private noncomputable def encode : S ⟶ language S := ⟨label ls op, label ls rel⟩
private noncomputable def decode : language S ⟶ S := ⟨unlabel ls op, unlabel ls rel⟩

private theorem recoverTerm (t : Term S k) (h : ops t ⊆ ls) :
    (t.map (encode ls)).map (decode ls) = t := by
  induction t with
  | var => rfl
  | app o xs ih =>
    apply congrArg₂ Term.app
    · exact recoverLabel ls (fun _ _ he => by simpa [op] using he) (h (.head _))
    · exact funext fun i => ih i (fun _ hx => h (.tail _ (List.mem_flatten.mpr
        ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, hx⟩)))

private theorem recoverForm (p : Formula S k) (h : symbols p ⊆ ls) :
    (p.map (encode ls)).map (decode ls) = p := by
  induction p with
  | eq a b =>
    exact congrArg₂ Formula.eq (recoverTerm ls a (fun _ hx => h (List.mem_append_left _ hx)))
      (recoverTerm ls b (fun _ hx => h (List.mem_append_right _ hx)))
  | rel r xs =>
    apply congrArg₂ Formula.rel
    · exact recoverLabel ls (fun _ _ he => by simpa [rel] using he) (h (.head _))
    · exact funext fun i => recoverTerm ls (xs i) (fun _ hx => h (.tail _ (List.mem_flatten.mpr
        ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, hx⟩)))
  | tt => rfl
  | not _ ih => exact congrArg Formula.not (ih h)
  | and _ _ ih iq =>
    exact congrArg₂ Formula.and (ih (fun _ hx => h (List.mem_append_left _ hx)))
      (iq (fun _ hx => h (List.mem_append_right _ hx)))
  | all _ ih => exact congrArg Formula.all (ih h)

private theorem recoverSeq (j : ND.Seq S) :
    ∃ (f : S ⟶ language S) (g : language S ⟶ S), (j.map f).map g = j := by
  let ls := (j.goal :: j.ctx).flatMap symbols
  have fix (p) (hp : p ∈ j.goal :: j.ctx) : (p.map (encode ls)).map (decode ls) = p :=
    recoverForm ls p fun _ hx => List.mem_flatMap.mpr ⟨p, hp, hx⟩
  refine ⟨encode ls, decode ls, ?_⟩
  simp only [ND.Seq.map, fix _ (.head _), List.map_map]
  have ctx : j.ctx.map (Formula.map (decode ls) ∘ Formula.map (encode ls)) = j.ctx :=
    (List.map_congr_left (g := id) (fun _ h => fix _ (.tail _ h))).trans (List.map_id _)
  rw [ctx]

variable [∀ n, DecidableEq (S.Op n)] [∀ n, DecidableEq (S.Rel n)]

theorem complete [Nonempty (S.Op 0)] (j : ND.Seq S) (h : ∀ M, j.ValidIn M) :
    (ND.system S).derives [] j := by
  classical
  obtain ⟨f, g, he⟩ := recoverSeq j
  have cop n : Countable ((language S).Op n) := inferInstanceAs (Countable (Names (S.Op n)))
  have crel n : Countable ((language S).Rel n) := inferInstanceAs (Countable (Names (S.Rel n)))
  have : Infinite ((language S).Op 0) :=
    Infinite.of_injective (fun i : ℕ => (⟨i, inferInstance⟩ : Names (S.Op 0)))
      (fun _ _ e => congrArg Subtype.val e)
  have : Countable (Formula (language S) (j.map f).k) := countableForm
  have d : (ND.system (language S)).derives [] (j.map f) := by
    by_contra hn
    obtain ⟨M, hm⟩ := countermodel (k := (j.map f).k) (g := (j.map f).ctx) (a := (j.map f).goal) hn
    apply hm
    intro ρ hctx
    apply (Formula.holds_map f M j.goal ρ).mpr
    apply h ((Structure.reduct f).obj M) ρ
    exact fun p hp => (Formula.holds_map f M p ρ).mp (hctx _ (List.mem_map_of_mem hp))
  rw [← he]
  exact (ND.mapHom g).derives d

end Silmaril.Proofs.Logic.Consequence.FirstOrder.Completeness
