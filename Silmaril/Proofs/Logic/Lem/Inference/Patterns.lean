module

public import Silmaril.Logic.Lem.Inference.Defs
public import Silmaril.Logic.Lem.Inference.Unify.Thms
public import Silmaril.Logic.Lem.Core.Thms

/-! # Substitution and interpretation of Core type patterns -/

public section

namespace Silmaril.Logic.Lem.Inference.Proofs

open Pattern

variable {n m k : Nat} (δ : Fin n → Core.Ty m) (ρ : Nat → Core.Ty m)
  (σ : Subst (@Head.arity n)) (params : Fin k → Pattern n)

theorem decode_arrow (a b : Pattern n) :
    decode δ ρ (arrow a b) = .arr (decode δ ρ a) (decode δ ρ b) := rfl

theorem decode_subst (p : Pattern n) :
    decode δ ρ (p.subst σ) = decode δ (fun x => decode δ ρ (σ x)) p := by
  induction p <;> simp [decode, Mono.subst, *]

theorem decode_encode (a : Core.Ty k) :
    decode δ ρ (encode params a) = a.subst (fun i => decode δ ρ (params i)) := by
  induction a <;> simp [encode, decode_arrow, decode, applyHead, Core.Ty.subst, Core.mappedArgs_eq, *]
  case prod a b ha hb => exact hb

theorem decode_rigid (a : Core.Ty n) :
    decode δ ρ (encode rigid a) = a.subst δ := decode_encode δ ρ rigid a

theorem encode_subst (a : Core.Ty m) (args : Fin m → Core.Ty k) :
    encode params (a.subst args) = encode (fun i => encode params (args i)) a := by
  induction a <;> simp [encode, Core.Ty.subst, Core.mappedArgs_eq, *]

private theorem map_two {α β : Type} (f : α → β) (a b : α) :
    (fun i : Fin 2 => f (Fin.cases a (fun _ => b) i)) =
      Fin.cases (f a) (fun _ => f b) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem subst_arrow (a b : Pattern n) :
    (arrow a b).subst σ = arrow (a.subst σ) (b.subst σ) :=
  congrArg (Mono.con Head.arr) (map_two (Mono.subst σ) a b)

theorem subst_encode (a : Core.Ty k) :
    (encode params a).subst σ = encode (fun i => (params i).subst σ) a := by
  induction a <;> simp [encode, subst_arrow, Mono.subst, map_two, *]
  all_goals funext i; exact Fin.elim0 i

theorem subst_rigid (a : Core.Ty n) : (encode rigid a).subst σ = encode rigid a := by
  rw [subst_encode]
  congr 1
  funext i
  simp [rigid, Mono.subst]
  funext j
  exact Fin.elim0 j

private theorem applyHead_inj (h : Head n) (as bs : Fin h.arity → Core.Ty m)
    (he : applyHead δ h as = applyHead δ h bs) : as = bs := by
  funext i
  cases h with
  | param | bool | nat => exact Fin.elim0 i
  | named c sizes =>
    simp only [applyHead, Core.nominalArgs_eq] at he
    exact congrFun (eq_of_heq (Core.Ty.named.inj he).2.2) i
  | list =>
    change Fin 1 at i
    have : i = (0 : Fin 1) := by omega
    subst i
    exact Core.Ty.list.inj he
  | prod | arr =>
    simp only [applyHead, Core.Ty.prod.injEq, Core.Ty.arr.injEq] at he
    change Fin 2 at i
    have : i = (0 : Fin 2) ∨ i = (1 : Fin 2) := by omega
    rcases this with rfl | rfl
    · exact he.1
    · exact he.2

theorem decode_eq_iff (τ : Nat → Core.Ty m) (p : Pattern n) :
    decode δ ρ p = decode δ τ p ↔ ∀ x ∈ p.vars, ρ x = τ x := by
  induction p with
  | var => simp [decode, Mono.vars]
  | con h ts ih =>
    constructor
    · intro he x hx
      obtain ⟨i, hi⟩ := Mono.mem_vars_con.mp hx
      exact (ih i).mp (congrFun (applyHead_inj δ h _ _ he) i) x hi
    · intro he
      exact congrArg (applyHead δ h) (funext fun i =>
        (ih i).mpr fun x hx => he x (Mono.mem_vars_con.mpr ⟨i, hx⟩))

private theorem decode_instance (p : Pattern 0) (args : Fin m → Core.Ty k) :
    (decode Fin.elim0 ρ p).subst args = decode Fin.elim0 (fun x => (ρ x).subst args) p := by
  induction p with
  | var => rfl
  | con h ts ih =>
    cases h with
    | param i => exact Fin.elim0 i
    | bool | nat | list | prod | arr | named => simp [decode, applyHead, Core.Ty.subst, Core.mappedArgs_eq, ih]

theorem scheme_instances (p : Pattern 0) (a : Core.Ty m) :
    (∃ args, p.scheme.body.subst args = a) ↔ ∃ ρ, decode Fin.elim0 ρ p = a := by
  let xs := p.parameters
  constructor
  · rintro ⟨args, e⟩
    exact ⟨_, (decode_instance (quantify xs) p args).symm.trans e⟩
  · rintro ⟨ρ, rfl⟩
    let args := fun i : Fin xs.length => ρ xs[i.val]
    refine ⟨args, (decode_instance (quantify xs) p args).trans ?_⟩
    apply (decode_eq_iff Fin.elim0 _ _ p).mpr
    intro x hx
    have hm : x ∈ xs := List.mem_eraseDups.mpr hx
    have hi := List.idxOf_lt_length_iff.mpr hm
    simp only [quantify, hi, ↓reduceDIte, Core.Ty.subst, args, List.getElem_idxOf]

end Silmaril.Logic.Lem.Inference.Proofs
