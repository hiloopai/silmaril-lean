module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering.Native

/-! # Evaluation of the derived Map terms -/

public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering.Native.Proofs
open Core
variable {s : Instance} {D : TypeModel} (B : Tables s D)
local notation "ε" => (Fin.elim0 : TyEnv 0)

theorem atom_eval {d} {Γ : Ctx 0 d} (ρ : @Env 0 d D ε Γ) (x : Op) :
    @Term.eval _ D _ (model B) ε _ _ _ (atom s x) ρ = meaning B x := by
  let _ := D
  exact eq_of_heq ((Ref.mk (F := F s) ⟨0, ty s x⟩ (.op x) Ty.param).eval_term (ty s x).subst_id (model B) _ ρ)

theorem graph_image {A V : Type} (m : Map.Table A V) (f : A → V)
    (h : ∀ k ∈ Map.domain m, m k = some (f k)) :
    Map.graph m = (fun k => (k, f k)) '' Map.domain m := by
  ext ⟨k, v⟩
  constructor
  · intro e
    have hk : k ∈ Map.domain m := (Map.domain_eq m) ▸ Set.mem_image_of_mem Prod.fst e
    exact ⟨k, hk, Map.graph_injOn m (h k hk) e rfl⟩
  · rintro ⟨j, hj, e⟩
    rw [← e]; exact h j hj

variable (ρ : @Env _ _ D ε (args s)) (isa : Bool) (q : Quant)

theorem entry_eval :
    @Term.eval _ D _ (model B) ε _ _ _ (entry s isa q) ρ = true ↔
      q.entries (B.read (ρ 0)) (fun k v => ρ 1 k v = true) := by
  classical
  cases isa <;> cases q <;>
    simp only [entry, Term.eval, atom_eval, meaning, Quant.entries, Map.allEntries, Map.anyEntry]
  · exact decide_eq_true_iff
  · change (!decide (∀ u ∈ Map.graph (B.read (ρ 0)), (!ρ 1 u.1 u.2) = true)) = true ↔ _
    simp
    exact exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ => (Bool.not_eq_false' _).to_iff
  · erw [decide_eq_true_iff]; exact forall_congr' fun _ => imp_congr decide_eq_true_iff Iff.rfl
  · erw [decide_eq_true_iff]; exact exists_congr fun _ => and_congr decide_eq_true_iff Iff.rfl

theorem full_eval :
    @Term.eval _ D _ (model B) ε _ _ _ (full s) ρ = true ↔ Map.graph (B.read (ρ 0)) = Set.univ := by
  classical
  simp only [full, Term.eval, atom_eval, meaning, Set.eq_univ_iff_forall]
  erw [decide_eq_true_iff, funext_iff]; exact forall_congr' fun _ => decide_eq_true_iff

variable (P : Value D s.pred) (m : Value D s.map)

theorem corrected :
    eval B (lower s isa .corrected q) P m = true ↔ q.pairs (B.read m) (fun k v => P k v = true) := by
  cases q <;> simp only [eval, Term.value, lower, Term.eval, atom_eval, meaning, Quant.pairs]
  · erw [Bool.and_eq_true, entry_eval, full_eval, Map.allPairs_iff]; rfl
  · erw [Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, entry_eval, full_eval, Map.anyPair_iff]; rfl

theorem agrees {A B : Type} (t : Map.Table A B) :
    (∀ f : A → B → Bool, q.pairs t (fun k v => f k v = true) ↔
      q.entries t (fun k v => f k v = true)) ↔ Map.graph t = Set.univ := by
  classical
  have h : (∀ p : A → B → Prop, q.pairs t p ↔ q.entries t p) ↔ Map.graph t = Set.univ := by
    cases q
    · exact Map.all_agrees_iff t
    · exact Map.any_agrees_iff t
  rw [← h]
  refine ⟨fun e p => ?_, fun e _ => e _⟩
  simpa only [decide_eq_true_iff] using e (fun k v => decide (p k v))

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering.Native.Proofs
