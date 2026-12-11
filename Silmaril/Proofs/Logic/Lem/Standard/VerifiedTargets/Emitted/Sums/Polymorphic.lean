module
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Sums.Polymorphic.Defs
import Silmaril.Logic.Lem.Shallow.Notation
import all Init.Data.Repr

public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Sums.Polymorphic.Proofs
open Core
variable {w : Elaboration.World} (L : Inputs w) (op : Principal w) (δ : TyEnv 4)

theorem logical {n d} {Γ : Ctx n d} (α : TyEnv n) (p : Quantified.Law fragment Γ) :
    letI := w.types
    p.logical operators (model L op) α := by
  classical
  induction p with
  | eq l r => exact fun _ _ => decide_eq_true_iff
  | all a p ih => exact ⟨fun _ => decide_eq_true_iff, ih⟩

theorem rows_iff :
    letI := w.types
    (∀ p ∈ rows, p.holds (model L op) δ (fun i => i.elim0)) ↔ Equations L δ (op δ) := by
  simp only [rows, List.forall_mem_cons]
  constructor
  · rintro ⟨ll, rr, lr, rl, _⟩ f g x y
    cases x <;> cases y
    · exact ll f g _ _
    · exact lr f g _ _
    · exact rl f g _ _
    · exact rr f g _ _
  · intro h
    exact ⟨fun f g x y => h f g (.inl x) (.inl y), fun f g x y => h f g (.inr x) (.inr y),
      fun f g x y => h f g (.inl x) (.inr y), fun f g x y => h f g (.inr x) (.inl y), by simp⟩

private theorem unpack_encode (i j : Fin 4) (x : X δ i ⊕ X δ j) :
    unpack L (params w.types δ i j) (encode L δ i j x) = x := by
  let _ : Nonempty (X δ i ⊕ X δ j) := ⟨.inl (δ i).point⟩
  exact Function.leftInverse_invFun (bijective L δ i j).1 x

private noncomputable def tree : @Val _ w.types δ sig.body :=
  fun f g x y =>
    let u := unpack L (params w.types δ 0 2) x
    let v := unpack L (params w.types δ 1 3) y
    Sum.elim (fun a => Sum.elim (f a) (fun _ => token L δ .lt) v)
      (fun c => Sum.elim (fun _ => token L δ .gt) (g c) v) u

private theorem tree_eq : Equations L δ (tree L δ) := by
  intro f g x y
  simp only [tree, unpack_encode]
  cases x <;> cases y <;> rfl

theorem definition_iff (ok : w.rules.isSome) (z : Saved L) :
    letI := w.types
    definition.holds (model L op) δ (fun i => i.elim0) ↔ op δ = w.runtime _ z.sym δ := by
  change (∀ f g x y, op δ f g x y = tree L δ f g x y) ↔ _
  rw [(determined L δ ok z _).mp (tree_eq L δ)]
  constructor
  · intro h; funext f g x y; exact h f g x y
  · intro h; rw [h]; intros; rfl


variable (K : @Model w.types fragment) (isa : Bool) (ok : w.rules.isSome) (z : Saved L)

private theorem observed (ps : List Law) (h : Initial L ps K δ) (p : Law) (hp : p ∈ ps) :
    letI := w.types
    Quantified.Same K (model L (K _ .cmp)) δ (p.term operators) := by
  rintro ⟨s, c, σ⟩ hr
  cases c <;> first | rfl | exact h p hp _ hr (by dsimp; decide)

include ok in
theorem assignment_iff (h : Initial L (installed isa) K δ) :
    letI := w.types
    (∀ p ∈ installed isa, (p.term operators).value K δ = true) ↔ K _ .cmp δ = w.runtime _ z.sym δ := by
  let _ := w.types
  have test (p : Law) (hp : p ∈ installed isa) :=
    p.transfer operators (model L (K _ .cmp)) K δ (observed L δ K _ h p hp)
      (logical L (K _ .cmp) δ p) (fun i => i.elim0)
  rw [show (∀ p ∈ installed isa, (p.term operators).value K δ = true) ↔
      ∀ p ∈ installed isa, p.holds (model L (K _ .cmp)) δ (fun i => i.elim0) from
    forall_congr' fun p => imp_congr_right (test p)]
  cases isa
  · simpa [installed] using definition_iff L (K _ .cmp) δ ok z
  · exact (rows_iff L (K _ .cmp) δ).trans (determined L δ ok z _)

include ok in
theorem principal_iff (h : ∀ δ, Initial L (installed isa) K δ) :
    (∀ p ∈ installed isa, (sentence p).holds ⟨w.types, K⟩) ↔ K _ .cmp = w.runtime _ z.sym := by
  constructor
  · intro sats; funext δ
    exact (assignment_iff L δ K isa ok z (h δ)).mp (fun p hp => sats p hp δ (fun i => i.elim0))
  · intro e p hp δ ρ
    rw [show ρ = (fun i => i.elim0) from funext fun i => i.elim0]
    exact (assignment_iff L δ K isa ok z (h δ)).mpr (congrFun e δ) p hp
private def symbols : List (Σ s, Sym s) :=
  [⟨_, .all⟩, ⟨_, .eq⟩, ⟨_, .cmp⟩, ⟨_, .left⟩, ⟨_, .right⟩,
    ⟨_, .lt⟩, ⟨_, .gt⟩, ⟨_, .pair⟩, ⟨_, .pairCase⟩, ⟨_, .sumCase⟩]

private theorem in_symbols {s} (c : Sym s) : ⟨s, c⟩ ∈ symbols := by
  cases c <;> simp [symbols]

private theorem distinct (isa : Bool) : (symbols.map fun x => name isa x.2).Nodup := by
  cases isa <;> decide +kernel

private theorem either_inj {n} (σ τ : Fin 2 → Ty n) :
    either.subst σ = either.subst τ ↔ σ = τ := by
  simp only [Ty.subst, mappedArgs_eq]
  exact ⟨fun h => eq_of_heq (Ty.named.inj h).2.2, fun h => by rw [h]⟩

private theorem args_inj {n s} (c : Sym s) (σ τ : Fin s.arity → Ty n)
    (h : s.body.subst σ = s.body.subst τ) : σ = τ := by
  cases c
  case left | right => exact (either_inj σ τ).mp (Ty.arr.inj h).2
  all_goals
    simp only [sig, Comparison.comp, Ty.subst, Ty.arr.injEq, Ty.prod.injEq, and_self, and_true] at h
    simp [funext_iff, Fin.forall_fin_succ, *]

theorem typed_key_injective {n} (isa : Bool) :
    Function.Injective (fun r : Ref fragment n => (name isa r.sym, r.type)) := by
  rintro ⟨s, x, σ⟩ ⟨t, y, τ⟩ h
  have e := List.inj_on_of_nodup_map (distinct isa) (in_symbols x) (in_symbols y) (congrArg Prod.fst h)
  cases e
  cases args_inj x σ τ (congrArg Prod.snd h)
  rfl

open scoped Shallow
set_option maxRecDepth 65536 in
theorem read_exported (isa) (p : Law) (mem : p ∈ exported isa) :
    readLaw isa p (fields isa p) = some (p.term operators) := by
  apply (Quantified.read_iff ..).mpr
  refine ⟨?_, rfl⟩
  cases isa <;> simp [exported, rows] at mem
  · rcases mem with rfl | rfl | rfl | rfl | rfl <;> lem_rfl
  · rcases mem with rfl | rfl | rfl | rfl <;> lem_rfl

theorem decode_map (isa : Bool) (ps : List Law) (mem : ps ⊆ exported isa) :
    decode isa ps (ps.map (fields isa)) = some (ps.map (·.term operators)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons, decode, read_exported isa p (mem List.mem_cons_self),
      ih (fun _ h => mem (List.mem_cons_of_mem _ h))]
    rfl

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Sums.Polymorphic.Proofs
