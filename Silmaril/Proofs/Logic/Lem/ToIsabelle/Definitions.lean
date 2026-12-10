module

public import Silmaril.Logic.Lem.ToIsabelle.Declarations

public section

namespace Silmaril.Logic.Lem.ToIsabelle.Proofs

open Core Declaration

variable {T : Core.TypeModel} {F G : Fragment} {n : Nat} {a b : Ty n}

theorem value_eq (N : Table T F) (t : Term F (Fin.elim0 : Ctx n 0) a) (δ : TyEnv n) :
    value N t δ = nativeEquiv T δ a (t.value (decodeTable N) δ) := by
  unfold value
  dsimp only
  refine congrArg (nativeEquiv T δ a) ((encode T δ _ _).symm_apply_eq.mpr ?_)
  exact (fits t).denote _ (fun j => j.elim0)

private theorem eval_cast (M : Model F) (δ : TyEnv n) (t : Term F Fin.elim0 a) (e : a = b)
    (xs : Env δ Fin.elim0) :
    HEq ((e ▸ t).eval M δ xs) (t.eval M δ xs) := by cases e; rfl

variable (defs : Definitions F G) (s : Scheme) (c : G.Const s)

private theorem lhs_eval (M : Model (F.sum G)) (δ : TyEnv s.arity) (xs : Env δ Fin.elim0) :
    (lhs s c).eval M δ xs = M s (.inr c) δ := by
  apply eq_of_heq
  refine (eval_cast M δ (.global (name s c)) (name_type s c) xs).trans ?_
  exact cast_heq _ _

theorem equation_iff (N : Table T (F.sum G)) :
    (equation defs s c).valid N ↔
      ∀ δ, N s (.inr c) δ = value (N.reduct Hom.left) (defs s c) δ := by
  refine forall_congr' fun (δ : TyEnv s.arity) => ?_
  refine ((lhs_fits defs s c).valid_equation_iff (decodeTable N) δ (rhs_fits defs s c)).trans ?_
  simp only [lhs_eval, rhs, Term.eval_map, value_eq]
  constructor
  · intro h
    exact (nativeEquiv T δ s.body).symm_apply_eq.mp (h (fun i => i.elim0))
  · intro h xs
    have e : xs = (fun i => i.elim0) := funext (fun i => i.elim0)
    rw [e]
    exact (nativeEquiv T δ s.body).symm_apply_eq.mpr h

theorem extension_iff (P : Table T F) (N : Table T (F.sum G)) :
    N = extend defs P ↔
      N.reduct Hom.left = P ∧ ∀ s c, (equation defs s c).valid N := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun s c => (equation_iff defs s c _).mpr (fun _ => rfl)⟩
  · rintro ⟨rfl, h⟩
    funext s c δ
    cases c with
    | inl c => rfl
    | inr c => exact (equation_iff defs s c N).mp (h s c) δ

theorem decode_extend (N : Table T F) :
    decodeTable (extend defs N) = defs.extend (decodeTable N) := by
  funext s c δ
  cases c <;> simp [decodeTable, extend, Definitions.extend, Definitions.model, Model.sum, value_eq]

theorem entails_defined_iff (ps : Set (Core.Sentence (F.sum G))) (q : Core.Sentence (F.sum G)) :
    (plain.room (F.sum G)).Entails (equations defs ∪ translate '' ps) (translate q) ↔
      ∀ (U : Core.TypeModel) (M : @Model U F),
        (∀ p ∈ ps, p.holds ⟨U, defs.extend M⟩) → q.holds ⟨U, defs.extend M⟩ := by
  constructor
  · intro h U M hps
    let N : Target (F.sum G) := ⟨U, extend defs (encodeTable M)⟩
    have e : restrict N = ⟨U, defs.extend M⟩ := by
      simp [N, restrict, decode_extend]
    rw [← e, ← satisfaction]
    apply h N
    rintro _ (⟨s, c, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact ((extension_iff defs (encodeTable M) _).mp rfl).2 s c
    · exact (satisfaction N p).mpr (e.symm ▸ hps p hp)
  · rintro h ⟨U, N⟩ hps
    have e := (extension_iff defs (N.reduct Hom.left) N).mpr
      ⟨rfl, fun s c => hps _ (.inl ⟨s, c, rfl⟩)⟩
    have er : restrict ⟨U, N⟩ = ⟨U, defs.extend (decodeTable (N.reduct Hom.left))⟩ :=
      congrArg (Core.Interpretation.mk U) ((congrArg decodeTable e).trans (decode_extend defs _))
    apply (satisfaction ⟨U, N⟩ q).mpr
    rw [er]
    apply h
    intro p hp
    rw [← er]
    exact (satisfaction ⟨U, N⟩ p).mp (hps _ (.inr ⟨p, hp, rfl⟩))

end Silmaril.Logic.Lem.ToIsabelle.Proofs
