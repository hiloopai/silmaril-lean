module

public import Silmaril.Logic.HOL4.FromLem.Shared.Syntax
import Std.Data.String.ToNat

public section
namespace Silmaril.Logic.HOL4.FromLem.Shared.Proofs
open Lem
variable {O : TypeOps} {B : Library O} {S : Signature O} {n : Nat} {s : Core.Scheme}
  (N : Model S) {Δ : List (Ty O n)} (σ : Fin n → Ty O 0)
  (η : Env N.families (Δ.map (Fam.subst σ)))

private theorem const (c : Instance O n) (h : c.visible S) :
    HEq (((Term.const c h).subst σ).denote N η) (N.value c.key _ h (c.subst σ).args) := by
  have drop {A A' : Ty O 0} (e : A = A') (x : Term S _ A) :
      HEq ((e ▸ x).denote N η) (x.denote N η) := by cases e; rfl
  exact drop (c.subst_type σ) (.const (c.subst σ) h)

private theorem apply_id {X Y X' Y' : Type} (x : X = X') (y : Y = Y')
    {f : (X → X) → Y} {g : (X' → X') → Y'} (h : HEq f g) : HEq (f id) (g id) := by
  cases x; cases y; cases h; rfl

theorem read (p : Port B S s) (τ : Fin s.arity → Ty O n) :
    HEq (((p.term τ).subst σ).denote N η) (p.read N (fun i => (τ i).subst σ)) := by
  obtain ⟨q, z, h⟩ := p
  have e := const N σ η ⟨q, z.scheme, τ⟩ h
  cases z with
  | direct _ => exact e
  | tagged =>
    exact apply_id (congrArg (Value N.families) ((witness O _).subst_comp τ σ))
      (congrArg (Value N.families) ((ty B s.body).subst_comp τ σ)) e

variable {T : Core.TypeModel} {H : Families O} (std : Standard B H)

private noncomputable def meaning (z : Shape B s) (f : ∀ δ, Core.Val δ s.body) :
    z.scheme.Meaning H :=
  match z with
  | .direct _ => fun σ => cast (value_ty std σ s.body).symm (f (params H σ))
  | .tagged => fun σ _ => cast (value_ty std σ s.body).symm (f (params H σ))

private theorem reads (p : Port B S s) (f : ∀ δ, Core.Val δ s.body)
    (std : Standard B N.families) (eq : N.value p.key _ p.declared = meaning std p.form f)
    (τ : Fin s.arity → Ty O 0) : HEq (p.read N τ) (f (params N.families τ)) := by
  obtain ⟨q, z, h⟩ := p
  cases z with
  | direct _ =>
    change HEq (N.value q _ h τ) _
    rw [eq]; exact cast_heq _ _
  | tagged =>
    change HEq (N.value q _ h τ id) _
    rw [eq]; exact cast_heq _ _

variable {t reg w fs} {b : Elaboration.Build t reg w fs}

include std in
theorem realize (L : Scope b B S) (inj : Function.Injective (fun k => (L k).key))
    (M : @Core.Model T b.world.frag) :
    ∃ N : Model S, N.families = H ∧ ∀ k τ, HEq ((L k).read N τ) (M _ k.val.2 (params N.families τ)) := by
  classical
  let v k := meaning std (L k).form (M _ k.val.2)
  have existsValue (q : QName) (a : Scheme O) (ha : S.lookup q = some a) :
      ∃ f : a.Meaning H, ∀ k, (L k).key = q → HEq f (v k) := by
    by_cases has : ∃ k, (L k).key = q
    · obtain ⟨k, rfl⟩ := has
      cases Option.some.inj ((L k).declared.symm.trans ha)
      exact ⟨v k, fun j e => by cases inj e; rfl⟩
    · exact ⟨fun τ => @HOL.defaultValue _ H.toHOL (a.type.subst τ).lower,
        fun k e => False.elim (has ⟨k, e⟩)⟩
  let N : Model S := ⟨H, fun q a ha => (existsValue q a ha).choose⟩
  exact ⟨N, rfl, fun k => reads N (L k) _ std
    (eq_of_heq ((existsValue _ _ (L k).declared).choose_spec k rfl))⟩

private theorem namesFree (thy : String) (used : List QName) {k} (stems : Fin k → String)
    (fresh : ∀ i, QName.mk thy (stems i) ∉ used) (distinct : Function.Injective stems) (i : Fin k) :
    Names.keys thy used k stems i = ⟨thy, stems i⟩ := by
  induction k generalizing used with
  | zero => exact i.elim0
  | succ k ih =>
    have h : Names.fresh thy used (stems 0) = ⟨thy, stems 0⟩ := by simp [Names.fresh, fresh]
    cases i using Fin.cases with
    | zero => exact h
    | succ j =>
      change Names.keys thy (_ :: used) k (stems ∘ Fin.succ) j = _
      rw [h]
      refine ih _ _ ?_ (distinct.comp (Fin.succ_injective _)) j
      intro n mem
      rcases List.mem_cons.mp mem with e | old
      · exact n.succ_ne_zero (distinct (congrArg QName.name e))
      · exact fresh _ old

theorem names_key (b : Elaboration.Build t reg w fs) [DecidableEq (Seen b)] (i : Fin (slots b).length) :
    (names b).key i = ⟨"LemGenerated", "lem_decl" ++ toString i.val⟩ := by
  apply namesFree
  · intro j; simp [Names.reserved]
  · exact fun _ _ e => Fin.ext (Nat.repr_injective ((String.append_right_inj "lem_decl").mp e))

end Silmaril.Logic.HOL4.FromLem.Shared.Proofs
