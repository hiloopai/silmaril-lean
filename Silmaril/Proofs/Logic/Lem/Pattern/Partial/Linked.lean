module

public import Silmaril.Logic.Lem.Pattern.Partial.Linked.Defs

public section
namespace Silmaril.Logic.Lem.Pattern.Partial.Linked.Image.Proofs
open Core

variable {D : TypeModel} {O : @Observations D} {F : Fragment} {M : @Model D F}
  (i : Inputs (O := O) M) (δ : TyEnv 2) (σ : Env δ scope.ctx)

theorem accepts {D : TypeModel} {O : @Observations D} {F : Fragment} {M : @Model D F}
    {n : Nat} {a b : Ty n} {l : Locals n} (R : Resolver M n) (L : Includes M Lists.model)
    (v : Unary (O := O) M a b) (e : Term F l.ctx b) (q : Pat M b) (hq : q.Linear)
    (δ : TyEnv n) (σ : Env δ l.ctx) :
    (atInput R L e [⟨.via v.2 .wild, by simp [Pat.Linear, Pat.scope], .bool true⟩,
      ⟨q, hq, .bool false⟩]).eval M δ σ = true ↔ ∃ y, e.eval M δ σ = v.1.value M δ y := by
  erw [atInput_iff]
  constructor
  · rintro (⟨j, hj⟩ | ⟨_, bad⟩)
    · obtain ⟨⟨c, τ, hc, hm, he⟩, _⟩ := First.spec δ hj
      rcases j with _ | _ | j
      · cases Option.some.inj hc
        obtain ⟨y, hy, _⟩ := hm
        exact ⟨y, hy⟩
      · cases Option.some.inj hc
        exact Bool.noConfusion he
      · cases hc
    · exact Bool.noConfusion bad
  · rintro ⟨y, h⟩
    have hm : (Pat.via v.2 .wild).Matches δ (e.eval M δ σ) l σ σ := ⟨y, h, rfl⟩
    exact .inl ⟨0, .hit hm⟩

private theorem keep_iff :
    (keep i).eval M δ σ = true ↔ ∃ y, arg.eval M δ σ = i.just.1.value M δ y :=
  accepts i.resolver i.lists i.just arg i.nothing.pat _ δ σ

private theorem selects {y : Val δ B} (h : arg.eval M δ σ = i.just.1.value M δ y) :
    (project i).eval M δ σ = y :=
  (atInput_iff i.resolver i.lists arg [projection i] δ σ y).mpr (.inl ⟨0, .hit (c := projection i) (σ := σ.push y) ⟨y, h, rfl⟩⟩)

theorem mem (f : Val δ A → Val δ Opt) (xs : Val δ (Sugar.Sets.ty A)) (y : Val δ B) :
    i.codec.members δ B ((body i).value M δ f xs) y = true ↔
      ∃ x, i.codec.members δ A xs x = true ∧ f x = i.just.1.value M δ y := by
  let ρ : Env δ l.ctx := Fin.cases xs (Fin.cases f (fun j => j.elim0))
  let L : Sugar.Library M := ⟨i.resolver.data, i.lists⟩
  change i.codec.members δ B (i.codec.write.eval M δ ρ (((expr i).lower L).eval M δ ρ)) y = true ↔ _
  rw [i.codec.write_eq, Sugar.Sets.Codec.members, cast_cast, cast_eq]
  unfold expr
  erw [guardedImage δ ρ _ _ _ _ _ _ _ (fun _ _ _ _ _ _ => Iff.rfl)]
  constructor
  · rintro ⟨x, σ, hx, hσ, hg, hy⟩
    cases hσ
    change i.codec.read.eval M δ ρ xs x = true at hx
    rw [i.codec.read_eq] at hx
    obtain ⟨z, hz⟩ := (keep_iff i δ _).mp hg
    exact ⟨x, hx, ((selects i δ _ hz).symm.trans hy) ▸ hz⟩
  · rintro ⟨x, hx, hy⟩
    refine ⟨x, ρ.push x, ?_, rfl, (keep_iff i δ _).mpr ⟨y, hy⟩, selects i δ _ hy⟩
    change i.codec.read.eval M δ ρ xs x = true
    rw [i.codec.read_eq]; exact hx

end Silmaril.Logic.Lem.Pattern.Partial.Linked.Image.Proofs
