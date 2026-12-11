module

public import Silmaril.Logic.Lem.Pattern.Partial.Linked.Machine.Defs

public section
namespace Silmaril.Logic.Lem.Pattern.Partial.Linked.Machine.Proofs
open Core

variable {D : TypeModel} {O : @Observations D} {F : Fragment} {M : @Model D F} {n : Nat}
  (u : Inputs (O := O) M n) (δ : TyEnv n) {l : Locals n} (ρ : Env δ l.ctx)

private theorem matched (name : String) (x : Val δ V) (σ : Env δ (l.ctx.push W)) :
    (pattern u name).Matches δ x l ρ σ ↔ ∃ w, x = input u δ w ∧ ρ.push w = σ := by
  constructor
  · rintro ⟨_, e, w, rfl, h⟩
    exact ⟨w, e, h⟩
  · rintro ⟨w, e, h⟩
    exact ⟨_, e, w, rfl, h⟩

private theorem stable {a : Ty n} (z : Instance F a) {d e : Nat}
    {Γ : Ctx n d} {Δ : Ctx n e} (ρ : Env δ Γ) (σ : Env δ Δ) :
    (z.val.term z.property).eval M δ ρ = (z.val.term z.property).eval M δ σ := by
  rcases z with ⟨r, rfl⟩; rfl

private theorem wrap_eq {d} {Γ : Ctx n d} (v : Term F Γ W) (η : Env δ Γ) :
    (wrap u v).eval M δ η = (injection u).value M δ (v.eval M δ η) := by
  let σ : Env δ (Ctx.push Fin.elim0 W) := Fin.cases (v.eval M δ η) (fun j => j.elim0)
  change (u.rigid.val.term u.rigid.property).eval M δ η ((u.concrete.val.term u.concrete.property).eval M δ η (v.eval M δ η)) =
    (u.rigid.val.term u.rigid.property).eval M δ σ ((u.concrete.val.term u.concrete.property).eval M δ σ (v.eval M δ η))
  rw [stable δ u.rigid η σ, stable δ u.concrete η σ]

private theorem missed {a r : Ty n} (c : Clause M l a r) (v : Term F l.ctx a)
    (h : ∀ σ, ¬c.pat.Matches δ (v.eval M δ ρ) l ρ σ) :
    (atInput u.resolver u.lists v [c]).eval M δ ρ = (r.denote δ).point := by
  apply (atInput_iff ..).mpr
  right
  refine ⟨?_, rfl⟩
  rintro ⟨_, hc, σ, hit⟩
  cases List.mem_singleton.mp hc
  exact h σ hit

variable (m : Inputs (O := O) M 0) (p : Inputs (O := O) M 1)
  (d : TyEnv 0) (f : Val d W → Val d W) (x : Val d V)

private def env1 : Env d one.ctx := Fin.cases x (Fin.cases f (fun j => j.elim0))

theorem un_hit (w : Val d W) :
    (unBody m).value M d f (input m d w) = (injection m).value M d (f w) := by
  let ρ := env1 d f (input m d w)
  have hm := (matched m d ρ "i" (input m d w) (ρ.push w)).mpr ⟨w, rfl, rfl⟩
  have h := (atInput_iff m.resolver m.lists (.var 0) [unRow m] d ρ _).mpr
    (.inl ⟨0, First.hit (c := unRow m) hm⟩)
  exact h.trans (wrap_eq m d _ _)

theorem un_miss (outside : x ∉ Set.range (input m d)) :
    (unBody m).value M d f x = (V.denote d).point := by
  apply missed m d (env1 d f x) (unRow m) (.var 0)
  intro σ hm
  obtain ⟨w, he, _⟩ := (matched m d _ "i" x σ).mp hm
  exact outside ⟨w, he.symm⟩

variable (a : TyEnv 1) (tag : (a 0).carrier) (g : Val a W → Val a W → Val a W)
  (x y : Val a V)

private def env2 : Env a two.ctx :=
  Fin.cases y (Fin.cases x (Fin.cases g (Fin.cases tag (fun j => j.elim0))))

private theorem pair_eq : (pair p).eval M a (env2 a tag g x y) = (x, y) := by
  simp only [pair, Term.eval, Includes.eval, Data.eval_pair]; rfl

theorem bin_hit (i j : Val a W) :
    (binBody p).value M a tag g (input p a i) (input p a j) = (injection p).value M a (g i j) := by
  let ρ := env2 a tag g (input p a i) (input p a j)
  let σ := (ρ.push i).push j
  have hm : (binRow p).pat.Matches a ((pair p).eval M a ρ) two ρ σ := by
    rw [show (pair p).eval M a ρ = _ from pair_eq p a tag g _ _]
    exact (Pat.matches_pair ..).mpr ⟨_, (matched p a ρ "i" _ _).mpr ⟨i, rfl, rfl⟩,
      (matched p a _ "j" _ _).mpr ⟨j, rfl, rfl⟩⟩
  have h := (atInput_iff p.resolver p.lists (pair p) [binRow p] a ρ _).mpr
    (.inl ⟨0, First.hit (c := binRow p) hm⟩)
  exact h.trans (wrap_eq p a _ _)

theorem bin_miss (outside : x ∉ Set.range (input p a) ∨ y ∉ Set.range (input p a)) :
    (binBody p).value M a tag g x y = (V.denote a).point := by
  let ρ := env2 a tag g x y
  apply missed p a ρ (binRow p) (pair p)
  intro σ hm
  rw [show (pair p).eval M a ρ = (x, y) from pair_eq ..] at hm
  obtain ⟨τ, h, k⟩ := (Pat.matches_pair p.resolver.data a two ρ (pattern p "i") (pattern p "j") x y σ).mp hm
  obtain ⟨i, hi, _⟩ := (matched p a _ "i" _ _).mp h
  obtain ⟨j, hj, _⟩ := (matched p a _ "j" _ _).mp k
  exact outside.elim (· ⟨i, hi.symm⟩) (· ⟨j, hj.symm⟩)

end Silmaril.Logic.Lem.Pattern.Partial.Linked.Machine.Proofs
