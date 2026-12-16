module

public import Silmaril.SSA.TraceComparison.Strength.Defs

/-! Strength from admissibility, naturality and uniformity in Neel
Krishnaswami's complete Elgot monads. -/

public section

universe a u v w

namespace SSA.ElgotMonad

open Nom

variable {𝔸 : Type a} [DecidableEq 𝔸] (M : ElgotMonad.{a, u, v} 𝔸)
  {P Q X Y Z : Type u} [Nominal 𝔸 P] [Nominal 𝔸 Q]
  [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

namespace Proofs

private theorem pair (p : P) : FsFun 𝔸 (Prod.mk p : X → P × X) :=
  (FsFun.const p).prodMk FsFun.id

theorem adm_strength {f : X → M.T Y} (hf : M.Adm f) :
    M.Adm (fun s : P × X => M.strength s.1 (f s.2)) :=
  M.adm_bind (M.adm_comp hf FsFun.snd)
    (M.adm_pure ((FsFun.fst.comp FsFun.fst).prodMk FsFun.snd))

theorem strength_ret (p : P) (x : X) : M.strength p (M.ret x) = M.ret (p, x) :=
  M.ret_bind x (M.adm_pure (pair p))

theorem bind_strength (p : P) (m : M.T X) {g : P × X → M.T Y} (hg : M.Adm g) :
    M.bind (M.strength p m) g = M.bind m (fun x => g (p, x)) := by
  rw [strength, M.bind_assoc m (M.adm_pure (pair p)) hg]
  exact congrArg (M.bind m) (funext (fun x => M.ret_bind (p, x) hg))

theorem strength_bind (p : P) (m : M.T X) {f : X → M.T Y} (hf : M.Adm f) :
    M.strength p (M.bind m f) =
      M.bind (M.strength p m) (fun s => M.strength s.1 (f s.2)) := by
  rw [bind_strength M p m (adm_strength M hf)]
  exact M.bind_assoc m hf (M.adm_pure (pair p))

theorem strength_natural (p : P) (m : M.T X) {f : P → Q} {g : X → Y}
    (hf : FsFun 𝔸 f) (hg : FsFun 𝔸 g) :
    M.bind (M.strength p m) (fun s => M.ret (f s.1, g s.2)) =
      M.strength (f p) (M.bind m (fun x => M.ret (g x))) := by
  rw [bind_strength M p m (M.adm_pure ((hf.comp FsFun.fst).prodMk (hg.comp FsFun.snd))),
    strength, M.bind_assoc m (M.adm_pure hg) (M.adm_pure (pair (f p)))]
  exact congrArg (M.bind m) (funext (fun x => (strength_ret M (f p) (g x)).symm))

theorem strength_assoc (p : P) (q : Q) (m : M.T X) :
    M.bind (M.strength (p, q) m) (fun s => M.ret (s.1.1, (s.1.2, s.2))) =
      M.strength p (M.strength q m) := by
  rw [bind_strength M (p, q) m (M.adm_pure (FsFun.of_equivariant fun _ _ => rfl))]
  exact (bind_strength M q m (M.adm_pure (pair p))).symm

theorem adm_carry {f : X → M.T (Y ⊕ X)} (hf : M.Adm f) : M.Adm (M.carry (P := P) f) := by
  refine M.adm_bind (M.adm_comp hf FsFun.snd) (M.adm_pure ?_)
  apply FsFun.of_equivariant
  rintro π ⟨s, y | x⟩ <;> rfl

theorem dagger_strength (p : P) {f : X → M.T (Y ⊕ X)} (hf : M.Adm f) (x : X) :
    M.strength p (M.dagger f x) = M.dagger (M.carry f) (p, x) := by
  have hp : M.Adm (fun y : Y => M.ret (p, y)) := M.adm_pure (pair p)
  rw [strength, M.dagger_nat x hf hp]
  symm
  refine M.dagger_unif (adm_carry M hf) (M.adm_nat hf hp) (pair p) ?_ x
  intro z
  have hl : M.Adm (fun y : P × Y => M.ret (Sum.inl y : (P × Y) ⊕ X)) :=
    M.adm_pure FsFun.inl
  have hk := M.adm_elim (M.adm_bind' hp hl) (M.adm_pure FsFun.inr)
  have hr : M.Adm (fun t : X => M.ret (Sum.inr (p, t) : (P × Y) ⊕ (P × X))) :=
    M.adm_pure (FsFun.inr.comp (pair p))
  have ht := M.adm_elim (M.adm_pure FsFun.inl) hr
  rw [M.bind_assoc (f z) hk ht]
  apply congrArg (M.bind (f z))
  funext r
  cases r with
  | inl y =>
    simp only [Sum.elim_inl, M.ret_bind _ hl, M.ret_bind _ ht]
    rfl
  | inr t => exact (M.ret_bind (Sum.inr t) ht).symm

end Proofs
end SSA.ElgotMonad
