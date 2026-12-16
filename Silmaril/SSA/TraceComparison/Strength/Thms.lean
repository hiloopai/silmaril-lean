module

public import Silmaril.SSA.TraceComparison.Strength.Defs
import Silmaril.Proofs.SSA.TraceComparison.Strength

/-! New proofs of the strength laws for **Neel Krishnaswami**'s
*ssa-v2*, (G1–G2), in the supported Kleisli interface of `Seg/Elgot`.
This interface does not assume a nominal structure on `M.T X`.
The laws therefore state admissibility on families of computations.
-/

public section

universe a u v w

namespace SSA.ElgotMonad

open Nom

variable {𝔸 : Type a} [DecidableEq 𝔸] (M : ElgotMonad.{a, u, v} 𝔸)
  {P Q X Y Z : Type u} [Nominal 𝔸 P] [Nominal 𝔸 Q]
  [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

/-- Tensoring an admissible arrow with an identity is admissible. -/
theorem adm_strength {f : X → M.T Y} (hf : M.Adm f) :
    M.Adm (fun s : P × X => M.strength s.1 (f s.2)) :=
  Proofs.adm_strength M hf

/-- Pairing a pure result. -/
theorem strength_ret (p : P) (x : X) : M.strength p (M.ret x) = M.ret (p, x) :=
  Proofs.strength_ret M p x

/-- Eliminate a paired result by supplying the parameter directly. -/
theorem bind_strength (p : P) (m : M.T X) {g : P × X → M.T Y} (hg : M.Adm g) :
    M.bind (M.strength p m) g = M.bind m (fun x => g (p, x)) :=
  Proofs.bind_strength M p m hg

/-- Forgetting the parameter recovers the computation, in particular
for the unit object. -/
theorem strength_snd (p : P) (m : M.T X) :
    M.bind (M.strength p m) (fun s => M.ret s.2) = m :=
  (M.bind_strength p m (M.adm_pure FsFun.snd)).trans (M.bind_ret m)

/-- Strength respects Kleisli composition. -/
theorem strength_bind (p : P) (m : M.T X) {f : X → M.T Y} (hf : M.Adm f) :
    M.strength p (M.bind m f) =
      M.bind (M.strength p m) (fun s => M.strength s.1 (f s.2)) :=
  Proofs.strength_bind M p m hf

/-- Naturality for supported maps of parameters and results. -/
theorem strength_natural (p : P) (m : M.T X) {f : P → Q} {g : X → Y}
    (hf : FsFun 𝔸 f) (hg : FsFun 𝔸 g) :
    M.bind (M.strength p m) (fun s => M.ret (f s.1, g s.2)) =
      M.strength (f p) (M.bind m (fun x => M.ret (g x))) :=
  Proofs.strength_natural M p m hf hg

/-- The product associator commutes with strength. -/
theorem strength_assoc (p : P) (q : Q) (m : M.T X) :
    M.bind (M.strength (p, q) m) (fun s => M.ret (s.1.1, (s.1.2, s.2))) =
      M.strength p (M.strength q m) :=
  Proofs.strength_assoc M p q m

/-- Pairing followed by distributivity supplies the loop body. -/
theorem strength_distrib (p : P) (f : X → M.T (Y ⊕ X)) (x : X) :
    M.bind (M.strength p (f x))
      (fun s => M.ret (Sum.map (Prod.mk s.1) (Prod.mk s.1) s.2)) = M.carry f (p, x) := by
  apply M.bind_strength
  exact M.adm_pure (.of_equivariant (by rintro π ⟨p', y | x'⟩ <;> rfl))

/-- A body that carries a parameter is admissible. -/
theorem adm_carry {f : X → M.T (Y ⊕ X)} (hf : M.Adm f) : M.Adm (M.carry (P := P) f) :=
  Proofs.adm_carry M hf

/-- Elgot strength. The two sides pair the result after iteration
and carry the parameter through every round, respectively. -/
theorem dagger_strength (p : P) {f : X → M.T (Y ⊕ X)} (hf : M.Adm f) (x : X) :
    M.strength p (M.dagger f x) = M.dagger (M.carry f) (p, x) :=
  Proofs.dagger_strength M p hf x

/-- Segment and quotient morphisms preserve the derived strength. -/
theorem Hom.app_strength {M : ElgotMonad.{a, u, v} 𝔸} {N : ElgotMonad.{a, u, w} 𝔸}
    (F : Hom M N) (p : P) (m : M.T X) :
    F.app (M.strength p m) = N.strength p (F.app m) := by
  rw [strength, F.app_bind m (M.adm_pure ((FsFun.const p).prodMk FsFun.id))]
  exact congrArg (N.bind (F.app m)) (funext (fun x => F.app_ret (p, x)))

end SSA.ElgotMonad
