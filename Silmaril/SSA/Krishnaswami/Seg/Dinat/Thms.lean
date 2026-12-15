module

public import Silmaril.SSA.Krishnaswami.Seg.Dinat.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Seg.Dinat

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/Dinat.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe a u v

namespace SSA

open Nom

namespace ElgotMonad

variable {𝔸 : Type a} [DecidableEq 𝔸] (M : ElgotMonad.{a, u, v} 𝔸)
  {X Y Z W : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 W]

/-- Sequencing after a copairing, branch by branch. -/
theorem bind_elim_eq (m : M.T (X ⊕ Y)) {a : X → M.T Z} {b : Y → M.T Z} {k : Z → M.T W}
    {a' : X → M.T W} {b' : Y → M.T W} (ha : M.Adm a) (hb : M.Adm b) (hk : M.Adm k)
    (h1 : ∀ x, M.bind (a x) k = a' x) (h2 : ∀ y, M.bind (b y) k = b' y) :
    M.bind (M.bind m (Sum.elim a b)) k = M.bind m (Sum.elim a' b') :=
  proof_bind_elim_eq M m ha hb hk h1 h2

/-- A function that commutes with the permutations, as a computation, is admissible. -/
theorem adm_eqv {t : X → Y} (ht : ∀ (π : FinPerm 𝔸) (x : X), π • t x = t (π • x)) :
    M.Adm fun x => M.ret (t x) :=
  proof_adm_eqv M ht

variable {M} {g : X → M.T (Y ⊕ Z)} {h : Z → M.T (Y ⊕ X)}

theorem adm_dinBody (hg : M.Adm g) (hh : M.Adm h) : M.Adm (M.dinBody g h) :=
  proof_adm_dinBody hg hh

theorem adm_dinK (hg : M.Adm g) (hh : M.Adm h) : M.Adm (M.dinK g h) :=
  proof_adm_dinK hg hh

theorem adm_dinF (hg : M.Adm g) (hh : M.Adm h) : M.Adm (M.dinF g h) :=
  proof_adm_dinF hg hh

/-- From `X`, the loop that runs `g` and `h` in turn is the loop of `g ; [inl, h]`. -/
theorem dagger_dinK_inl (hg : M.Adm g) (hh : M.Adm h) (x : X) :
    M.dagger (M.dinK g h) (Sum.inl x) = M.dagger (M.dinBody g h) x :=
  proof_dagger_dinK_inl hg hh x

/-- From `Z`, the loop that runs `g` and `h` in turn is the loop of `h ; [inl, g]`. -/
theorem dagger_dinK_inr (hg : M.Adm g) (hh : M.Adm h) (z : Z) :
    M.dagger (M.dinK g h) (Sum.inr z) = M.dagger (M.dinBody h g) z :=
  proof_dagger_dinK_inr hg hh z

/-- Dinaturality. -/
theorem dagger_dinat (hg : M.Adm g) (hh : M.Adm h) (x : X) :
    M.dagger (fun x => M.bind (g x) (Sum.elim (fun y => M.ret (Sum.inl y)) h)) x =
      M.bind (g x) (Sum.elim M.ret
        (M.dagger fun z => M.bind (h z) (Sum.elim (fun y => M.ret (Sum.inl y)) g))) :=
  proof_dagger_dinat hg hh x

end ElgotMonad

end SSA
