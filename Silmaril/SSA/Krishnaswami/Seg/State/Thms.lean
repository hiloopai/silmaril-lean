module

public import Silmaril.SSA.Krishnaswami.Seg.State.Part1.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Seg.State.Part2

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/State.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe a s e u v

namespace SSA.Seg

open Nom

variable {S : Type s} {E : Type e}

namespace StObs

variable {lab : E → S → Prop} {X Y Z : Type u}

theorem dagger_fix (f : X → StObs lab (Y ⊕ X)) (x : X) :
    dagger f x = bind (f x) (Sum.elim ret (dagger f)) :=
  proof_dagger_fix f x

theorem dagger_nat (f : X → StObs lab (Y ⊕ X)) (g : Y → StObs lab Z) (x : X) :
    bind (dagger f x) g =
      dagger (fun x => bind (f x)
        (Sum.elim (fun y => bind (g y) fun z => ret (Sum.inl z)) fun x' => ret (Sum.inr x'))) x :=
  proof_dagger_nat f g x

theorem dagger_codiag (f : X → StObs lab ((Y ⊕ X) ⊕ X)) (x : X) :
    dagger (dagger f) x =
      dagger (fun x => bind (f x) (Sum.elim ret fun x' => ret (Sum.inr x'))) x :=
  proof_dagger_codiag f x

theorem dagger_unif (f : X → StObs lab (Y ⊕ X)) (g : Z → StObs lab (Y ⊕ Z)) (t : Z → X)
    (h : ∀ z, f (t z) =
      bind (g z) (Sum.elim (fun y => ret (Sum.inl y)) fun z' => ret (Sum.inr (t z'))))
    (z : Z) : dagger f (t z) = dagger g z :=
  proof_dagger_unif f g t h z

end StObs

/-- The monad of states over the sets with marks is a complete Elgot monad.  Every Kleisli map
is admissible. -/
def stObs (𝔸 : Type a) [DecidableEq 𝔸] (lab : E → S → Prop) :
    ElgotMonad.{a, u, max s e u} 𝔸 where
  T X _ := StObs lab X
  ret := StObs.ret
  bind := StObs.bind
  dagger := StObs.dagger
  Adm _ := True
  adm_ret := trivial
  adm_const _ := trivial
  adm_comp _ _ := trivial
  adm_elim _ _ := trivial
  adm_bind _ _ := trivial
  adm_dagger _ := trivial
  ret_bind x _ := StObs.ret_bind x _
  bind_ret := StObs.bind_ret
  bind_assoc m _ _ _ _ := StObs.bind_assoc m _ _
  dagger_fix x _ := StObs.dagger_fix _ x
  dagger_nat x _ _ := StObs.dagger_nat _ _ x
  dagger_codiag x _ := StObs.dagger_codiag _ x
  dagger_unif _ _ _ h z := StObs.dagger_unif _ _ _ h z

end SSA.Seg
