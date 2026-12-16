module

public import Silmaril.SSA.QuotientIteration.Bounded.Operations.Thms
import Silmaril.Proofs.SSA.QuotientIteration.Bounded.Model

/-!
# A complete Elgot monad on pool classes with bounded return names

The carrier is a subtype of the original pool quotient. The class of
admissible families requires a supported lift with a common bound, in
addition to the names of each input. This new model uses
**Neel Krishnaswami**'s nominal complete Elgot interface from *SSA v2*.
-/

@[expose] public section

namespace Silmaril.SSA.QuotientIteration.Bounded

open _root_.SSA Nom SepAlg PoolBisim
open scoped ProdAlg

universe u

variable {𝔸 W F : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 F]
    {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    {M : Machine 𝔸 S W} {sem : F → Set (Part 𝔸 W F)}
    {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable {s d : Finset 𝔸} {m : FsTree 𝔸 (thrSigF 𝔸 F S) X}
    {a : X → FsTree 𝔸 (thrSigF 𝔸 F S) Y}
    {b : Y → FsTree 𝔸 (thrSigF 𝔸 F S) Z}

variable (H : Hypotheses M sem) {f : X → Comp M sem Y} {g : Y → Comp M sem Z}

/-- No guardedness or bound on iteration is required. Even a state
map that discards names satisfies uniformity on admissible families. -/
noncomputable def model : ElgotMonad.{u, u, u} 𝔸 where
  T X _ := Comp M sem X
  ret := ret
  bind := bind H
  dagger := dagger H
  Adm := Adm
  adm_ret := by exact Proofs.adm_ret
  adm_const := by exact fun v => Proofs.adm_const v
  adm_comp := by exact fun hf ht => Proofs.adm_comp hf ht
  adm_elim := by exact fun hf hk => Proofs.adm_elim hf hk
  adm_bind := by exact fun hf hk => Proofs.adm_bind H hf hk
  adm_dagger := by exact fun hk => Proofs.adm_dagger H hk
  ret_bind := by exact fun x hf => Proofs.ret_bind H x hf
  bind_ret := by exact fun v => Proofs.bind_ret H v
  bind_assoc := by exact fun v _ _ hf hg => Proofs.bind_assoc H v hf hg
  dagger_fix := by exact fun x hk => Proofs.dagger_fix H x hk
  dagger_nat := by exact fun x hk hg => Proofs.dagger_nat H x hk hg
  dagger_codiag := by exact fun x hk => Proofs.dagger_codiag H x hk
  dagger_unif := by exact fun hk hl ht sq z => Proofs.dagger_unif H hk hl ht sq z

/-- Forget only the proof of membership of a bounded computation. -/
def observe (v : (model H).T X) : PoolClass M sem X := v.val

theorem observe_injective : Function.Injective (observe (X := X) H) := Subtype.val_injective

theorem observe_ret (x : X) : observe H ((model H).ret x) = toPool M sem (FsTree.ret x) := rfl

/-- Any safe representative and any safe lift of an admissible continuation work. -/
theorem observe_bind {v : (model H).T X} (hm : Safe M sem m) (eq : toPool M sem m = observe H v)
    (hf : Adm f) (ha : Lift (fun x => (f x).val) a) :
    observe H ((model H).bind v f) = toPool M sem (FsTree.bind m a) :=
  (bind_val H v hf).trans (QuotientIteration.bind_eq H v.eligible hm eq ha)

/-- Compute with any safe lift of the admissible family, including
a lift for which no return bound has been proved. -/
theorem observe_dagger {k : X → Comp M sem (Y ⊕ X)} (hk : Adm k) {c}
    (hc : Lift (fun i => (k i).val) c) (x : X) :
    observe H ((model H).dagger k x) = toPool M sem (FsTree.dagger c x) :=
  (dagger_val H hk x).trans ((Lift.dagger H (f := arrow k hk) hc).2 x).2.symm

/-- The restricted model admits every safe arrow with discrete results. -/
theorem covers_discrete (discrete : ∀ (π : FinPerm 𝔸) (y : Y), π • y = y) (k : Arrow M sem X Y) :
    ∃ f : X → (model H).T Y, (model H).Adm f ∧ ∀ x, observe H (f x) = k.run x := by
  have bd := lift_discrete H discrete k.rep_spec
  exact ⟨realize k.rep_spec bd, ⟨_, represents_realize k.rep_spec bd⟩, fun _ => rfl⟩

end Silmaril.SSA.QuotientIteration.Bounded
