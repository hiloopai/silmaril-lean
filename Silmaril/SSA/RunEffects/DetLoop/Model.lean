module

public import Silmaril.SSA.RunEffects.DetLoop.Limit
public import Silmaril.SSA.RunEffects.DetSeq.Bounds.Thms
public import Silmaril.SSA.KrishnaswamiEffectGen.Conc.EffOrderFix.Thms
import Silmaril.Proofs.SSA.RunEffects.DetLoop.Model

/-!
Feedback for **Neel Krishnaswami**'s order on SC runs. The source's
sequencing hypothesis asks for all names of the part; the feedback
hypothesis does not. The latter reservation can grow with the invariant.
-/

public section

namespace SSA.RunEffects.DetLoop

open Nom SepAlg Pool Designated Designated.Ref
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A B W} {T : ThrModel I.toInterpretation N}

/-- Sequencing gives a deterministic bound for each finite cutoff. The
continuation invariant may be established at a larger reservation than
the one at which the bound is required. -/
theorem cutOff (hw : NomSepAlg.W1 A W) (hm : ∀ a, I.Mt.PersAct a)
    (he : I.Mt.Equivariant) (hi : I.Mt.NoInvent) (seq : SSA.SC.DetSeq T)
    {X Y : Type} [Nominal A X] [Nominal A Y] {s : Finset A} {c : X → T.Tr (Y ⊕ X)}
    {J : Finset A → Set (X × Part A W T.Fml)} (sup : FunSupports (↑s : Set A) c)
    (hv : ∀ D x p, s ⊆ D → Supports (↑D : Set A) (Tree.ret x : T.Tr X) → (x, p) ∈ J D →
      ValidRuns I.Mt T.sem (fun K => sumPost Set.univ (J K)) (fun _ => ∅) D (c x) p)
    (hd : ∀ D x p, s ⊆ D → Supports (↑D : Set A) (Tree.ret x : T.Tr X) → (x, p) ∈ J D →
      Pool.DetR I.Mt T.sem D (c x) p)
    (n : ℕ) {D : Finset A} {x : X} {p : Part A W T.Fml}
    (sub : s ⊆ D) (hx : Supports (↑D : Set A) (Tree.ret x : T.Tr X)) (hp : supp p ⊆ D)
    (mem : (x, p) ∈ J D) : Pool.DetR I.Mt T.sem D (Tree.cutOff c (fun _ => ⊥) n x) p :=
  Proofs.cutOff hw hm he hi seq sup hv hd n sub hx hp mem

/-- Sequencing and a deterministic release program suffice for the exact
loop hypothesis. Only the release premise asks that the reservation
contain the names of the whole part. -/
theorem of_release (hw : NomSepAlg.W1 A W) (hm : ∀ a, I.Mt.PersAct a)
    (he : I.Mt.Equivariant) (hi : I.Mt.NoInvent) (h0 : ∀ a w, I.Mt.step a w ≠ some ∅)
    (seq : SSA.SC.DetSeq T)
    (release : ∀ (Y : Type) [Nominal A Y] (D : Finset A) (p : Part A W T.Fml), supp p ⊆ D →
      ∃ r : Tree I.sig.R Y, Supports (↑D : Set A) r ∧ I.Mt.Det r {p.1} ∧
        (∀ B y h, ¬ I.Mt.Exits r p.1 B y h) ∧ Releases I.Mt T.sem D p r) :
    SSA.SC.DetLoop T :=
  Proofs.of_release hw hm he hi h0 seq release

end SSA.RunEffects.DetLoop
