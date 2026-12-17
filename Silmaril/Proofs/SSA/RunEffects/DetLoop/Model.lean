module

public import Silmaril.SSA.RunEffects.DetLoop.Limit
public import Silmaril.SSA.RunEffects.DetSeq.Bounds.Thms
public import Silmaril.SSA.KrishnaswamiEffectGen.Conc.EffOrderFix.Thms

/-!
Feedback for **Neel Krishnaswami**'s order on SC runs. The source's
sequencing hypothesis asks for all names of the part; the feedback
hypothesis does not. The latter reservation can grow with the invariant.
-/

public section

namespace SSA.RunEffects.DetLoop.Proofs

open Nom SepAlg Pool Designated Designated.Ref
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A B W} {T : ThrModel I.toInterpretation N}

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
    (mem : (x, p) ∈ J D) : Pool.DetR I.Mt T.sem D (Tree.cutOff c (fun _ => ⊥) n x) p := by
  have bot : FunSupports (↑s : Set A) (fun _ : X => (⊥ : T.Tr Y)) := fun π _ _ => Tree.smul_bot π
  induction n generalizing D x p with
  | zero =>
    have eq : Tree.cutOff c (fun _ => ⊥) 0 x = ⊥ := Tree.ret_bind _ _
    rw [eq]
    exact Pool.RoR.detR (.inr (.refl (ValidRuns.bot _ _ D p)))
  | succ n ih =>
    have valid := ValidRuns.cutOff hw hm he hi T.sem_smul (fun _ _ _ => subset_rfl) sup hv (n+1) sub hx mem
    rw [Tree.cutOff_succ] at valid ⊢
    refine seq (funSupports_elim_ret (funSupports_cutOff sup bot n)) sub hp
      (hv D x p sub hx mem) (hd D x p sub hx mem) ?_ valid
    rintro K (y | x') r incl hz hr ⟨L, kl, post⟩
    · exact Pool.RoR.detR (.inl ⟨y, .refl (ValidRuns.ret (Machine.supports_ret_inl.mp hz)
        (fun _ _ => Set.mem_univ _))⟩)
    · have tail := ih (sub.trans (incl.trans kl)) ((Machine.supports_ret_inr.mp hz).mono kl)
        (hr.trans kl) post
      exact Pool.DetR.forget (s := L) (tail.mono Finset.subset_union_right)

theorem of_release (hw : NomSepAlg.W1 A W) (hm : ∀ a, I.Mt.PersAct a)
    (he : I.Mt.Equivariant) (hi : I.Mt.NoInvent) (h0 : ∀ a w, I.Mt.step a w ≠ some ∅)
    (seq : SSA.SC.DetSeq T)
    (release : ∀ (Y : Type) [Nominal A Y] (D : Finset A) (p : Part A W T.Fml), supp p ⊆ D →
      ∃ r : Tree I.sig.R Y, Supports (↑D : Set A) r ∧ I.Mt.Det r {p.1} ∧
        (∀ B y h, ¬ I.Mt.Exits r p.1 B y h) ∧ Releases I.Mt T.sem D p r) :
    SSA.SC.DetLoop T := by
  intro X Y _ _ s c J mono sup hv hd D x p sub hx mem
  have incl : D ⊆ D ∪ supp p := Finset.subset_union_left
  have hp : supp p ⊆ D ∪ supp p := Finset.subset_union_right
  obtain ⟨r, names, det, ne, empty⟩ := release Y _ p hp
  have vr := DetSeq.valid_base hw hm T.sem_smul names det
  have hsub := sub.trans incl
  have hs := hx.mono (Finset.coe_subset.mpr incl)
  have hmemb := mono _ _ incl mem
  apply Pool.DetR.forget (s := supp p)
  refine of_cutoffs hw hm he h0 T.sem_smul vr det ne empty ?_ ?_ ?_
  · exact ValidRuns.dagger hw hm he hi T.sem_smul (fun _ _ _ => subset_rfl) sup hv hsub hs hmemb
  · exact fun n => ValidRuns.cutOff hw hm he hi T.sem_smul (fun _ _ _ => subset_rfl) sup hv n hsub hs hmemb
  · exact fun n => cutOff hw hm he hi seq sup hv hd n hsub hs hp hmemb

end SSA.RunEffects.DetLoop.Proofs
