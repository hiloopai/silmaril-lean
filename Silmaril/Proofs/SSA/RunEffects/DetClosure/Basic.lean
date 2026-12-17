module

public import Silmaril.SSA.RunEffects.DetClosure.Defs

/-! Silmaril proofs for Neel Krishnaswami's §7.13 (F). -/

public section

namespace SSA.RunEffects.DetClosure.Proofs

universe u

open Nom SepAlg
open scoped ProdAlg

variable {N W F : Type u} [DecidableEq N] [Infinite N] {S : ActSig.{u}}
  [NomSepAlg N W] [Nominal N F] [∀ k, Nominal N (S.Arg k)] [∀ k, Nominal N (S.Ret k)]
  {M : Machine N S W} {sem : F → Set (Part N W F)}
  {X : Type u} [Nominal N X] {D K : Finset N}
  {c d : Tree (thrSigF N F S).R X} {p : Part N W F}

theorem restrict (dk : D ⊆ K) (h : DetR M sem K c p) : DetR M sem D c p := by
  cases h with
  | thr old => exact .thr (old.mono (Finset.subset_union_right (s₁ := D))).forget
  | seq hK hk sk hv hd next le => exact .seq (dk.trans hK) hk sk hv hd next le
  | loop hK hb sk mono hv hd mem le => exact .loop (dk.trans hK) hb sk mono hv hd mem le

theorem of_le (le : Pool.LeRet M sem D c d p) (h : DetR M sem D d p) : DetR M sem D c p := by
  cases h with
  | thr old => exact .thr (old.of_le le)
  | seq dk hk sk hv hd next ord => exact .seq dk hk sk hv hd next ((le.mono dk).trans ord)
  | loop dk hb sk mono hv hd mem ord => exact .loop dk hb sk mono hv hd mem ((le.mono dk).trans ord)

theorem mono (h : DetR M sem D c p) (dk : D ⊆ K) : DetR M sem K c p := by
  induction h generalizing K with
  | thr old => exact .thr (old.mono dk)
  | @seq _ _ _ _ _ L _ _ _ _ _ _ _ hk sl hv _ next le ih _ =>
    have sub : L ⊆ K ∪ L := Finset.subset_union_right
    exact .seq Finset.subset_union_left hk (sl.trans sub) (hv.mono sub) (ih sub)
      (fun B z r hB => next B z r (sub.trans hB)) (le.mono sub)
  | @loop _ _ _ _ _ L _ _ _ _ _ _ _ hb sl grow hv hd mem le _ =>
    have sub : L ⊆ K ∪ L := Finset.subset_union_right
    exact .loop Finset.subset_union_left hb (sl.trans sub) grow hv hd (grow sub mem) (le.mono sub)

theorem closed : Closed M sem (DetR M sem) where
  single := DetR.thr
  lower := fun dk le h => restrict dk (of_le le h)
  bind := fun hk sk hv hd next valid => .seq subset_rfl hk sk hv hd next (.refl valid)
  dagger := fun hb sk grow hv hd mem valid => .loop subset_rfl hb sk grow hv hd mem (.refl valid)

theorem least {P : Predicate N W F S} (H : Closed M sem P) (h : DetR M sem D c p) : P D c p := by
  induction h with
  | thr old => exact H.single old
  | seq dk hk sk hv _ _ le ih next => exact H.lower dk le (H.bind hk sk hv ih next le.valid')
  | loop dk hb sk grow hv _ mem le ih => exact H.lower dk le (H.dagger hb sk grow hv ih mem le.valid')

end SSA.RunEffects.DetClosure.Proofs
