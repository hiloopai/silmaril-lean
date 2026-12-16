module

public import Silmaril.SSA.LocalOutcomes.Defs
public import Silmaril.SSA.Krishnaswami.Par.Acts.Thms

/- New proofs for Neel Krishnaswami’s ssa-v2, §§6.4–6.5 of lab-assertions-theory.md.
   See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.LocalOutcomes

open Nom SepAlg Machine
open scoped Pointwise

universe u

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

/-- Change representatives simultaneously in two frames. This includes adding
or removing a frame by taking the other frame to be empty. -/
theorem Proofs.changeFrame (hW : NomSepAlg.W1 𝔸 W) {B C : Finset 𝔸} {x y : X}
    {g k p w v w' : W} (eq : Res.mk B (x, w) = Res.mk C (y, w'))
    (hd : Disjoint B (supp g ∪ supp k)) (hd' : Disjoint C (supp g ∪ supp k))
    (j : Join p g w) (l : Join p k v) :
    ∃ p' v', Join p' g w' ∧ Join p' k v' ∧ Res.mk B (x, v) = Res.mk C (y, v') := by
  obtain ⟨π, hp, hf, hu, hb⟩ := Res.exists_perm_of_mk_eq eq _ hd hd'
  have hx : π • x = y := congrArg Prod.fst hp
  have hw : π • w = w' := congrArg Prod.snd hp
  have hg : π • g = g := supp_supports g π fun a ha => hf a (Finset.mem_union_left _ ha)
  have hk : π • k = k := supp_supports k π fun a ha => hf a (Finset.mem_union_right _ ha)
  refine ⟨π • p, π • v, ?_, ?_, Res.mk_eq_mk.mpr ⟨π, ?_, ?_⟩⟩
  · simpa only [hg, hw] using NomSepAlg.join_smul π j
  · simpa only [hk] using NomSepAlg.join_smul π l
  · exact Prod.ext hx rfl
  · intro a ha
    change a ∈ supp (x, v) at ha
    rw [supp_prod, hW _ _ _ l, ← Finset.union_assoc, Finset.mem_union] at ha
    rcases ha with ha | ha
    · have hh : a ∈ supp (x, w) := by
        rw [supp_prod, hW _ _ _ j, ← Finset.union_assoc]
        exact Finset.mem_union_left _ ha
      exact ⟨hu a hh, hb a hh⟩
    · have hh := Finset.mem_union_right (supp g) ha
      rw [hf a hh]
      exact ⟨fun _ => rfl, iff_of_false (Finset.disjoint_right.mp hd hh)
        (Finset.disjoint_right.mp hd' hh)⟩

/-- Transfer any specified representative, even one that is not itself a run. -/
theorem Proofs.move (hW : NomSepAlg.W1 𝔸 W) {c : Tree S.R X} {h g k w v w' : W}
    {B : Finset 𝔸} {x : X} (hc : LocalAt M c h) (j : Join h g w) (l : Join h k v)
    (he : M.ExitsTo c w (Res.mk B (x, w'))) (hd : Disjoint B (supp g ∪ supp k)) :
    ∃ p v', Join p g w' ∧ Join p k v' ∧ M.ExitsTo c v (Res.mk B (x, v')) := by
  obtain ⟨C, y, q, u, t, eq, hf, hj, hl, he'⟩ := hc.exits j l he
  obtain ⟨p, v', hj', hl', eq'⟩ := Proofs.changeFrame hW eq.symm hf hd hj hl
  exact ⟨p, v', hj', hl', eq' ▸ he'⟩

/-- Read the three observation clauses of a nonfaulting outcome set. -/
theorem Proofs.out_set {c : Tree S.R X} {w : W} {O : Set (Option (Res 𝔸 (X × W)))} :
    M.out c w = some O ↔ ¬ M.Faults c w ∧ (none ∈ O ↔ M.Diverges c w) ∧
      ∀ o, some o ∈ O ↔ M.ExitsTo c w o := by
  classical
  by_cases hf : M.Faults c w
  · simp [out, hf]
  simp only [out, hf, ↓reduceIte, Option.some.injEq, not_false_eq_true, true_and]
  constructor
  · rintro rfl
    simp [ExitsTo]
  · rintro ⟨d, e⟩
    ext o
    cases o with
    | none => simpa using d.symm
    | some t => simpa [ExitsTo] using (e t).symm

/-- The operational criterion is equivalent to the set equation and universal
compatibility clause of M12. It needs neither determinism nor progress. -/
theorem Proofs.localAt_iff_framed (hW : NomSepAlg.W1 𝔸 W) {c : Tree S.R X} {h : W} :
    LocalAt M c h ↔ Framed M c h := by
  constructor
  · intro L
    have h0 := L.safe (join_emp h)
    obtain ⟨O, eq⟩ : ∃ O, M.out c h = some O := by simp [out, h0]
    obtain ⟨_, hd, he⟩ := Proofs.out_set.mp eq
    refine ⟨O, eq, fun g w j => ?_⟩
    have lift : ∀ B x p, some (Res.mk B (x, p)) ∈ O → Disjoint B (supp g) →
        ∃ v, Join p g v ∧ M.ExitsTo c w (Res.mk B (x, v)) := by
      intro B x p hm hf
      obtain ⟨q, v, hj, hl, hx⟩ := Proofs.move hW L (join_emp h) j ((he _).mp hm)
        (by simpa [NomSepAlg.supp_emp] using hf)
      rw [join_func (join_emp q) hj] at hl
      exact ⟨v, hl, hx⟩
    refine ⟨?_, Proofs.out_set.mpr ⟨L.safe j, hd.trans ⟨L.div (join_emp h) j, L.div j (join_emp h)⟩,
      fun o => ?_⟩⟩
    · intro B x p hm hf
      obtain ⟨v, hj, _⟩ := lift B x p hm hf
      exact ⟨v, hj⟩
    · constructor
      · rintro ⟨B, x, p, v, hm, hf, hj, rfl⟩
        obtain ⟨u, hu, hx⟩ := lift B x p hm hf
        exact join_func hu hj ▸ hx
      · intro hx
        obtain ⟨B, x, p, u, t, eq', hf, hj, hl, ht⟩ := L.exits j (join_emp h) hx
        rw [join_func hl (join_emp p)] at ht
        exact ⟨B, x, p, u, (he _).mpr ht, hf.mono_right Finset.subset_union_left, hj, eq'⟩
  · rintro ⟨O, _, H⟩
    refine ⟨fun j => (Proofs.out_set.mp (H _ _ j).2).1, ?_, ?_⟩
    · intro g w k v o j l he
      obtain ⟨B, x, p, u, hm, hf, hj, rfl⟩ := ((Proofs.out_set.mp (H g w j).2).2.2 o).mpr he
      obtain ⟨C, ⟨y, q⟩, eq, hd⟩ := Res.exists_rep_disjoint (Res.mk B (x, p)) (supp g ∪ supp k)
      have hg := hd.mono_right Finset.subset_union_left
      have hk := hd.mono_right Finset.subset_union_right
      obtain ⟨q', u', heq, hj', eq'⟩ := Proofs.changeFrame hW eq
        (by simpa [NomSepAlg.supp_emp] using hf) (by simpa [NomSepAlg.supp_emp] using hg)
        (join_emp p) hj
      rw [join_func (join_emp q') heq] at hj'
      rw [eq] at hm
      obtain ⟨v', hl'⟩ := (H k v l).1 _ _ _ hm hk
      exact ⟨C, y, q, u', v', eq', hd, hj', hl',
        ((Proofs.out_set.mp (H k v l).2).2.2 _).mp ⟨C, y, q, v', hm, hk, hl', rfl⟩⟩
    · intro g w k v j l hd
      exact (Proofs.out_set.mp (H k v l).2).2.1.mp ((Proofs.out_set.mp (H g w j).2).2.1.mpr hd)

/-- Extend the owned part. The added resource stays unchanged in both frames. -/
theorem Proofs.frame (hW : NomSepAlg.W1 𝔸 W) {c : Tree S.R X} {h f hf : W}
    (hc : LocalAt M c h) (j : Join h f hf) : LocalAt M c hf := by
  refine ⟨?_, ?_, ?_⟩
  · intro g w l
    obtain ⟨_, _, hj⟩ := join_assoc j l
    exact hc.safe hj
  · intro g w k v o l m he
    obtain ⟨fg, jg, hg⟩ := join_assoc j l
    obtain ⟨fk, jk, hk⟩ := join_assoc j m
    obtain ⟨B, x, p, u, t, eq, hd, hj, hl, ht⟩ := hc.exits hg hk he
    obtain ⟨pf, hp, hu⟩ := join_assoc' hj jg
    obtain ⟨pf', hp', hv⟩ := join_assoc' hl jk
    rw [join_func hp' hp] at hv
    rw [hW _ _ _ jg, hW _ _ _ jk] at hd
    exact ⟨B, x, pf, u, t, eq, hd.mono_right (Finset.union_subset_union
      Finset.subset_union_right Finset.subset_union_right), hu, hv, ht⟩
  · intro g w k v l m
    obtain ⟨_, _, hg⟩ := join_assoc j l
    obtain ⟨_, _, hk⟩ := join_assoc j m
    exact hc.div hg hk

/-- Locality depends only on framed observations, including faults. -/
theorem Proofs.of_agree {c d : Tree S.R X} {P : Set W}
    (hc : Local M c P) (ha : M.Agree c d P) : Local M d P := by
  intro h hh
  have L := hc h hh
  have E := fun g w (j : Join h g w) => out_eq_iff.mp (ha h hh g w j)
  have H := fun g w (j : Join h g w) => (E g w j).2 (L.safe j)
  refine ⟨fun j hf => L.safe j ((E _ _ j).1.mpr hf), ?_, ?_⟩
  · intro g w k v o j l he
    obtain ⟨B, x, p, u, t, eq, hd, hj, hl, ht⟩ := L.exits j l (((H g w j).1 o).mpr he)
    exact ⟨B, x, p, u, t, eq, hd, hj, hl, ((H k v l).1 _).mp ht⟩
  · exact fun j l hd => (H _ _ l).2.mp (L.div j l ((H _ _ j).2.mpr hd))

end SSA.LocalOutcomes
