module

public import Silmaril.SSA.RepresentationHavoc.Defs

public section

namespace SSA.Ref.RepresentationHavoc.Proofs

open Nom SepAlg
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
    {I : Model 𝔸 S W} {Γ : Ctx S} {l k : S.LTy}

variable {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y]

theorem tracks_simulates (hW : NomSepAlg.W1 𝔸 W) {P Q : Set W} {R : I.lab l → Set W}
    {D : LTyR I Γ l} {γ : I.env Γ}
    {s t : I.T (I.lab l)} (tr : Tracks I P Q R (D.at γ) s t) : Simulates P Q D γ s t := by
  intro h hh b hb f u v ju jv
  obtain ⟨x, h', b', u', v', _, hd, _, j, hs, ht⟩ := tr h hh b hb f u v ju jv
  refine ⟨ht.1, iff_of_false ht.2.1 hs.2.1, ?_, ?_⟩
  · intro B y w he _
    obtain ⟨eq, dis⟩ := Res.eq_of_mk_eq_mk_empty ((ht.2.2 _).mp he)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    refine ⟨u', b', j, hd, (hs.2.2 _).mpr ?_⟩
    change Res.mk B (y, u') = Res.mk ∅ (y, u')
    rw [supp_prod, hW _ _ _ j] at dis
    have hdis : Disjoint B (supp (𝔸 := 𝔸) (y, u')) := by
      rw [supp_prod]
      exact dis.mono_right (Finset.union_subset_union Finset.Subset.rfl Finset.subset_union_left)
    rw [← Res.mk_inter_supp, Finset.disjoint_iff_inter_eq_empty.mp hdis]
  · intro o ho
    exact ⟨∅, x, u', b', v', (hs.2.2 o).mp ho, Finset.disjoint_empty_left _, j, hd,
      (ht.2.2 _).mpr (Set.mem_singleton _)⟩

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
include hE hI hW

theorem returns_bind {c : I.T X} {d : X → I.T Y} {s sd : Finset 𝔸} {u v : W} {x : X}
    (hc : Supports (↑s : Set 𝔸) c) (hd : FunSupports (↑sd : Set 𝔸) d) (h : Returns I c u x v) :
    I.M.out (Tree.bind c d) u = I.M.out (d x) v := by
  exact Machine.out_bind_uniq (Machine.withGhost_equivariant hE) (Machine.withGhost_noInvent hI hW)
    hc hd h.1 h.2.1 ((h.2.2 _).2 (Set.mem_singleton _)) (fun o ho => (h.2.2 o).1 ho)

theorem tracks_bind {P Q : Set W} {R D : X → Set W} {F G : Y → Set W}
    {s t : I.T X} {c d : X → I.T Y} {K : Finset 𝔸}
    (hs : Supports (↑K : Set 𝔸) s) (ht : Supports (↑K : Set 𝔸) t)
    (hc : FunSupports (↑K : Set 𝔸) c) (hd : FunSupports (↑K : Set 𝔸) d)
    (st : Tracks I P Q R D s t) (cd : ∀ x, Tracks I (R x) (D x) F G (c x) (d x)) :
    Tracks I P Q F G (Tree.bind s c) (Tree.bind t d) := by
  intro h hh b hb f u v ju jv
  obtain ⟨x, h', b', u', v', hr, hq, j₁, j₂, h₁, h₂⟩ := st h hh b hb f u v ju jv
  obtain ⟨y, a, b'', u'', v'', ha, hb'', j₃, j₄, h₃, h₄⟩ := cd x h' hr b' hq f u' v' j₁ j₂
  exact ⟨y, a, b'', u'', v'', ha, hb'', j₃, j₄,
    Machine.OutIs.of_out_eq h₃ (returns_bind hE hI hW hs hc h₁),
    Machine.OutIs.of_out_eq h₄ (returns_bind hE hI hW ht hd h₂)⟩

theorem simulates_bind {P Q : Set W} {R F : X → Set W} {D : LTyR I Γ l} {γ : I.env Γ}
    {s t : I.T X} {c d : X → I.T (I.lab l)} {K : Finset 𝔸}
    (hs : Supports (↑K : Set 𝔸) s) (ht : Supports (↑K : Set 𝔸) t)
    (hc : FunSupports (↑K : Set 𝔸) c) (hd : FunSupports (↑K : Set 𝔸) d)
    (st : Tracks I P Q R F s t) (cd : ∀ x, Simulates (R x) (F x) D γ (c x) (d x)) :
    Simulates P Q D γ (Tree.bind s c) (Tree.bind t d) := by
  intro h hh b hb f u v ju jv
  obtain ⟨x, h', b', u', v', hr, hq, j₁, j₂, h₁, h₂⟩ := st h hh b hb f u v ju jv
  have m := cd x h' hr b' hq f u' v' j₁ j₂
  have hm := Machine.withGhost_equivariant (El := TyDen I.base) hE
  have hn := Machine.withGhost_noInvent (El := TyDen I.base) hI hW
  have e := Machine.bind_uniq hm hn hs hc h₁.1 h₁.2.1 ((h₁.2.2 _).2 (Set.mem_singleton _))
    (fun o ho => (h₁.2.2 o).1 ho) (Finset.disjoint_empty_left _)
  have e' := Machine.bind_uniq hm hn ht hd h₂.1 h₂.2.1 ((h₂.2.2 _).2 (Set.mem_singleton _))
    (fun o ho => (h₂.2.2 o).1 ho) (Finset.disjoint_empty_left _)
  simp only [Res.nu_empty, exists_eq_right'] at e e'
  refine ⟨mt e'.1.mp m.safe, e'.2.2.trans (m.diverges.trans e.2.2.symm), ?_, ?_⟩
  · intro B y w he hB
    obtain ⟨a, z, j, hz, he⟩ := m.project B y w ((e'.2.1 _).mp he) hB
    exact ⟨a, z, j, hz, (e.2.1 _).mpr he⟩
  · intro o ho
    obtain ⟨B, y, a, z, w, eq, hB, j, hz, he⟩ := m.cover o ((e.2.1 _).mp ho)
    exact ⟨B, y, a, z, w, eq, hB, j, hz, (e'.2.1 _).mpr he⟩

theorem upToUse {L : LTyR I Γ l} {M D : LTyR I Γ k} {r s : RTm I Γ k .reg}
    {P : Assn I Γ} {c : RTm I Γ l (.lab k)}
    (hr : TypReg M r P) (hs : TypReg M s P) (hc : TypLab L c M)
    (ignores : AgreeLab c (.slet c (eta D)) M)
    (eq : EqReg M (r.ssubst (eta D)) (s.ssubst (eta D)) P) :
    EqReg L (r.ssubst c) (s.ssubst c) P := by
  have typ (a : RTm I Γ k .reg) (ha : TypReg M a P) : TypReg L (a.ssubst c) P := by
    intro γ
    rw [RTm.den_ssubst]
    exact Machine.Triple.bind (Machine.withGhost_equivariant hE) (a.supports_den γ)
      (M.supports_post γ) (L.supports_post γ) (ha γ) (hc γ)
  have through (a : RTm I Γ k .reg) (ha : TypReg M a P) :
      AgreeReg (a.ssubst c) (.slet c (a.ssubst (eta D))) P := by
    intro γ
    rw [RTm.den_ssubst]
    change I.M.Agree _ (Tree.bind ((a.ssubst (eta D)).den γ) (c.den γ)) _
    rw [RTm.den_ssubst]
    change I.M.Agree _ (Tree.bind (Tree.bind (a.den γ) ((eta D).den γ)) (c.den γ)) _
    rw [Tree.bind_assoc]
    exact AgreeReg.slet hE hI hW ha ignores (AgreeReg.refl a P) γ
  exact ⟨validReg_none_iff.mpr (typ r hr), validReg_none_iff.mpr (typ s hs),
    (through r hr).trans ((AgreeReg.slet hE hI hW eq.1.typ (AgreeLab.refl c M) eq.2.2).trans
      (through s hs).symm)⟩

end SSA.Ref.RepresentationHavoc.Proofs
