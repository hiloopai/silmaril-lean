module

public import Silmaril.SSA.BaseObservations.Vector.Defs
import Silmaril.Proofs.SSA.BaseObservations.Choices

/-! Adapt the argument of SSA.VectorTypicality.replace to the abstract
state model and the ordered binders of SSA.FreshRefill. -/

public section

namespace SSA.BaseObservations.Vector.Proofs

open Nom SepAlg Ref Machine FreshRefill
open scoped Pointwise

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
  {S : Sig} {I : Model N S W} {Γ : Ctx S} {A : S.Ty} {n : ℕ}
  {P : Assn I Γ} {Q : Assn I (A :: context I n Γ)}

/-- Keep parameters used by the result. Refresh the unused ones away from the frame. -/
private theorem refresh {γ : I.env Γ} {B : Finset N} {x : I.ty A} {u g : W}
    (hg : Disjoint B (supp g)) (hs : supp (𝔸 := N) (x, u) ⊆ supp γ ∪ B)
    (hx : u ∈ (hidden n Q).sat (γ, x)) :
    ∃ δ C, Choices I n γ (supp γ ∪ supp g) δ C ∧ u ∈ Q.sat (δ, x) := by
  obtain ⟨δ, C, hc, hu⟩ := hx
  let D := supp (𝔸 := N) γ ∪ supp (𝔸 := N) (x, u)
  obtain ⟨π, fix, away⟩ := exists_fresh_perm (C \ D) D (supp γ ∪ supp g)
    (Finset.disjoint_left.mpr fun _ h => (Finset.mem_sdiff.mp h).2)
  have hd : Disjoint (C.map π.toEmbedding) (supp γ ∪ supp g) := by
    rw [Finset.disjoint_left]
    rintro _ hm
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hm
    by_cases he : b ∈ D
    · change π b ∉ supp γ ∪ supp g
      rw [fix b he, Finset.mem_union, not_or]
      have hn := Finset.disjoint_left.mp (count hc).2 hb
      have hy := (Finset.mem_union.mp he).resolve_left hn
      exact ⟨hn, Finset.disjoint_left.mp hg ((Finset.mem_union.mp (hs hy)).resolve_left hn)⟩
    · exact Finset.disjoint_left.mp away (Finset.mem_map.mpr ⟨b, Finset.mem_sdiff.mpr ⟨hb, he⟩, rfl⟩)
  have eg : π • γ = γ := supp_supports γ π fun b hb => fix b (Finset.mem_union_left _ hb)
  have eu : π • (x, u) = (x, u) :=
    supp_supports (x, u) π fun b hb => fix b (Finset.mem_union_right _ hb)
  have moved := move hc π hd
  rw [eg] at moved
  refine ⟨_, _, moved, ?_⟩
  have hy := Q.smul_mem π (δ, x) u hu
  change π • u ∈ Q.sat (π • δ, π • x) at hy
  rwa [show π • x = x from congrArg Prod.fst eu, show π • u = u from congrArg Prod.snd eu] at hy

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 N W)

include he hi hw

/-- A single witness after generation fixes the observed outcome in this frame. -/
private theorem unique {γ : I.env Γ} {δ : I.env (context I n Γ)} {B : Finset N}
    {x : I.ty A} {h g w u v : W} (hp : (P.sat γ).Subsingleton)
    (hq : (outputs (Q.fam δ)).Subsingleton) (hh : h ∈ P.sat γ) (j : Join h g w)
    (hc : Choices I n γ (supp γ ∪ supp g) δ B) (hx : u ∈ Q.sat (δ, x)) (k : Join u g v) :
    I.M.OutIs ((statement n P Q).den γ) w {Res.mk B (x, v)} := by
  have hv := inhale_singleton hq (show (x, u) ∈ outputs (Q.fam δ) from hx) k
  let t : RTm I (context I n Γ) (.arr A) .reg := .inhale A Q (RTm.exit (.var .z))
  have et : t.den δ = I.inhale A (Q.fam δ) := by
    simp only [t, RTm.den, Model.val_var]
    exact Tree.bind_ret _
  have hin : I.M.OutIs (t.den δ) g {Res.mk ∅ (x, v)} := by
    rw [et, ← hv]
    exact outIs_op rfl
  obtain ⟨f, _, d, e⟩ := behavior he hi hw hc t g Finset.Subset.rfl
  have hr : I.M.OutIs ((introNames n Q).den γ) g {Res.mk B (x, v)} := by
    refine ⟨fun h => hin.1 (f.mp h), fun h => hin.2.1 (d.mp h), fun o => (e o).trans ?_⟩
    simp only [hin.2.2, Set.mem_singleton_iff, exists_eq_left, Res.nu_mk, Finset.union_empty]
  refine hr.of_out_eq ?_
  let R := (P.wk (A := .unit)).fam γ
  have hd : R.Determinate := fun _ _ p _ q _ _ jp jq ep eq => by
    have : p = q := hp ep eq
    subst q
    exact ⟨rfl, join_cancel jp jq⟩
  rw [← RTm.den_wk (introNames n Q) γ (A := .unit) ()]
  exact out_op_bind_uniq (withGhost_equivariant he) (withGhost_noInvent hi hw)
    (a := exhA (actSigOf S I.base) (.unit : S.Ty) R) (x := (() : I.ty .unit))
    (funSupports_cont (introNames n Q).wk γ id fun _ _ => rfl) (by
      change orFault (exhaleSet R w) = _
      rw [exhaleSet_eq hd (join_comm j) (show h ∈ R.sat () from hh) hw, orFault_singleton]
      rfl)

theorem agreement {c : RTm I Γ (.arr A) .reg} {ε φ : Fx}
    (hp : ∀ γ, (P.sat γ).Subsingleton) (hq : ∀ δ, (outputs (Q.fam δ)).Subsingleton)
    (ht : ValidReg .tot (.arr A (hidden n Q) φ) c P ε) (hn : ε.nb) :
    AgreeReg c (statement n P Q) P := by
  intro γ h hh g w j
  have tr := (ht γ).1
  have nd := (tr.2 h hh g w j).1
  obtain ⟨nf, ex, hs⟩ := (ht γ).holds.2.2.2 hn h hh g w j
  have ph : supp (𝔸 := N) h ⊆ supp γ := by
    refine supp_subset fun π f => hp γ ?_ hh
    have hπ := P.smul_mem π γ h hh
    rwa [supp_supports γ π f] at hπ
  have claim : ∀ o, I.M.ExitsTo (c.den γ) w o → I.M.OutIs ((statement n P Q).den γ) w {o} := by
    rintro _ ⟨_, _, _, e, rfl⟩
    obtain ⟨B, x, v, hx, eq, hd⟩ := e.exists_rep_disjoint (withGhost_equivariant he)
      (supp γ ∪ supp h ∪ supp g)
    have hdγ := hd.mono_right (Finset.subset_union_left.trans Finset.subset_union_left)
    have hdg := hd.mono_right Finset.subset_union_right
    obtain ⟨u, ju, hu⟩ := tr.1.exits ((LTyR.arr A (hidden n Q) φ).supports_post γ)
      hh j hx (Finset.disjoint_union_right.mpr ⟨hdg, hdγ⟩)
    obtain ⟨u', ju', hs'⟩ := hs B x v hx hd
    rw [join_cancel ju' ju, Finset.union_eq_left.mpr ph] at hs'
    obtain ⟨δ, C, hc, hqv⟩ := refresh hdg hs' hu
    have hf : supp (𝔸 := N) (x, u) ⊆ supp γ ∪ C :=
      (supp_subset fun π f => hq δ (Fam.smul_mem f hqv) hqv).trans
        ((Q.supp_fam δ).trans (bound hc))
    obtain ⟨hγ, hg⟩ := Finset.disjoint_union_right.mp (count hc).2
    have eq' : Res.mk B (x, v) = Res.mk C (x, v) := by
      apply Res.mk_congr
      intro b hm
      rw [supp_prod, hw _ _ _ ju, ← Finset.union_assoc, ← supp_prod] at hm
      rcases Finset.mem_union.mp hm with hm | hm
      · exact ⟨fun k => (Finset.mem_union.mp (hf hm)).resolve_left (Finset.disjoint_left.mp hdγ k),
          fun k => (Finset.mem_union.mp (hs' hm)).resolve_left (Finset.disjoint_left.mp hγ k)⟩
      · exact iff_of_false (Finset.disjoint_right.mp hdg hm) (Finset.disjoint_right.mp hg hm)
    rw [eq, eq']
    exact unique he hi hw (hp γ) (hq δ) hh j hc hqv ju
  obtain ⟨o, ho⟩ := ex.resolve_left nd
  have H := claim o ho
  refine out_eq_of_exits nf H.1 nd H.2.1 fun y => ⟨fun hy => ((claim y hy).2.2 y).mpr rfl, ?_⟩
  intro hy
  exact ((H.2.2 y).mp hy : y = o).symm ▸ ho

theorem replace_then {c : RTm I Γ (.arr A) .reg} {ε φ : Fx} {l : S.LTy}
    {L : LTyR I Γ l} {F : Assn I Γ} {r : RTm I (A :: Γ) l .reg}
    (hp : ∀ γ, (P.sat γ).Subsingleton) (hq : ∀ δ, (outputs (Q.fam δ)).Subsingleton)
    (ht : ValidReg .tot (.arr A (hidden n Q) φ) c P ε) (hn : ε.nb)
    (hr : TypReg L.wk r ((hidden n Q).star F.wk)) :
    EqReg L (.slet (.lam r) c) (.slet (.lam r) (statement n P Q)) (P.star F) := by
  have h : ValidReg .part (.arr A (hidden n Q) .none) c P Fx.none :=
    validReg_none_iff.mpr (fun γ => (ht γ).1.1)
  have hu := ValidReg.slet he hi hw (ValidLab.lam (validReg_none_iff.mpr hr)) (h.frame hw F)
  have ha : AgreeReg (.slet (.lam r) c) (.slet (.lam r) (statement n P Q)) (P.star F) :=
    fun γ => Machine.Agree.prefix (withGhost_equivariant he) (withGhost_noInvent hi hw)
      (c.supports_den γ) ((statement n P Q).supports_den γ)
      (funSupports_cont r γ id fun _ _ => rfl) ((agreement he hi hw hp hq ht hn).frame F γ)
  exact ⟨hu, validReg_none_iff.mpr (fun γ => (hu.typ γ).of_agree (ha γ)), ha⟩

end SSA.BaseObservations.Vector.Proofs
