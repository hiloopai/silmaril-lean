module

public import Silmaril.SSA.ImplementationMaps.Model.Defs

/-! The framed triple and the support bound give Krishnaswami's (I2) together. -/

public section

namespace SSA.Ref.ImplementationMaps.Proofs

open Nom Machine SepAlg
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {F : Syntax I} (keep : F.body I.sched.ch.kind = none)

theorem reduct_equivariant (he : I.mach.Equivariant) : (reduct F keep).mach.Equivariant :=
  pull_equivariant (code_natural F) (withGhost_equivariant he)

theorem reduct_noInvent (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 𝔸 W) :
    (reduct F keep).mach.NoInvent :=
  pull_noInvent (code_natural F) (withGhost_noInvent hi hw)

theorem fullCode_natural (F : Syntax I) : Natural (𝔸 := 𝔸) F.fullCode := by
  rintro π ⟨f | k, a⟩
  · exact code_natural F π ⟨f, a⟩
  · exact (Tree.smul_op π (⟨.inr k, a⟩ : I.sig.Act)).symm

private theorem op_exits {T : ActSig} [∀ k, Nominal 𝔸 (T.Arg k)] [∀ k, Nominal 𝔸 (T.Ret k)]
    {M : Machine 𝔸 T W} {a : T.Act} {w O} (hs : M.step a w = some O) (o) :
    M.ExitsTo (Tree.op a) w o ↔ o ∈ O := by simp [exitsTo_op_iff, hs]

theorem reduct_op (a : I.sig.Act) :
    Preserves I.M (reduct F keep).M (Tree.op a) (F.fullCode a) := by
  intro w h
  obtain ⟨O, hs⟩ := Option.ne_none_iff_exists'.mp (mt faults_op_iff.mpr h)
  apply (out_iff h).mpr
  rcases a with ⟨f | k, v⟩
  · have e : collapse I.M (F.fullCode ⟨.inl f, v⟩) w = some O := hs
    obtain ⟨⟨hf, hd, _⟩, rfl⟩ := collapse_some.mp e
    refine ⟨hf, fun o => ?_, iff_of_false not_diverges_op hd⟩
    exact op_exits hs o
  · have e : I.M.step ⟨.inr k, v⟩ w = some O := by cases k <;> exact hs
    change ¬ I.M.Faults (Tree.op _) w ∧ _
    refine ⟨by simp [faults_op_iff, e], fun o => ?_, iff_of_false not_diverges_op not_diverges_op⟩
    exact (op_exits hs o).trans (op_exits e o).symm

theorem reduct_out (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 𝔸 W)
    {X : Type} [Nominal 𝔸 X] {e : I.T X} {s : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) e)
    {w : W} (safe : ¬ (reduct F keep).M.Faults e w) :
    (reduct F keep).M.out e w = I.M.out (expand F.fullCode e) w :=
  expansion (withGhost_equivariant (reduct_equivariant keep he)) (withGhost_equivariant he)
    (withGhost_noInvent (reduct_noInvent keep hi hw) hw) (withGhost_noInvent hi hw)
    (fullCode_natural F) (reduct_op keep) hs w safe

private theorem framed {X : Type} [Nominal 𝔸 X] {c : I.T X} {P : Set W} {Q : Set (X × W)}
    {D : Finset 𝔸} (he : I.M.Equivariant) (hq : Supports (↑D : Set 𝔸) Q)
    (ht : I.M.TripleTotal c P Q) (hn : I.M.Nb D c P)
    {h g w : W} (hp : h ∈ P) (hj : Join h g w) :
    ∃ O, collapse I.M c w = some O ∧ O ≠ ∅ ∧ ∀ o ∈ O, ∃ B x h' w',
      o = Res.mk B (x, w') ∧ Disjoint B (D ∪ supp h ∪ supp g) ∧ Join h' g w' ∧
      (x, h') ∈ Q ∧ supp (x, h') ⊆ D ∪ supp h ∪ B := by
  obtain ⟨hf, hv, hs⟩ := hn h hp g w hj
  have hd := (ht.2 h hp g w hj).1
  have ex := hv.resolve_left hd
  refine ⟨_, collapse_some.mpr ⟨⟨hf, hd, ex⟩, rfl⟩, Set.nonempty_iff_ne_empty.mp ex, ?_⟩
  rintro o ⟨_, _, _, e, rfl⟩
  obtain ⟨B, x, v, e', eq, b⟩ := e.exists_rep_disjoint he (D ∪ supp h ∪ supp g)
  obtain ⟨u, hu, qu⟩ := ht.1.exits hq hp hj e' (b.mono_right (by
    intro a; simp only [Finset.mem_union]; tauto))
  obtain ⟨u', hu', su⟩ := hs B x v e' b
  rw [join_cancel hu' hu] at su
  exact ⟨B, x, u, v, eq, b, hu, qu, su⟩

private theorem pair_support {A B : S.Ty} (a : I.ty A) (b : I.ty B) :
    supp (𝔸 := 𝔸) ((((), a), b) : I.env [B, A]) = supp a ∪ supp b := by
  have e : supp (𝔸 := 𝔸) () = ∅ := Finset.subset_empty.mp (supp_subset (t := ∅) fun _ _ => rfl)
  rw [supp_prod, supp_prod, e, Finset.empty_union]

theorem contract_valid {E D : EffAlg I} {G : Effects F E D} {U V : Specs I}
    (H : Actions G U V) (K : Logic F) (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (hw : NomSepAlg.W1 𝔸 W) (hw' : NomSepAlg.W2 𝔸 W) (hs : ∀ f, (V.sp f).Valid (V.fresh f))
    (ha : ∀ {Δ k} (L : LTyR I Δ k) (r s : RTm I Δ k .reg) (P : Assn I Δ),
      V.ax L r s P → EqReg L r s P)
    (f : S.EOp) (nb : (F.body f).isSome →
      E.pred .nb (E.act f (Γ := [(U.sp f).G, S.esrc f]) (.var (.s .z)))) :
    (contract F keep (U.sp f)).Valid (U.fresh f) := by
  intro a b h hp g w hj
  change I.ty (S.esrc f) at a
  change I.ty (U.sp f).G at b
  let v : Tm S .pure [(U.sp f).G, S.esrc f] (S.esrc f) := .var (.s .z)
  let z : Tm S .pure [(U.sp f).G, S.esrc f] (U.sp f).G := .var .z
  let γ : I.env [(U.sp f).G, S.esrc f] := (((), a), b)
  let P := F.assn ((U.sp f).preAt v z)
  let Q := F.assn ((U.sp f).postAt v z)
  change h ∈ P.sat γ at hp
  have hv : I.val (F.value v) γ = a := by simp only [K.val, v, γ, Model.val, Model.var]
  have hγ : supp (𝔸 := 𝔸) γ = supp a ∪ supp b := pair_support (I := I) a b
  cases hb : F.body f with
  | none =>
    obtain ⟨z', ep, eq, _⟩ := H.kept hb v z
    have hp' : h ∈ (V.sp f).pre a (I.val z' γ) := by
      unfold P at hp
      rw [ep] at hp
      simpa only [Spec.preAt, hv] using hp
    let A := supp (𝔸 := 𝔸) a ∪ supp b ∪ supp h
    have inc : supp (𝔸 := 𝔸) a ∪ supp (I.val z' γ) ⊆ A :=
      Finset.union_subset (Finset.subset_union_left.trans Finset.subset_union_left)
        ((supp_val z' γ).trans (hγ.subset.trans Finset.subset_union_left))
    have hh := holds_act hi hw (m := .tot) (V.sp f) (hs f)
      (ro := False) (det := False) False.elim False.elim a (I.val z' γ) inc
    have post : Supports (↑A : Set 𝔸) {q : I.ty (S.etrg f) × W |
        q.2 ∈ (V.sp f).post a (I.val z' γ) q.1 ∧ (V.fresh f → Disjoint (supp q.1) A)} := by
      refine supports_set fun π k q hq => ⟨?_, fun hf => disjoint_smul_of_fixes k (hq.2 hf)⟩
      have e₁ : π • a = a := smul_eq_of_fixes_supp fun n hn => k n (inc (Finset.mem_union_left _ hn))
      have e₂ : π • I.val z' γ = I.val z' γ :=
        smul_eq_of_fixes_supp fun n hn => k n (inc (Finset.mem_union_right _ hn))
      have e₃ := (V.sp f).post_smul π _ _ _ _ hq.1
      rwa [e₁, e₂] at e₃
    obtain ⟨O, step, ne, good⟩ := framed (withGhost_equivariant he) post hh.1 (hh.2.2.2 trivial) hp' hj
    have ec : F.code ⟨f, a⟩ = I.act f a := by simp only [Syntax.code, hb]; rfl
    rw [← ec] at step
    refine ⟨O, step, ne, fun o ho => ?_⟩
    obtain ⟨B, x, u, v', oo, dis, j, q, su⟩ := good o ho
    have ea : A ∪ supp h = A := Finset.union_eq_left.mpr Finset.subset_union_right
    rw [ea] at dis su
    refine ⟨B, x, u, v', oo, dis, j, ?_, su, ?_⟩
    · change u ∈ Q.sat (γ, x)
      unfold Q
      rw [eq]
      simpa only [Spec.postAt, hv] using q.1
    · intro hf n hn
      have hx := q.2 (H.fresh hf).2
      rw [supp_prod] at su
      exact (Finset.mem_union.mp (su (Finset.mem_union_left _ hn))).resolve_left
        (Finset.disjoint_left.mp hx hn)
  | some t =>
    have ht := Der.sound he hi hw hw' hs ha (H.typed hb v z) γ
    have en : (D.fx (G.send (E.act f v))).has .nb := (G.pred .nb _).mpr (nb (by simp [hb]))
    have ec : (t.subst (argument (F.value v))).den γ = F.code ⟨f, a⟩ := by
      rw [RTm.den_subst]
      change t.den ((), I.val (F.value v) γ) = _
      rw [hv]
      simp only [Syntax.code, hb]
    let L := LTyR.arr (S.etrg f) Q Fx.one
    have hh : I.M.TripleTotal (F.code ⟨f, a⟩) (P.sat γ) (L.post γ) := ec ▸ ht.1
    have hn : I.M.Nb (supp γ) (F.code ⟨f, a⟩) (P.sat γ) := ec ▸ (ht.2 .nb en).1
    obtain ⟨O, step, ne, good⟩ := framed (withGhost_equivariant he) (L.supports_post γ) hh hn hp hj
    rw [hγ] at good
    refine ⟨O, step, ne, fun o ho => ?_⟩
    obtain ⟨B, x, u, v', oo, dis, j, q, su⟩ := good o ho
    exact ⟨B, x, u, v', oo, dis, j, q, su, fun k => by rw [(H.fresh k).1] at hb; cases hb⟩

end SSA.Ref.ImplementationMaps.Proofs
