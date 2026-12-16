module

public import Silmaril.SSA.RepresentationHavoc.Defs

public section

namespace SSA.Ref.RepresentationHavoc.Proofs

open Nom SepAlg
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
    {I : Model 𝔸 S W} {Γ : Ctx S} {l k : S.LTy}

theorem represented_at (L D : LTyR I Γ l) (γ : I.env Γ) (x : I.lab l) :
    (represented L D).at γ x = star (L.at γ x) (D.at γ x) := by
  induction L with
  | arr => cases D; rfl
  | prod _ _ ih ik => cases D; cases x <;> [apply ih; apply ik]
  | top => exact x.elim

theorem family_sat (D : LTyR I Γ l) (γ : I.env Γ) (x : I.lab l) (a : I.ty .unit) :
    (family D γ x).sat a = D.at γ x := by
  induction D with
  | arr => rfl
  | prod _ _ ih ik => cases x <;> [apply ih; apply ik]
  | top => exact x.elim

theorem gate_den (add : Bool) (D : LTyR I Γ l) (t : RTm I Γ k (.lab l)) (γ : I.env Γ)
    (x : I.lab l) :
    (gate add D t).den γ x =
      Tree.bind (if add then I.inhale .unit (family D γ x) else I.exhale .unit (family D γ x))
        (fun _ => t.den γ x) := by
  induction D with
  | arr A Q φ =>
    have hw (a : I.ty .unit) :
        (RTm.app t.wk.wk (.var (.s .z)) : RTm I (.unit :: A :: Γ) k .reg).den ((γ, x), a) = t.den γ x := by
      change t.wk.wk.den ((γ, x), a) (I.val (.var (.s .z)) ((γ, x), a)) = _
      rw [RTm.den_wk, RTm.den_wk, Model.val_var]
      rfl
    cases add <;> exact congrArg (Tree.bind _) (funext hw)
  | prod _ _ ih ik =>
    cases x with
    | inl x => exact ih (.fst t) x
    | inr x => exact ik (.snd t) x
  | top => exact x.elim

theorem eta_den (D : LTyR I Γ l) (γ : I.env Γ) (x : I.lab l) :
    (eta D).den γ x = Tree.bind (I.havocT (family D γ x)) (fun _ => Tree.ret x) := by
  change Tree.bind ((gate false D .stoup).den γ x) ((gate true D .stoup).den γ) = _
  rw [gate_den, Tree.bind_assoc]
  change Tree.bind _ (fun _ => Tree.bind (Tree.ret x) ((gate true D .stoup).den γ)) = _
  rw [Tree.ret_bind, gate_den, Model.havocT, Tree.bind_assoc]
  rfl

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
include hE hI hW

theorem strip_returns {D : LTyR I Γ l} (prec : Precise D) (γ : I.env Γ) (x : I.lab l)
    {u b v : W} (j : Join u b v) (hb : b ∈ D.at γ x) :
    Returns I ((gate false D .stoup).den γ x) v x u := by
  have hm := Machine.withGhost_equivariant (El := TyDen I.base) hE
  have hn := Machine.withGhost_noInvent (El := TyDen I.base) hI hW
  have hp : b ∈ (family D γ x).sat PUnit.unit := by rwa [family_sat]
  rw [gate_den]
  apply (Machine.outIs_ret x u).of_out_eq
  exact Machine.out_op_bind_uniq hm hn (a := exhA (actSigOf S I.base) (.unit : S.Ty) (family D γ x))
    (x := (PUnit.unit : I.ty .unit)) (d := fun _ => Tree.ret x) (sd := supp x)
    (fun π hπ _ => by rw [Tree.smul_ret, smul_eq_of_fixes_supp hπ]) (by
      change orFault (exhaleSet (family D γ x) v) = _
      rw [exhaleSet_eq (prec γ x) j hp hW, orFault_singleton]
      rfl)

theorem strip_out {D : LTyR I Γ l} (prec : Precise D) {γ : I.env Γ}
    {s t : I.T (I.lab l)} {u v : W} {K : Finset 𝔸} (ht : Supports (↑K : Set 𝔸) t)
    (nf : ¬ I.M.Faults s u) (m : Matches D γ s t u v) :
    I.M.out (Tree.bind t ((gate false D .stoup).den γ)) v = I.M.out s u := by
  have hm := Machine.withGhost_equivariant (El := TyDen I.base) hE
  have hn := Machine.withGhost_noInvent (El := TyDen I.base) hI hW
  have hd := (gate false D .stoup).funSupports_den γ
  have proj B x w (hex : I.M.Exits t v B x w) (hB : Disjoint B (supp γ)) :
      ∃ w', I.M.ExitsTo s u (Res.mk B (x, w')) ∧
        Returns I ((gate false D .stoup).den γ x) w x w' := by
    obtain ⟨w', b, j, hb, he⟩ := m.project B x w ⟨_, _, _, hex, rfl⟩ hB
    exact ⟨w', he, strip_returns hE hI hW prec γ x j hb⟩
  apply Machine.out_eq_iff'.2
  refine ⟨⟨?_, fun hf => (nf hf).elim⟩, fun _ => ⟨?_, ?_⟩⟩
  · intro hf
    rcases Machine.Halts.of_bind hm hm.fault ht hf (supp γ) with hf | ⟨B, x, w, he, hB, hf⟩
    · exact (m.safe hf).elim
    obtain ⟨_, _, hr⟩ := proj B x w he hB
    exact (hr.1 hf).elim
  · intro o
    constructor
    · rintro ⟨B, x, w, he, rfl⟩
      obtain ⟨B₁, y, w₁, B₂, z, w₂, he₁, he₂, hB, eq⟩ := he.of_bind hm ht (supp γ)
      obtain ⟨w', hs, hr⟩ := proj B₁ y w₁ he₁ (hB.mono_left Finset.subset_union_left)
      have e : Res.mk B₂ (z, w₂) = Res.mk ∅ (y, w') :=
        (hr.2.2 _).1 ⟨_, _, _, he₂, rfl⟩
      rwa [eq, ← Res.nu_mk, e, Res.nu_mk, Finset.union_empty]
    · intro he
      obtain ⟨B, x, w, b, w', rfl, hB, j, hb, hx⟩ := m.cover _ he
      have hr := strip_returns hE hI hW prec γ x j hb
      have hh := hx.bind hm hn hd hB ((hr.2.2 _).2 (Set.mem_singleton _))
      rwa [Res.nu_mk, Finset.union_empty] at hh
  · constructor
    · intro h
      rcases h.of_bind hm ht (supp γ) with h | ⟨B, x, w, he, hB, h⟩
      · exact m.diverges.mp h
      obtain ⟨_, _, hr⟩ := proj B x w he hB
      exact (hr.2.1 h).elim
    · intro h
      exact (m.diverges.mpr h).bind_left hm hd

omit hE hI hW in
private theorem at_supported (L : LTyR I Γ l) (γ : I.env Γ) (x : I.lab l) :
    Supports (↑(supp (𝔸 := 𝔸) γ ∪ supp x) : Set 𝔸) (L.at γ x) := by
  apply supports_set
  intro π hπ w hw
  have h := LTyR.at_smul_mem π L γ x w hw
  rwa [smul_eq_of_fixes_supp (x := γ) (fun a ha => hπ a (Finset.mem_union_left _ ha)),
    smul_eq_of_fixes_supp (x := x) (fun a ha => hπ a (Finset.mem_union_right _ ha))] at h

omit hE hI hW in
private theorem inhale_supported (D : LTyR I Γ l) (γ : I.env Γ) (x : I.lab l) :
    ∃ K : Finset 𝔸, Supports (↑K : Set 𝔸) (I.inhale .unit (family D γ x)) := by
  induction D with
  | arr _ Q _ => exact ⟨_, supports_inhale Q.wk (γ, x)⟩
  | prod _ _ ih ik => cases x <;> [apply ih; apply ik]
  | top => exact x.elim

omit hI in
theorem fill_typ (L D : LTyR I Γ l) : TypLab (represented L D) (gate true D .stoup) L := by
  intro γ x
  rw [gate_den]
  have hm := Machine.withGhost_equivariant (El := TyDen I.base) hE
  have hs := at_supported L γ x
  obtain ⟨K, hk⟩ := inhale_supported D γ x
  have hp := (represented L D).supports_post γ
  apply Machine.Triple.bind hm hk (supports_inhalePost (family D γ x) hs) hp
    (triple_inhale hW (family D γ x) hs)
  intro a
  apply Machine.Triple.ret hp
  rintro w ⟨b, u, hb, hu, hj⟩
  change w ∈ (represented L D).at γ x
  rw [represented_at]
  exact ⟨u, b, hu, (family_sat D γ x a) ▸ hb, join_comm hj⟩

omit hE hI hW [DecidableEq 𝔸] [Infinite 𝔸] in
private theorem split {P Q : Set W} {a f v : W} (ha : a ∈ star P Q) (hj : Join a f v) :
    ∃ h ∈ P, ∃ b ∈ Q, ∃ u, Join h f u ∧ Join u b v := by
  obtain ⟨h, b, hh, hb, j⟩ := ha
  obtain ⟨u, ju, jv⟩ := join_assoc (join_comm j) hj
  exact ⟨h, hh, b, hb, u, ju, join_comm jv⟩

theorem strip_typ {P Q : Set W} {L D : LTyR I Γ l} (prec : Precise D) {γ : I.env Γ}
    {s t : I.T (I.lab l)} {K : Finset 𝔸} (ht : Supports (↑K : Set 𝔸) t)
    (hs : I.M.Triple s P (L.post γ)) (m : Simulates P Q D γ s t) :
    I.M.Triple (Tree.bind t ((gate false D .stoup).den γ)) (star P Q) (L.post γ) := by
  intro a ha f v hj
  obtain ⟨h, hh, b, hb, u, ju, jv⟩ := split ha hj
  obtain ⟨nf, post⟩ := hs h hh f u ju
  have eq := Machine.out_eq_iff'.1 (strip_out hE hI hW prec ht nf (m h hh b hb f u v ju jv))
  have safe := mt eq.1.mp nf
  refine ⟨safe, fun B x w he => ?_⟩
  obtain ⟨B', y, w', he', e⟩ := ((eq.2 safe).1 _).mp ⟨B, x, w, he, rfl⟩
  obtain ⟨C, z, h', v', ez, rest⟩ := post B' y w' he'
  exact ⟨C, z, h', v', e.trans ez, rest⟩

private theorem images {P Q : Set W} {L D : LTyR I Γ l} (prec : Precise D) {γ : I.env Γ}
    {s s' t t' : I.T (I.lab l)} {K : Finset 𝔸}
    (ht : Supports (↑K : Set 𝔸) t) (ht' : Supports (↑K : Set 𝔸) t')
    (hs : I.M.Triple s P (L.post γ)) (hs' : I.M.Triple s' P (L.post γ)) (e : I.M.Agree s s' P)
    (m : Simulates P Q D γ s t) (m' : Simulates P Q D γ s' t') :
    I.M.Triple (Tree.bind t ((eta D).den γ)) (star P Q) ((represented L D).post γ) ∧
    I.M.Triple (Tree.bind t' ((eta D).den γ)) (star P Q) ((represented L D).post γ) ∧
    I.M.Agree (Tree.bind t ((eta D).den γ)) (Tree.bind t' ((eta D).den γ)) (star P Q) := by
  have hm := Machine.withGhost_equivariant (El := TyDen I.base) hE
  have hn := Machine.withGhost_noInvent (El := TyDen I.base) hI hW
  let d := (gate false D .stoup).den γ
  let c := (gate true D .stoup).den γ
  have assoc (r : I.T (I.lab l)) : Tree.bind r ((eta D).den γ) = Tree.bind (Tree.bind r d) c :=
    (Tree.bind_assoc r d c).symm
  have supported (r : I.T (I.lab l)) (hr : Supports (↑K : Set 𝔸) r) :
      Supports (↑(K ∪ supp γ) : Set 𝔸) (Tree.bind r d) := by
    rw [Finset.coe_union]
    exact Tree.supports_bind hr ((gate false D .stoup).funSupports_den γ)
  have typed (r : I.T (I.lab l)) (hr : Supports (↑K : Set 𝔸) r)
      (h : I.M.Triple (Tree.bind r d) (star P Q) (L.post γ)) :
      I.M.Triple (Tree.bind (Tree.bind r d) c) (star P Q) ((represented L D).post γ) :=
    Machine.Triple.bind hm (supported r hr) (L.supports_post γ) ((represented L D).supports_post γ)
      h (fill_typ hE hW L D γ)
  rw [assoc t, assoc t']
  refine ⟨typed t ht (strip_typ hE hI hW prec ht hs m),
    typed t' ht' (strip_typ hE hI hW prec ht' hs' m'), ?_⟩
  apply Machine.Agree.prefix hm hn (supported t ht) (supported t' ht')
    ((gate true D .stoup).funSupports_den γ)
  intro a ha f v j
  obtain ⟨h, hh, b, hb, u, ju, jv⟩ := split ha j
  exact (strip_out hE hI hW prec ht (hs h hh f u ju).1 (m h hh b hb f u v ju jv)).trans
    ((e h hh f u ju).trans
      (strip_out hE hI hW prec ht' (hs' h hh f u ju).1 (m' h hh b hb f u v ju jv)).symm)

theorem regionEq {P Q : Assn I Γ} {L D : LTyR I Γ l} {r s t u : RTm I Γ l .reg}
    (prec : Precise D) (eq : EqReg L r s P) (rt : Implements P Q D r t) (su : Implements P Q D s u) :
    EqReg (represented L D) (t.ssubst (eta D)) (u.ssubst (eta D)) (P.star Q) := by
  have h γ := images hE hI hW prec (t.supports_den γ) (u.supports_den γ)
    (eq.1.typ γ) (eq.2.1.typ γ) (eq.2.2 γ) (rt γ) (su γ)
  refine ⟨validReg_none_iff.2 ?_, validReg_none_iff.2 ?_, ?_⟩ <;>
    intro γ <;> simp only [RTm.den_ssubst]
  · exact (h γ).1
  · exact (h γ).2.1
  · exact (h γ).2.2

theorem labelEq {M N : LTyR I Γ k} {L D : LTyR I Γ l} {r s t u : RTm I Γ l (.lab k)}
    (prec : Precise D) (eq : EqLab L r s M) (rt : ImplementsLab M N D r t)
    (su : ImplementsLab M N D s u) :
    EqLab (represented L D) (t.ssubst (eta D)) (u.ssubst (eta D)) (represented M N) := by
  have h γ x := images hE hI hW prec ((t.funSupports_den γ).apply x) ((u.funSupports_den γ).apply x)
    (validLab_none_iff.mp eq.1 γ x) (validLab_none_iff.mp eq.2.1 γ x) (eq.2.2 γ x) (rt γ x) (su γ x)
  refine ⟨validLab_none_iff.2 ?_, validLab_none_iff.2 ?_, ?_⟩ <;>
    intro γ x <;> simp only [RTm.den_ssubst, represented_at]
  · exact (h γ x).1
  · exact (h γ x).2.1
  · exact (h γ x).2.2

end SSA.Ref.RepresentationHavoc.Proofs
