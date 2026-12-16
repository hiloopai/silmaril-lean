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
    rcases Machine.Halts.of_bind hm hm.fault ht hf (supp γ) with hf | ⟨B,x,w,he,hB,hf⟩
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
      rcases h.of_bind hm ht (supp γ) with h | ⟨B,x,w,he,hB,h⟩
      · exact m.diverges.mp h
      obtain ⟨_, _, hr⟩ := proj B x w he hB
      exact (hr.2.1 h).elim
    · intro h
      exact (m.diverges.mpr h).bind_left hm hd

end SSA.Ref.RepresentationHavoc.Proofs
