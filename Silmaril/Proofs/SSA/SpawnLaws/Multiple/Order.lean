module

public import Silmaril.SSA.SpawnLaws.Multiple.Defs

public section

namespace Silmaril.SSA.SpawnLaws.Proofs

open _root_.SSA Nom Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {T : S.CTy}

open SepAlg Machine
open scoped ProdAlg Pointwise

attribute [local instance] Machine.instNominalPUnit

variable {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {a a' : I.T X} {b b' : I.T Y} {d e : Finset 𝔸}

private theorem pair_support (hs : Supports (↑d : Set 𝔸) b) :
    FunSupports (↑d : Set 𝔸) (fun x : X => b.bind fun y => Tree.ret (x, y)) := by
  intro π hπ x
  change π • (b.bind fun y => Tree.ret (x, y)) = _
  rw [Tree.smul_bind, hs π hπ]
  congr 1
  funext y
  rw [Tree.smul_ret, Prod.smul_mk, smul_inv_smul]

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW : NomSepAlg.W1 𝔸 W) (progress : Progress I)
  {P₁ P₂ F : Set W} {Q₁ : Set (X × W)} {Q₂ : Set (Y × W)}

include hE hI hW progress

theorem agree_pair_image
    (ta : I.M.Thread I.TAct a P₁ Q₁) (tb : I.M.Thread I.TAct b P₂ Q₂)
    (loc : Acts (fun u => GLocal (TyDen I.base) I.mach u ∨ u = I.sch.ch) a)
    (sa' : Supports (↑d : Set 𝔸) a') (sb' : Supports (↑e : Set 𝔸) b')
    {f : Finset 𝔸} (sf : Supports (↑f : Set 𝔸) P₂)
    (ha : I.M.Agree a a' P₁) (hb : I.M.Agree b b' P₂) :
    I.M.Agree (I.sch.inter a b) (a'.bind fun x => b'.bind fun y => Tree.ret (x, y))
      (star P₁ P₂) := by
  obtain ⟨_, sa⟩ := ta.sup
  obtain ⟨_, sb⟩ := tb.sup
  obtain ⟨_, qa⟩ := ta.supQ
  obtain ⟨_, qb⟩ := tb.supQ
  refine (I.sch.agree_inter_seq_left_ghost hE hI hW progress loc tb.acts ta.triple tb.triple sa sb).trans ?_
  have eqv := Machine.withGhost_equivariant (El := TyDen I.base) hE
  have inv := Machine.withGhost_noInvent (El := TyDen I.base) hI hW
  have qf := supports_starPost qa sf
  rw [← Finset.coe_union] at qf
  refine Agree.bind eqv inv sa sa' (pair_support sb) (pair_support sb') qf
    (Triple.frame qa sf ta.triple) (ha.frame _) fun x => ?_
  have hx : FunSupports (↑(supp (𝔸 := 𝔸) x) : Set 𝔸)
      (fun y : Y => (Tree.ret (x, y) : I.T _)) := by
    intro π hπ y
    change π • Tree.ret (x, y) = _
    rw [Tree.smul_ret, Prod.smul_mk, smul_eq_of_fixes_supp hπ]
  have hy := Agree.bind eqv inv sb sb' hx hx qb tb.triple hb (fun _ => Agree.refl _ _)
  rintro v ⟨v₁, v₂, -, hv, j⟩ g w j'
  obtain ⟨r, -, jf⟩ := join_assoc (join_comm j) j'
  exact hy v₂ hv r w jf

theorem agree_pair_bind
    (ta : I.M.Thread I.TAct a P₁ Q₁) (tb : I.M.Thread I.TAct b P₂ Q₂)
    (loc : Acts (fun u => GLocal (TyDen I.base) I.mach u ∨ u = I.sch.ch) a)
    (sa' : Supports (↑d : Set 𝔸) a') (sb' : Supports (↑e : Set 𝔸) b')
    {f g : Finset 𝔸} (sf : Supports (↑f : Set 𝔸) P₂) (sg : Supports (↑g : Set 𝔸) F)
    (ha : I.M.Agree a a' P₁) (hb : I.M.Agree b b' P₂)
    {k k' : X × Y → I.T Z} {dk dk' : Finset 𝔸}
    (sk : FunSupports (↑dk : Set 𝔸) k) (sk' : FunSupports (↑dk' : Set 𝔸) k')
    (hk : ∀ p, I.M.Agree (k p) (k' p) {w | (p, w) ∈ starPost (parPost 𝔸 Q₁ Q₂) F}) :
    I.M.Agree ((I.sch.inter a b).bind k) (a'.bind fun x => b'.bind fun y => k' (x, y))
      (star (star P₁ P₂) F) := by
  have eqv := Machine.withGhost_equivariant (El := TyDen I.base) hE
  have inv := Machine.withGhost_noInvent (El := TyDen I.base) hI hW
  have t := Thread.inter I.sch eqv hW (I.tAct_persAct hW) (Or.inr rfl) ta tb
  obtain ⟨_, hs⟩ := t.sup
  obtain ⟨_, hq⟩ := t.supQ
  have qf := supports_starPost hq sg
  have hs' := Tree.supports_bind sa' (pair_support (X := X) sb')
  rw [← Finset.coe_union] at qf hs'
  have hp := agree_pair_image hE hI hW progress ta tb loc sa' sb' sf ha hb
  have h := Agree.bind eqv inv hs hs' sk sk' qf (Triple.frame hq sg t.triple) (hp.frame _) hk
  simpa only [Tree.bind_assoc, Tree.ret_bind] using h

end Silmaril.SSA.SpawnLaws.Proofs
