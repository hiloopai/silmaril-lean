module

public import Silmaril.SSA.SSAReorder.Defs
public import Silmaril.SSA.SSAReorder.Lexical.Thms
public import Silmaril.SSA.SSAReorder.Subtree.Thms
import Silmaril.Proofs.SSA.SSAReorder.Renaming
import Silmaril.Proofs.SSA.SSAReorder.Names
import Silmaril.Proofs.SSA.SSAReorder.Scopes
import Silmaril.Proofs.SSA.SSAReorder.Support
import Silmaril.Proofs.SSA.SSAReorder.Shrinking
import Silmaril.Proofs.SSA.SSAReorder.Construction

/-! New proofs of the strict-erasure comparison in Neel Krishnaswami’s §§4.2–4.3. -/

public section

namespace SSA.Ord

/-! ## Constructing the reordering -/

section

variable {S : Sig} {Γ L : Ctx S} {P Q : Iface S Γ L}

/-- Sufficient per-node test when the second block fits into the first
block's full contexts. The embedding can vary from node to node. -/
theorem Prog.namedAs_of_embed (G : Prog P) (H : Prog Q)
    (f : Ren Q.N P.N) (hb : ∀ n, Q.bnd n = P.bnd (mapNode f n))
    (n : Q.Node) (m : P.Node) (hm : mapNode f n = m)
    (σ : Ren (Q.use n) (P.use m)) (μ : Ren (Q.jmp n) (P.jmp m))
    (hu : ∀ ⦃A : S.Ty⦄ (x : Var (Q.use n) A), P.useName m (σ x) = GVar.relab f hb (Q.useName n x))
    (hj : ∀ ⦃A : S.Ty⦄ (x : Var (Q.jmp n) A), P.jmpName m (μ x) = GLab.relab f (Q.jmpName n x))
    (hs : HEq (G.blk m) ((H.blk n).ren μ (Ren.appLift _ σ))) :
    HEq (H.namedAs P f hb n) (G.named (mapNode f n)) :=
  Proofs.Prog.namedAs_of_embed G H f hb n m hm σ μ hu hj hs

/-- Original occurrences must correspond to occurrences with the same
binder. This rules out capture even with equal types and control flow. -/
theorem Prog.SameBlocks.fv_match {G : Prog P} {H : Prog Q} {f : Ren Q.N P.N}
    {hb : ∀ n, Q.bnd n = P.bnd (mapNode f n)} (h : G.SameBlocks H f hb)
    (n : Q.Node) (m : P.Node) (hm : mapNode f n = m) {A : S.Ty}
    (x : Var (P.use m) A) (hx : (G.blk m).FV (Var.appR (ent m) x)) :
    ∃ y, (H.blk n).FV (Var.appR (ent n) y) ∧ GVar.relab f hb (Q.useName n y) = P.useName m x :=
  Proofs.Prog.SameBlocks.fv_match h n m hm x hx

/-- Necessity of the syntactic comparison, even with nonminimal interfaces. -/
theorem Prog.Reorder.sameBlocks {G : Prog P} {H : Prog Q} (w : G.Reorder H) :
    G.SameBlocks H w.f w.bnd :=
  Proofs.Prog.Reorder.sameBlocks w

/-- Compare unshrunk programs. Only the target's full contexts need distinct
names. No condition on its parent function or on reachability is needed. -/
theorem Prog.exists_reorder_of_sameBlocks (G : Prog P) (H : Prog Q)
    (f : Ren Q.N P.N) (g : Ren P.N Q.N)
    (fg : ∀ ⦃A : S.Ty⦄ (x : Var P.N A), f (g x) = x)
    (gf : ∀ ⦃A : S.Ty⦄ (x : Var Q.N A), g (f x) = x)
    (hb : ∀ n, Q.bnd n = P.bnd (mapNode f n)) (hs : G.SameBlocks H f hb)
    (hi : ∀ n, Inj (Q.useName n) ∧ Inj (Q.jmpName n)) :
    ∃ w : G.exact.fv.Reorder H.exact.fv, w.f = f ∧ w.g = g :=
  Proofs.Prog.exists_reorder_of_sameBlocks G H f g fg gf hb hs hi

/-- The criterion on unshrunk strict syntax is necessary and sufficient,
for the specified typed label permutation and binding telescopes. -/
theorem SRgn.sameBlocks_iff_reorder (β β' : SRgn S Γ L)
    (f : Ren β'.iface.N β.iface.N) (g : Ren β.iface.N β'.iface.N)
    (fg : ∀ ⦃A : S.Ty⦄ (x : Var β.iface.N A), f (g x) = x)
    (gf : ∀ ⦃A : S.Ty⦄ (x : Var β'.iface.N A), g (f x) = x)
    (hb : ∀ n, β'.iface.bnd n = β.iface.bnd (mapNode f n)) :
    β.prog.SameBlocks β'.prog f hb ↔ ∃ w : β.blocks.Reorder β'.blocks, w.f = f ∧ w.g = g :=
  Proofs.SRgn.sameBlocks_iff_reorder β β' f g fg gf hb

/-- Each local map of any reordering of shrunk strict erasures is bijective. -/
theorem SRgn.reorder_bijective {β β' : SRgn S Γ L} (w : β.blocks.Reorder β'.blocks)
    (n : β'.iface.Node) (A : S.Ty) :
    Function.Bijective (@w.use n A) ∧ Function.Bijective (@w.jmp n A) :=
  Proofs.SRgn.reorder_bijective w n A

/-- (R3) for two original programs. Derivations may use different trees and
include unreachable blocks. Only the actual named block syntax must agree. -/
theorem Prog.reg_eqv_of_sameBlocks (G : Prog P) (H : Prog Q) (f : Ren Q.N P.N) (g : Ren P.N Q.N)
    (fg : ∀ ⦃A : S.Ty⦄ (x : Var P.N A), f (g x) = x)
    (gf : ∀ ⦃A : S.Ty⦄ (x : Var Q.N A), g (f x) = x)
    (hb : ∀ n, Q.bnd n = P.bnd (mapNode f n)) (hs : G.SameBlocks H f hb)
    (hi : ∀ n, Inj (Q.useName n) ∧ Inj (Q.jmpName n))
    {par : TLab P.N → Option (TLab P.N)} {par' : TLab Q.N → Option (TLab Q.N)}
    (hr : Flow.Rooted par) (hr' : Flow.Rooted par')
    (d : P.Der (fun _ => True) par Γ P.inpName L P.exitName none)
    (d' : Q.Der (fun _ => True) par' Γ Q.inpName L Q.exitName none) :
    Rgn.Eqv (d.reg G) (d'.reg H) :=
  Proofs.Prog.reg_eqv_of_sameBlocks G H f g fg gf hb hs hi hr hr' d d'

end

namespace SRgn

variable {S : Sig} {Γ L : Ctx S} (β β' : SRgn S Γ L)
  (f : Ren β'.iface.N β.iface.N) (g : Ren β.iface.N β'.iface.N)
  (fg : ∀ ⦃A : S.Ty⦄ (x : Var β.iface.N A), f (g x) = x)
  (gf : ∀ ⦃A : S.Ty⦄ (x : Var β'.iface.N A), g (f x) = x)
  (hb : ∀ n, β'.iface.bnd n = β.iface.bnd (mapNode f n))
  (hs : β.prog.SameBlocks β'.prog f hb)

/-- Construct the typed reordering. Choice is used because the port chooses
the two support enumerations and their strengthened blocks noncomputably. -/
noncomputable def reorderOfSameBlocks : β.blocks.Reorder β'.blocks :=
  ((sameBlocks_iff_reorder β β' f g fg gf hb).mp hs).choose

/-- The constructed reordering uses the prescribed label permutation. -/
theorem reorderOfSameBlocks_maps :
    (reorderOfSameBlocks β β' f g fg gf hb hs).f = f ∧
    (reorderOfSameBlocks β β' f g fg gf hb hs).g = g :=
  ((sameBlocks_iff_reorder β β' f g fg gf hb).mp hs).choose_spec

include g fg gf hs in
/-- Strict regions with the same named blocks have equal translations. -/
theorem eqv_of_sameBlocks : Rgn.Eqv β.rgn β'.rgn :=
  eqv_of_reorder β β' (reorderOfSameBlocks β β' f g fg gf hb hs)

end SRgn

/-! ## Shrinking -/

section

variable {S : Sig} {Γ L : Ctx S} {P Q : Iface S Γ L}

theorem Prog.named_exact_fv (G : Prog P) (n : P.Node) :
    G.exact.fv.named n = G.named n :=
  Proofs.Prog.named_exact_fv G n

theorem Prog.namedAs_exact_fv (G : Prog P) (H : Prog Q) (f : Ren Q.N P.N)
    (hb : ∀ n, Q.bnd n = P.bnd (mapNode f n)) (n : Q.Node) :
    H.exact.fv.namedAs G.exact.fvIface f hb n = H.namedAs P f hb n :=
  Proofs.Prog.namedAs_exact_fv G H f hb n

/-- Neither restricting jumps nor thinning assumptions changes the comparison. -/
theorem Prog.sameBlocks_exact_fv_iff (G : Prog P) (H : Prog Q) (f : Ren Q.N P.N)
    (hb : ∀ n, Q.bnd n = P.bnd (mapNode f n)) :
    G.exact.fv.SameBlocks H.exact.fv f hb ↔ G.SameBlocks H f hb :=
  Proofs.Prog.sameBlocks_exact_fv_iff G H f hb

/-- Shrinking the free variables after the jump labels leaves every jump live. -/
theorem Prog.exact_fv_exact (G : Prog P) : G.exact.fv.Exact :=
  Proofs.Prog.exact_fv_exact G

theorem Prog.exact_fv_injective (G : Prog P) (n : P.Node)
    (h : Inj (P.useName n) ∧ Inj (P.jmpName n)) :
    Inj (G.exact.fvIface.useName n) ∧ Inj (G.exact.fvIface.jmpName n) :=
  Proofs.Prog.exact_fv_injective G n h

end

/-! ## Local maps -/

section

variable {S : Sig} {E E' Γ Γ' Δ Δ' J J' V K : Ctx S}

/-- Every free variable on the left has a free variable on the right
with the same image in the common context. -/
theorem Blk.fv_match (a : Blk S (E ++ Γ) Δ J) (b : Blk S (E' ++ Γ') Δ' J')
    (he : E' = E) (hd : Δ' = Δ)
    (u : Ren Γ V) (v : Ren Γ' V) (j : Ren J K) (k : Ren J' K)
    (h : HEq (b.ren k (Ren.appLift E' v)) (a.ren j (Ren.appLift E u)))
    {A : S.Ty} (x : Var Γ A) (hx : a.FV (Var.appR E x)) :
    ∃ y, b.FV (Var.appR E' y) ∧ v y = u x :=
  Proofs.Blk.fv_match a b he hd u v j k h x hx

/-- Exact support lets us lift equality in an ambient context back to the
local contexts. The fixed prefix E need not occur in the block. -/
theorem Blk.exists_ren_of_common (a : Blk S (E ++ Γ) Δ J) (b : Blk S (E' ++ Γ') Δ' J')
    (he : E' = E) (hd : Δ' = Δ)
    (u : Ren Γ V) (v : Ren Γ' V) (j : Ren J K) (k : Ren J' K)
    (hv : Inj v) (hk : Inj k)
    (hu : ∀ ⦃A : S.Ty⦄ (x : Var Γ A), a.FV (Var.appR E x)) (hj : a.Exact)
    (h : HEq (b.ren k (Ren.appLift E' v)) (a.ren j (Ren.appLift E u))) :
    ∃ σ : Ren Γ Γ', ∃ μ : Ren J J', NP u v σ ∧ NP j k μ ∧
      HEq b (a.ren μ (Ren.appLift E σ)) :=
  Proofs.Blk.exists_ren_of_common a b he hd u v j k hv hk hu hj h

theorem Blk.common_of_ren (a : Blk S (E ++ Γ) Δ J) (b : Blk S (E' ++ Γ') Δ' J')
    (he : E' = E) (hd : Δ' = Δ)
    (u : Ren Γ V) (v : Ren Γ' V) (j : Ren J K) (k : Ren J' K)
    (σ : Ren Γ Γ') (μ : Ren J J') (hσ : NP u v σ) (hμ : NP j k μ)
    (h : HEq b (a.ren μ (Ren.appLift E σ))) :
    HEq (b.ren k (Ren.appLift E' v)) (a.ren j (Ren.appLift E u)) :=
  Proofs.Blk.common_of_ren a b he hd u v j k σ μ hσ hμ h

theorem Blk.ren_surjective (a : Blk S (E ++ Γ) Δ J) (b : Blk S (E' ++ Γ') Δ' J')
    (he : E' = E) (hd : Δ' = Δ) (σ : Ren Γ Γ') (μ : Ren J J')
    (h : HEq b (a.ren μ (Ren.appLift E σ)))
    (hu : ∀ ⦃A : S.Ty⦄ (x : Var Γ' A), b.FV (Var.appR E' x)) (hj : b.Exact) (A : S.Ty) :
    Function.Surjective (@σ A) ∧ Function.Surjective (@μ A) :=
  Proofs.Blk.ren_surjective a b he hd σ μ h hu hj A

end

/-! ## Lexical scopes -/

section

variable {S : Sig} {Γ L : Ctx S} {A : S.Ty}

/-- Lexical assumptions and available jump labels have distinct global names. -/
theorem STree.names_injective (t : STree S Γ L) (n : t.iface.Node) :
    Inj (t.iface.useName n) ∧ Inj (t.iface.jmpName n) :=
  Proofs.STree.names_injective t n

end

/-! ## Typed names -/

section

variable {S : Sig} {Γ L N M : Ctx S} {d : Option (Lab N) → Ctx S}
  {e : Option (Lab M) → Ctx S} {A : S.Ty}

theorem GLab.index_injective : Function.Injective (GLab.index (N := N) (L := L) (A := A)) :=
  Proofs.GLab.index_injective

theorem GVar.index_injective :
    Function.Injective (GVar.index (Γ := Γ) (N := N) (bnd := d) (A := A)) :=
  Proofs.GVar.index_injective

theorem GLab.relab_injective {f : Ren M N} (hf : Inj f) :
    Function.Injective (GLab.relab (L := L) f (A := A)) :=
  Proofs.GLab.relab_injective hf

theorem GVar.relab_injective {f : Ren M N} (hf : Inj f) (hb : ∀ n, e n = d (mapNode f n)) :
    Function.Injective (GVar.relab (Γ := Γ) f hb (A := A)) :=
  Proofs.GVar.relab_injective hf hb

end

/-! ## Occurrences and cancellation -/

section

variable {S : Sig} {Γ Θ Δ J K : Ctx S} {A B : S.Ty}

theorem Blk.fv_ren (b : Blk S Γ Δ J) (κ : Ren J K) (ρ : Ren Γ Θ) (x : Var Γ B) (h : b.FV x) :
    (b.ren κ ρ).FV (ρ x) :=
  Proofs.Blk.fv_ren b κ ρ x h

theorem Blk.occ_ren (b : Blk S Γ Δ J) (κ : Ren J K) (ρ : Ren Γ Θ) (x : Var J B)
    (h : b.Occ x) : (b.ren κ ρ).Occ (κ x) :=
  Proofs.Blk.occ_ren b κ ρ x h

theorem appLift_inj (E : Ctx S) {ρ : Ren Γ Θ} (hρ : Inj ρ) : Inj (Ren.appLift E ρ) :=
  Proofs.appLift_inj E hρ

/-- Injective label and variable maps reflect equality, including under binders. -/
theorem Blk.ren_inj {κ : Ren J K} {ρ : Ren Γ Θ} (hκ : Inj κ) (hρ : Inj ρ)
    (v w : Blk S Γ Δ J) (h : v.ren κ ρ = w.ren κ ρ) : v = w :=
  Proofs.Blk.ren_inj hκ hρ v w h

end

end SSA.Ord
