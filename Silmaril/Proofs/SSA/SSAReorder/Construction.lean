module

public import Silmaril.SSA.SSAReorder.Defs
import Silmaril.Proofs.SSA.SSAReorder.Names
import Silmaril.Proofs.SSA.SSAReorder.Scopes
import Silmaril.Proofs.SSA.SSAReorder.Shrinking
import Silmaril.Proofs.SSA.SSAReorder.Support

/-! Build Krishnaswami's typed reordering from a comparison of original syntax. -/

public section

namespace SSA.Ord.Proofs

variable {S : Sig} {Γ L : Ctx S} {P Q : Iface S Γ L}

private theorem ent_eq {N M : Ctx S} (f : Ren M N) (n : Option (Lab M)) :
    ent n = ent (mapNode f n) := by
  cases n <;> rfl

/-- Sufficient per-node test when the second block fits into the first
block's full contexts. The embedding can vary from node to node. -/
theorem Prog.namedAs_of_embed (G : Prog P) (H : Prog Q)
    (f : Ren Q.N P.N) (hb : ∀ n, Q.bnd n = P.bnd (mapNode f n))
    (n : Q.Node) (m : P.Node) (hm : mapNode f n = m)
    (σ : Ren (Q.use n) (P.use m)) (μ : Ren (Q.jmp n) (P.jmp m))
    (hu : ∀ ⦃A : S.Ty⦄ (x : Var (Q.use n) A), P.useName m (σ x) = GVar.relab f hb (Q.useName n x))
    (hj : ∀ ⦃A : S.Ty⦄ (x : Var (Q.jmp n) A), P.jmpName m (μ x) = GLab.relab f (Q.jmpName n x))
    (hs : HEq (G.blk m) ((H.blk n).ren μ (Ren.appLift _ σ))) :
    HEq (H.namedAs P f hb n) (G.named (mapNode f n)) := by
  subst m
  symm
  apply Blk.common_of_ren (H.blk n) (G.blk _) (by cases n <;> rfl) (hb n).symm
    _ _ _ _ σ μ _ _ hs
  · exact fun _ x => congrArg GVar.index (hu x)
  · exact fun _ x => congrArg GLab.index (hj x)

/-- Original occurrences must correspond to occurrences with the same
binder. This rules out capture even with equal types and control flow. -/
theorem Prog.SameBlocks.fv_match {G : Prog P} {H : Prog Q} {f : Ren Q.N P.N}
    {hb : ∀ n, Q.bnd n = P.bnd (mapNode f n)} (h : G.SameBlocks H f hb)
    (n : Q.Node) (m : P.Node) (hm : mapNode f n = m) {A : S.Ty}
    (x : Var (P.use m) A) (hx : (G.blk m).FV (Var.appR (ent m) x)) :
    ∃ y, (H.blk n).FV (Var.appR (ent n) y) ∧ GVar.relab f hb (Q.useName n y) = P.useName m x := by
  subst m
  obtain ⟨y, hy, he⟩ := Blk.fv_match (G.blk _) (H.blk n) (ent_eq f n) (hb n)
    (fun _ z => (P.useName _ z).index) (fun _ z => (GVar.relab f hb (Q.useName n z)).index)
    (fun _ z => (P.jmpName _ z).index) (fun _ z => (GLab.relab f (Q.jmpName n z)).index)
    (h n) x hx
  exact ⟨y, hy, GVar.index_injective he⟩

/-- Necessity of the syntactic comparison, even with nonminimal interfaces. -/
theorem Prog.Reorder.sameBlocks {G : Prog P} {H : Prog Q} (w : G.Reorder H) :
    G.SameBlocks H w.f w.bnd := by
  intro n
  apply Blk.common_of_ren (G.blk _) (H.blk n) (ent_eq w.f n) (w.bnd n)
    _ _ _ _ (w.use n) (w.jmp n) _ _ (w.blk n)
  · exact fun _ x => congrArg GVar.index (w.useName n x)
  · exact fun _ x => congrArg GLab.index (w.jmpName n x)

private theorem reorder_exact (G : Prog P) (H : Prog Q) (f : Ren Q.N P.N) (g : Ren P.N Q.N)
    (fg : ∀ ⦃A : S.Ty⦄ (x : Var P.N A), f (g x) = x)
    (gf : ∀ ⦃A : S.Ty⦄ (x : Var Q.N A), g (f x) = x)
    (hb : ∀ n, Q.bnd n = P.bnd (mapNode f n)) (hs : G.SameBlocks H f hb)
    (hu : ∀ n ⦃A : S.Ty⦄ (x : Var (P.use n) A), (G.blk n).FV (Var.appR (ent n) x))
    (hj : G.Exact) (hi : ∀ n, Inj (Q.useName n) ∧ Inj (Q.jmpName n)) :
    ∃ w : G.Reorder H, w.f = f ∧ w.g = g := by
  have hf : Inj f := fun A x y h => (gf x).symm.trans ((congrArg (@g A) h).trans (gf y))
  have localMaps (n : Q.Node) :
      ∃ σ : Ren (P.use (mapNode f n)) (Q.use n), ∃ μ : Ren (P.jmp (mapNode f n)) (Q.jmp n),
        NP (P.useName (mapNode f n)) (fun _ x => GVar.relab f hb (Q.useName n x)) σ ∧
        NP (P.jmpName (mapNode f n)) (fun _ x => GLab.relab f (Q.jmpName n x)) μ ∧
        HEq (H.blk n) ((G.blk (mapNode f n)).ren μ (Ren.appLift _ σ)) := by
    let v : Ren (Q.use n) (GVar.context Γ P.N P.bnd) :=
      fun _ x => (GVar.relab f hb (Q.useName n x)).index
    let k : Ren (Q.jmp n) (P.N ++ L) := fun _ x => (GLab.relab f (Q.jmpName n x)).index
    have hv : Inj v := fun _ _ _ h =>
      (hi n).1 _ _ (GVar.relab_injective hf hb (GVar.index_injective h))
    have hk : Inj k := fun _ _ _ h =>
      (hi n).2 _ _ (GLab.relab_injective hf (GLab.index_injective h))
    obtain ⟨σ, μ, hσ, hμ, eq⟩ := Blk.exists_ren_of_common (G.blk _) (H.blk n)
      (ent_eq f n) (hb n) (fun _ x => (P.useName _ x).index) v
      (fun _ x => (P.jmpName _ x).index) k hv hk (hu _) (hj _) (hs n)
    exact ⟨σ, μ, fun _ x => GVar.index_injective (hσ x),
      fun _ x => GLab.index_injective (hμ x), eq⟩
  choose σ μ hσ hμ eq using localMaps
  exact ⟨⟨f, g, fg, gf, hb, σ, hσ, μ, hμ, eq⟩, rfl, rfl⟩

/-- Compare unshrunk programs. Only the target's full contexts need distinct
names. No condition on its parent function or on reachability is needed. -/
theorem Prog.exists_reorder_of_sameBlocks (G : Prog P) (H : Prog Q)
    (f : Ren Q.N P.N) (g : Ren P.N Q.N)
    (fg : ∀ ⦃A : S.Ty⦄ (x : Var P.N A), f (g x) = x)
    (gf : ∀ ⦃A : S.Ty⦄ (x : Var Q.N A), g (f x) = x)
    (hb : ∀ n, Q.bnd n = P.bnd (mapNode f n)) (hs : G.SameBlocks H f hb)
    (hi : ∀ n, Inj (Q.useName n) ∧ Inj (Q.jmpName n)) :
    ∃ w : G.exact.fv.Reorder H.exact.fv, w.f = f ∧ w.g = g := by
  exact reorder_exact G.exact.fv H.exact.fv f g fg gf hb
    ((Prog.sameBlocks_exact_fv_iff G H f hb).mpr hs)
    G.exact.fv_exact (Prog.exact_fv_exact G) (fun n => Prog.exact_fv_injective H n (hi n))

/-- The criterion on unshrunk strict syntax is necessary and sufficient,
for the specified typed label permutation and binding telescopes. -/
theorem SRgn.sameBlocks_iff_reorder (β β' : SRgn S Γ L)
    (f : Ren β'.iface.N β.iface.N) (g : Ren β.iface.N β'.iface.N)
    (fg : ∀ ⦃A : S.Ty⦄ (x : Var β.iface.N A), f (g x) = x)
    (gf : ∀ ⦃A : S.Ty⦄ (x : Var β'.iface.N A), g (f x) = x)
    (hb : ∀ n, β'.iface.bnd n = β.iface.bnd (mapNode f n)) :
    β.prog.SameBlocks β'.prog f hb ↔ ∃ w : β.blocks.Reorder β'.blocks, w.f = f ∧ w.g = g := by
  constructor
  · intro hs
    exact Prog.exists_reorder_of_sameBlocks β.prog β'.prog f g fg gf hb hs
      (STree.names_injective β'.tree)
  · rintro ⟨w, rfl, _⟩
    exact (Prog.sameBlocks_exact_fv_iff β.prog β'.prog w.f hb).mp (Prog.Reorder.sameBlocks w)

/-- Each local map of any reordering of shrunk strict erasures is bijective. -/
theorem SRgn.reorder_bijective {β β' : SRgn S Γ L} (w : β.blocks.Reorder β'.blocks)
    (n : β'.iface.Node) (A : S.Ty) :
    Function.Bijective (@w.use n A) ∧ Function.Bijective (@w.jmp n A) := by
  let m := mapNode w.f n
  obtain ⟨hu, hj⟩ := Prog.exact_fv_injective β.prog m (STree.names_injective β.tree m)
  obtain ⟨su, sj⟩ := Blk.ren_surjective (β.blocks.blk m) (β'.blocks.blk n)
    (ent_eq w.f n) (w.bnd n) (w.use n) (w.jmp n) (w.blk n)
    (β'.prog.exact.fv_exact n) (Prog.exact_fv_exact β'.prog n) A
  refine ⟨⟨?_, su⟩, ⟨?_, sj⟩⟩
  · intro x y h
    apply hu x y
    exact (w.useName n x).symm.trans (h ▸ w.useName n y)
  · intro x y h
    apply hj x y
    exact (w.jmpName n x).symm.trans (h ▸ w.jmpName n y)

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
    Rgn.Eqv (d.reg G) (d'.reg H) := by
  obtain ⟨w, _⟩ := Prog.exists_reorder_of_sameBlocks G H f g fg gf hb hs hi
  rw [← Iface.Der.reg_exact G d, ← Iface.Der.reg_exact H d']
  erw [← Iface.Der.reg_fv G.exact, ← Iface.Der.reg_fv H.exact]
  exact w.reg_eqv hr hr' _ _

end SSA.Ord.Proofs
