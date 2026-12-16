module

public import Silmaril.SSA.QuotientIteration.Typed.Defs
import Silmaril.SSA.PoolBisim.Thms

public section

namespace Silmaril.SSA.QuotientIteration.Typed.Proofs

open _root_.SSA Nom SepAlg PoolBisim
open scoped ProdAlg

universe u

variable {𝔸 W F : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 F]
    {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    {M : Machine 𝔸 S W} {sem : F → Set (Part 𝔸 W F)}
    {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable {s : Finset 𝔸} {P : Finset 𝔸 → Set (X × Part 𝔸 W F)}
    {Q : Finset 𝔸 → Set (Y × Part 𝔸 W F)} {R : Finset 𝔸 → Set (Z × Part 𝔸 W F)}

variable (H : Hypotheses M sem)

theorem eval_injective : Function.Injective (eval (M := M) (sem := sem) (s := s) (P := P) (Q := Q)) := by
  intro a b h
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  exact Quotient.sound h

include H in
theorem proj_eq_of_toPool {f g : Family M sem s P Q}
    (h : ∀ e : Entry s P, toPool M sem (f.tree e.input) = toPool M sem (g.tree e.input)) :
    f.proj = g.proj := by
  refine Quotient.sound (funext fun e => Quotient.sound ?_)
  have a := (f.safe e).conseq (Q' := fun _ => Set.univ) (fun _ _ _ => trivial) (fun _ => subset_rfl)
  have b := (g.safe e).conseq (Q' := fun _ => Set.univ) (fun _ _ _ => trivial) (fun _ => subset_rfl)
  obtain ⟨le, ge⟩ := (toPool_eq_iff H.w1 H.equivariant H.formulas
    (f.support.apply_of e.code e.known) (g.support.apply_of e.code e.known)).mp (h e) e.part
  exact ⟨⟨a, b, le⟩, ⟨b, a, ge⟩⟩

include H in
theorem proj_eq_of_toRes {f g : Family M sem s P Q}
    (h : ∀ e : Entry s P,
      (M.toRes F H.equivariant H.noInvent H.w1).app (f.tree e.input) =
        (M.toRes F H.equivariant H.noInvent H.w1).app (g.tree e.input)) :
    f.proj = g.proj :=
  Quotient.sound (funext fun e => Quotient.sound
    ((Machine.toRes_eq_iff.mp (h e)).equivS H.w1 H.persistent H.equivariant H.noInvent H.formulas
      (f.safe e) (g.safe e)))

include H in
theorem dagger_congr (mono : Monotone P) {f g : Family M sem s P (Round Q P)}
    (h : f.eval = g.eval) : f.dagger.eval = g.dagger.eval := by
  refine funext fun e => Quotient.sound ?_
  change Pool.Equiv M sem e.names (FsTree.dagger f.tree e.input).val
    (FsTree.dagger g.tree e.input).val e.part
  rw [FsTree.dagger_val f.adm, FsTree.dagger_val g.adm]
  have safe (b : Family M sem s P (Round Q P)) (v : Entry s P) :=
    (b.safe v).conseq (fun _ => Pool.sumPost_subset_univ) (fun _ => subset_rfl)
  exact Pool.Equiv.dagger H.w1 H.persistent H.equivariant H.noInvent H.formulas
    (fun _ _ h => mono h) f.support g.support
    (fun D a r hs ha hp => safe f ⟨D, a, r, hs, Tree.supports_ret_iff.mp ha, hp⟩)
    (fun D a r hs ha hp => safe g ⟨D, a, r, hs, Tree.supports_ret_iff.mp ha, hp⟩)
    (fun D a r hs ha hp => Quotient.exact (congrFun h ⟨D, a, r, hs, Tree.supports_ret_iff.mp ha, hp⟩))
    e.code (Tree.supports_ret_iff.mpr e.known) e.legal

include H in
theorem seq_congr (mono : Monotone Q) {f f' : Family M sem s P Q} {g g' : Family M sem s Q R}
    (hf : f.eval = f'.eval) (hg : g.eval = g'.eval) : (f.seq g).eval = (f'.seq g').eval := by
  refine funext fun e => Quotient.sound ?_
  change Pool.Equiv M sem e.names (FsTree.bind (f.tree e.input) g.tree).val
    (FsTree.bind (f'.tree e.input) g'.tree).val e.part
  rw [FsTree.bind_val _ g.adm, FsTree.bind_val _ g'.adm]
  have first : Pool.Equiv M sem e.names (f.tree e.input).val (f'.tree e.input).val e.part :=
    Quotient.exact (congrFun hf e)
  have next (D : Finset 𝔸) (a : Y) (r : Part 𝔸 W F) (hs : e.names ⊆ D)
      (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 F S).R Y)) (hq : (a, r) ∈ Q D) :
      Pool.Equiv M sem D (g.tree a).val (g'.tree a).val r :=
    Quotient.exact (congrFun hg ⟨D, a, r, e.code.trans hs, Tree.supports_ret_iff.mp ha, hq⟩)
  have left := Pool.Equiv.bind_left H.w1 H.persistent H.equivariant H.noInvent H.formulas
    g.support e.code first
    ((f.safe e).bind g.support e.code (fun D a r hs ha hq => (next D a r hs ha hq).1.safe))
    ((f'.safe e).bind g.support e.code (fun D a r hs ha hq => (next D a r hs ha hq).1.safe))
  apply left.trans
  constructor
  · exact Pool.LeS.bind_right H.w1 H.persistent H.equivariant H.noInvent H.formulas
      (fun _ _ h => mono h) (fun _ _ _ => subset_rfl) g.support g'.support e.code (f'.safe e)
      (fun D a r hs ha hq => (next D a r hs ha hq).1)
  · exact Pool.LeS.bind_right H.w1 H.persistent H.equivariant H.noInvent H.formulas
      (fun _ _ h => mono h) (fun _ _ _ => subset_rfl) g'.support g.support e.code (f'.safe e)
      (fun D a r hs ha hq => (next D a r hs ha hq).2)

theorem toPool_of_proj_eq {f g : Family (X := X) M sem s (fun _ => Set.univ) Q}
    (h : f.proj = g.proj) (x : X) : toPool M sem (f.tree x) = toPool M sem (g.tree x) := by
  obtain ⟨d, hd⟩ := (FsTree.ret (𝔸 := 𝔸) (S := thrSigF 𝔸 F S) x).2
  refine Quotient.sound ⟨d ∪ s, fun p => ?_⟩
  let e : Entry s (fun _ => Set.univ) :=
    ⟨d ∪ s, x, p, Finset.subset_union_right, (Tree.supports_ret_iff.mp hd).mono (by simp), trivial⟩
  have eq := Quotient.exact (congrFun (Quotient.exact h) e)
  exact ⟨eq.1.shows, eq.2.shows⟩

theorem resume_congr {f g : Family M sem s P Q} (h : f.eval = g.eval) : f.resume.eval = g.resume.eval := by
  funext e
  rcases e with ⟨D, y | x, p, ds, known, legal⟩
  · rfl
  · exact congrFun h ⟨D, x, p, ds, (fun π hπ => Sum.inr.inj (known π hπ)), legal⟩

end Silmaril.SSA.QuotientIteration.Typed.Proofs
