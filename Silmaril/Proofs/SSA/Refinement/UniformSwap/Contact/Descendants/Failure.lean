module

public import Silmaril.SSA.Refinement.UniformSwap.Contact.Descendants.Defs
import Silmaril.Proofs.SSA.Refinement.UniformSwap.Contact.Descendants.Permutations
import Silmaril.Proofs.SSA.Refinement.UniformSwap.Contact.Descendants.Closure

/-!
# One fixed observer forces arbitrarily late separating contacts

Independent proofs for **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.15 (O), at
`d92c7ea60350d4e818fe68f39d23bc43f1a14b41`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap.Contact

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

variable {J : Set (A × Part 𝔸 W Fml)}
  {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

namespace Descendants

namespace Proofs

variable {v w : A × Part 𝔸 W Fml} {ctx : Trial M sem sd c v} {m : ℕ}

theorem hit_back (h : ctx.hit τ m w) : Back M sem sd c m v w := by
  let _ := ctx.action
  obtain ⟨s, z, U, i, x, r, walk, _, _, out, rfl, _⟩ := h
  let L := ctx.env.loop M sem c fun _ => False
  obtain ⟨named, id, tbl, part, tok, state⟩ := ctx.start
  have start : Start (record L) ctx.names ctx.table ctx.root v.2 ctx.token (ctx.names, (ctx.state, false)) :=
    ⟨Contact.Proofs.named_record named, id, tbl, part, tok,
      fun π fix => Prod.ext (Contact.Proofs.reg_sup (Finset.Subset.refl _) π fix) (state π fix)⟩
  exact ⟨_, inferInstance, _, _, _, _, _, _, ctx.bound, start, fits_one_iff.mp ctx.fits, walk, out⟩

theorem hit_private (h : ctx.hit τ m w) : (privateNames ctx.names τ w.1 w.2).Nonempty := by
  let _ := ctx.action
  obtain ⟨_, _, U, _, x, r, _, _, _, _, rfl, _, _, yes, sub, _, _, _, _, no⟩ := h
  obtain ⟨i, hi, _⟩ := exposed_of_blocked yes no
  obtain ⟨mem, fresh⟩ := Finset.mem_sdiff.mp hi
  exact ⟨i, Finset.mem_sdiff.mpr ⟨mem, fun h => fresh (Finset.union_subset_union_left
    (Finset.union_subset_union_left sub) h)⟩⟩

variable (H : RunSquare M sem J J' sd c c' τ)
  {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {q : E.Q}
  {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸} {o : Option Fml}

include H in
/-- Failure localizes at an actual return. No finite-outcome or reverse
body comparison is needed to extract the first separating swap. -/
theorem step (bound : sd ∪ supp v.1 ⊆ D) (mem : v ∈ J)
    (st : Start E D T t v.2 o q) (fit : Fits sem (Cfg.one T t (Tree.dagger c v.1) v.2 o) (E.part q))
    (yes : Infs M sem E D (Cfg.one T t (Tree.dagger c v.1) v.2 o) q)
    (no : ¬ Infs M sem E D (Cfg.one T t (Tree.dagger c' (τ v.1)) v.2 o) q) :
    ∃ a, After M sem sd c v a ∧ ∃ (ctx : Trial M sem sd c a) (n : ℕ),
      ∀ m ≥ n, ∃ w ∈ J, ctx.hit τ m w ∧ Separated M sem c τ ctx.names w := by
  classical
  let K := cone M sem J sd c v
  let small := restrict H v
  by_contra fail
  push Not at fail
  have ok : Contact.Proofs.Resolved M sem K sd c τ := by
    intro a ha ctx n
    obtain ⟨m, ge, help⟩ := fail a ha.2 ctx n
    refine ⟨m, ge, ?_⟩
    rintro ⟨x, r⟩ hr hit
    exact canReplace small (Finset.subset_union_left.trans ctx.bound) hr (help _ hr.1 hit)
  exact no (Contact.Proofs.infs_of_resolved small ok bound ⟨mem, .refl⟩ st fit yes)

end Proofs
end Descendants
end SSA.Pool.UniformSwap.Contact
