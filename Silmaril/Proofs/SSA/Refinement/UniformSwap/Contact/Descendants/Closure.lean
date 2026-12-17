module

public import Silmaril.SSA.Refinement.UniformSwap.Contact.Descendants.Defs

/-!
# Restricting a body square to all reachable inputs and parts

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

variable {v y z : A × Part 𝔸 W Fml}

abbrev cone (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (J : Set (A × Part 𝔸 W Fml))
    (sd : Finset 𝔸) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (v : A × Part 𝔸 W Fml) :=
  {w ∈ J | After M sem sd c v w}

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 Y] in
private theorem once (x : A) : Tree.rounds c 1 x = c x := by
  rw [Tree.rounds]
  have e : Sum.elim (fun z : Y => Tree.ret (.inl z)) (Tree.rounds c 0) = Tree.ret := by
    funext z
    cases z <;> rfl
  rw [e, Tree.bind_ret]

theorem restrict (H : RunSquare M sem J J' sd c c' τ) (v : A × Part 𝔸 W Fml) :
    RunSquare M sem (cone M sem J sd c v) J' sd c c' τ where
  hW := H.hW
  hM := H.hM
  hE := H.hE
  hI := H.hI
  hsem := H.hsem
  hJ := fun _ _ h _ mem => ⟨mem.1, mem.2.trans h⟩
  hJ' := H.hJ'
  hcs := H.hcs
  hcs' := H.hcs'
  hτs := H.hτs
  hc' := H.hc'
  hτJ := fun _ _ _ h => H.hτJ _ _ _ ⟨h.1.1, h.2⟩
  stable := fun π fix a r e => ⟨H.stable π fix a r e.1, e.2.tail (.inr ⟨π, fix, rfl⟩)⟩
  round := fun _ _ _ b s e => H.round _ _ _ b s ⟨e.1.1, e.2⟩
  hc := by
    intro D x p base arg e
    have valid := H.hc D x p base arg ⟨e.1.1, e.2⟩
    refine ⟨valid.sup, ?_⟩
    intro E act U q t T o sub st sp fit K σ q' r
    have ok := valid.runs E U q t T o sub st sp fit K σ q' r
    refine ⟨ok.nofault, ?_, ok.stop⟩
    rintro i (a | y) u out
    · exact (ok.out i _ _ out)
    obtain ⟨rfl, mem, names⟩ := ok.out i _ _ out
    refine ⟨rfl, ⟨mem, e.1.2.tail (.inl ?_)⟩, names⟩
    have inD := supp_subset (Tree.supports_of_ret arg)
    refine ⟨E, act, U, q, i, T, o, (K, σ, q'), (Finset.union_subset base inD).trans sub, st, ?_, ?_, out⟩
    · rwa [once]
    · rwa [once]

variable (H : RunSquare M sem J J' sd c c' τ)

include H in
theorem back_mem {m} (h : Back M sem sd c m v y) (mem : v ∈ J) : y ∈ J := by
  obtain ⟨E, act, D, q, t, T, o, ⟨U, σ, e⟩, bound, start, fit, r, out⟩ := h
  obtain ⟨base, arg⟩ := Finset.union_subset_iff.mp bound
  have valid := ValidRuns.rounds H.hW H.hM H.hE H.hI H.hsem H.hJ H.hcs H.hc m base
    (Machine.supports_ret_of_supp arg) ⟨mem, start.part⟩
  exact ((valid.runs E D q t T o subset_rfl start (stopOk_empty _) fit U σ e r).out t _ _ out).2.1

include H in
theorem after_mem (h : After M sem sd c v y) (mem : v ∈ J) : y ∈ J := by
  induction h with
  | refl => exact mem
  | tail _ e ih =>
    rcases e with r | ⟨π, fix, rfl⟩
    · exact back_mem H r ih
    · exact H.stable π fix _ _ ih

end Proofs
end Descendants
end SSA.Pool.UniformSwap.Contact
