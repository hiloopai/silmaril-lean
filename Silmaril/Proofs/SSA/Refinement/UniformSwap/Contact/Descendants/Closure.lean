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

private theorem subpost (H : RunSquare M sem J J' sd c c' τ)
    (P : A × Part 𝔸 W Fml → Prop) (keep : ∀ v w, P v → Back M sem sd c 1 v w → P w)
    (D : Finset 𝔸) (x : A) (p : Part 𝔸 W Fml) (base : sd ⊆ D)
    (arg : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R A))
    (e : (x, p) ∈ Machine.namesPost {v ∈ J | P v} D) :
    ValidRuns M sem (fun U => sumPost Set.univ (Machine.namesPost {v ∈ J | P v} U))
      (fun _ => ∅) D (c x) p := by
  have valid := H.hc D x p base arg ⟨e.1.1, e.2⟩
  refine ⟨valid.sup, ?_⟩
  intro E act U q t T o sub st sp fit K σ q' r
  have ok := valid.runs E U q t T o sub st sp fit K σ q' r
  refine ⟨ok.nofault, ?_, ok.stop⟩
  rintro i (a | y) u out
  · exact (ok.out i _ _ out)
  obtain ⟨rfl, mem, names⟩ := ok.out i _ _ out
  refine ⟨rfl, ⟨mem, keep _ _ e.1.2 ?_⟩, names⟩
  have inD := supp_subset (Tree.supports_of_ret arg)
  refine ⟨E, act, U, q, i, T, o, (K, σ, q'), (Finset.union_subset base inD).trans sub, st, ?_, ?_, out⟩
  · rwa [once]
  · rwa [once]

/-- The source post stays inside the cone because it contains ordinary
returns. Permutation edges allow the original name changes as well. -/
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
  hc := subpost H _ (fun _ _ r h => r.tail (.inl h))

variable (H : RunSquare M sem J J' sd c c' τ)

include H in
theorem back_path {m} (h : Back M sem sd c m v y) (mem : v ∈ J) :
    y ∈ J ∧ Relation.ReflTransGen (Back M sem sd c 1) v y := by
  obtain ⟨E, act, D, q, t, T, o, ⟨U, σ, e⟩, bound, start, fit, r, out⟩ := h
  obtain ⟨base, arg⟩ := Finset.union_subset_iff.mp bound
  let P := Relation.ReflTransGen (Back M sem sd c 1) v
  have hc := subpost H P (fun _ _ p r => p.tail r)
  have valid := ValidRuns.rounds (J := Machine.namesPost {w ∈ J | P w}) H.hW H.hM H.hE H.hI H.hsem
    (fun _ _ sub _ k => ⟨k.1, k.2.trans sub⟩) H.hcs hc m base
    (Machine.supports_ret_of_supp arg) ⟨⟨mem, .refl⟩, start.part⟩
  exact ((valid.runs E D q t T o subset_rfl start (stopOk_empty _) fit U σ e r).out t _ _ out).2.1

include H in
theorem after_mem (h : After M sem sd c v y) (mem : v ∈ J) : y ∈ J := by
  induction h with
  | refl => exact mem
  | tail _ e ih =>
    rcases e with r | ⟨π, fix, rfl⟩
    · exact (back_path H r ih).1
    · exact H.stable π fix _ _ ih

variable {X : Type u}

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
/-- Track all subtrees, including those of descendants. Reusing
the two-pool step and move lemmas avoids enumerating node kinds. -/
private theorem invariant {E : Env 𝔸 W Fml X} {s z : State S E}
    (r : (sys M sem E).Reach s z) (f : X → X) :
    let R := fun (u w : Tree (thrSigF 𝔸 Fml S).R X) => u = w ∧ Tree.bind u (fun a => Tree.ret (f a)) = u
    let P := fun (x : X) (_ : X) => f x = x
    (∃ ρ, PRel R P s.2.1 ρ) → ∃ ρ, PRel R P z.2.1 ρ := by
  intro R P init
  induction r with
  | refl => exact init
  | tail _ e ih =>
    obtain ⟨ρ, hr⟩ := ih
    rcases e with step | ⟨_, move⟩
    · cases step with
      | mk _ h _ =>
        obtain ⟨_, _, rel⟩ := h.rel hr (by
          intro u w p hu hw nonbot
          obtain ⟨_, v, rfl, same⟩ := hr.thr hu
          have eq : u = w := congrArg Prod.fst (Option.some.inj (v.symm.trans hw))
          subst w
          rcases Tree.cases u with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
          · exact (nonbot rfl).elim
          · rw [Tree.ret_bind] at same
            exact .ret (Tree.ret_inj same)
          · rw [Tree.bind_node] at same
            exact .node fun i => ⟨rfl, congrFun (Tree.node_inj same) i⟩)
        exact ⟨_, rel⟩
    · cases move with
      | mk _ _ h _ _ =>
        obtain ⟨_, _, _, rel, _⟩ := h.rel hr
        exact ⟨_, rel⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem fixed (h : Back M sem sd c 1 v y) (f : A → A)
    (same : Tree.bind (c v.1) (Tree.rmap f) = c v.1) : f y.1 = y.1 := by
  obtain ⟨E, _, D, q, t, T, o, u, _, _, _, walk, out⟩ := h
  rw [once] at walk
  have map : (fun z : Y ⊕ A => Tree.ret (Sum.map id f z) : _ → Tree (thrSigF 𝔸 Fml S).R _) = Tree.rmap f := by
    funext z
    cases z <;> rfl
  rw [← map] at same
  obtain ⟨_, hr⟩ := invariant walk (Sum.map id f) ⟨_, prel_singleD16 T t v.2 o ⟨rfl, same⟩⟩
  obtain ⟨_, _, eq, _⟩ := hr.out.left out
  exact Sum.inr.inj eq

end Proofs
end Descendants
end SSA.Pool.UniformSwap.Contact
