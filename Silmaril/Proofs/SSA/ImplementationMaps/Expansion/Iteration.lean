module

public import Silmaril.SSA.ImplementationMaps.Pullback.Thms
import Silmaril.Proofs.SSA.ImplementationMaps.Expansion.Composition

/-!
# Heterogeneous iteration

Adapted from Neel Krishnaswami's *ssa-v2*, lean/SSA/Run/IterAgree.lean.
The invariant here is safety of the source loop on a whole state. It requires
no pre-existing separation triple, and the machines and signatures can differ.
-/

public section

namespace SSA.Ref.ImplementationMaps.Proofs

open Nom Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S T : ActSig} {W X Y : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (T.Arg k)] [∀ k, Nominal 𝔸 (T.Ret k)]
  [NomSepAlg 𝔸 W] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  {N : Machine 𝔸 S W} {M : Machine 𝔸 T W}
  {c : X → Tree S.R (Y ⊕ X)} {d : X → Tree T.R (Y ⊕ X)}
  {s t D : Finset 𝔸} {OK : X → W → Prop}

private theorem rounds_safe
    (here : ∀ x w, OK x w → ¬ M.Faults (d x) w)
    (next : ∀ x w, OK x w → ∀ B y v, M.Exits (d x) w B (.inr y) v → Disjoint B D → OK y v)
    {e w} (h : M.RHalts (fun a v => M.step a v = none) d D e w) :
    ∀ x, e = d x → ¬ OK x w := by
  induction h with
  | here h => rintro x rfl k; exact here x _ k h
  | next h b _ ih => rintro x rfl k; exact ih _ rfl (next x _ k _ _ _ h b)

private theorem rounds_exit (em : M.Equivariant) (im : M.NoInvent)
    (hd : FunSupports (↑t : Set 𝔸) d) (ht : t ⊆ D)
    (out : ∀ x w, OK x w → ∀ o, N.ExitsTo (c x) w o → M.ExitsTo (d x) w o)
    (next : ∀ x w, OK x w → ∀ B y v, N.Exits (c x) w B (.inr y) v → Disjoint B D → OK y v)
    {e w B y v} (h : N.RExits c D e w B y v) :
    ∀ x, e = c x → OK x w → M.ExitsTo (Tree.dagger d x) w (Res.mk B (y, v)) := by
  induction h with
  | @done e w v B y h b =>
    rintro x rfl k
    rw [Tree.dagger_fix]
    have g := attach em im hd.resume (out x w k _ ⟨_, _, _, h, rfl⟩) (b.mono_right ht)
      ⟨_, _, _, Exits.ret y v, rfl⟩
    rwa [Res.nu_mk, Finset.union_empty] at g
  | next h b _ ih =>
    rintro x rfl k
    rw [Tree.dagger_fix, ← Res.nu_mk]
    exact attach em im hd.resume (out x _ k _ ⟨_, _, _, h, rfl⟩) (b.mono_right ht)
      (ih _ rfl (next x _ k _ _ _ h b))

private theorem rounds_div (en : N.Equivariant) (em : M.Equivariant)
    (hc : FunSupports (↑s : Set 𝔸) c) (hs : s ⊆ D)
    (out : ∀ x w, OK x w → ∀ o, N.ExitsTo (c x) w o → M.ExitsTo (d x) w o)
    (div : ∀ x w, OK x w → N.Diverges (c x) w → M.Diverges (d x) w)
    (next : ∀ x w, OK x w → ∀ B y v, M.Exits (d x) w B (.inr y) v → Disjoint B D → OK y v)
    {x w} (h : N.LoopDiverges c D x w) (k : OK x w) : M.LoopDiverges d D x w := by
  refine ⟨fun x w => OK x w ∧ N.LoopDiverges c D x w, ⟨k, h⟩, ?_⟩
  rintro x w ⟨k, h⟩
  rcases h.unfold with g | ⟨B, y, v, e, hb, g⟩
  · exact .inl (div x w k g)
  obtain ⟨A, z, u, e', eq, ha⟩ := match_exit em (out x w k) e D
  obtain ⟨π, hπ, hp, _, _⟩ := Res.exists_perm_of_mk_eq eq D hb ha
  have e₁ : Sum.inr (π • y) = z := congrArg Prod.fst hπ
  have e₂ : π • v = u := congrArg Prod.snd hπ
  subst z u
  exact .inr ⟨_, _, _, e', ha, next x w k _ _ _ e' ha, g.smul en hc hp hs⟩

theorem dagger (en : N.Equivariant) (em : M.Equivariant) (hn : N.NoInvent) (hm : M.NoInvent)
    (hc : FunSupports (↑s : Set 𝔸) c) (hd : FunSupports (↑t : Set 𝔸) d)
    (p : ∀ x, Preserves M N (c x) (d x)) (x : X) :
    Preserves M N (Tree.dagger c x) (Tree.dagger d x) := by
  intro w h
  let OK := fun x w => ¬ N.Faults (Tree.dagger c x) w
  let D := s ∪ t ∪ supp x
  have hs : s ⊆ D := Finset.subset_union_left.trans Finset.subset_union_left
  have ht : t ⊆ D := Finset.subset_union_right.trans Finset.subset_union_left
  have hsx : s ∪ supp x ⊆ D := Finset.union_subset hs Finset.subset_union_right
  have htx : t ∪ supp x ⊆ D := Finset.union_subset ht Finset.subset_union_right
  have head : ∀ x w, OK x w → ¬ M.Faults (d x) w ∧
      (∀ o, N.ExitsTo (c x) w o ↔ M.ExitsTo (d x) w o) ∧
        (N.Diverges (c x) w ↔ M.Diverges (d x) w) := by
    intro x w k
    unfold OK at k
    rw [Tree.dagger_fix] at k
    have j := safe_head en hc.resume k
    exact (out_iff j).mp (p x w j)
  have next : ∀ x w, OK x w → ∀ B y v, N.ExitsTo (c x) w (Res.mk B (Sum.inr y, v)) →
      Disjoint B D → OK y v := by
    intro x w k B y v e hb
    unfold OK at k
    rw [Tree.dagger_fix] at k
    exact safe_tail en hc.resume k e (hb.mono_right hs)
  have f := fun x w k o => ((head x w k).2.1 o).mp
  have b := fun x w k o => ((head x w k).2.1 o).mpr
  have n := fun x w k B y v (e : N.Exits (c x) w B (.inr y) v) =>
    next x w k B y v ⟨_, _, _, e, rfl⟩
  have m := fun x w k B y v (e : M.Exits (d x) w B (.inr y) v) =>
    next x w k B y v (b x w k _ ⟨_, _, _, e, rfl⟩)
  refine (out_iff h).mpr ⟨?_, ?_, ?_⟩
  · intro j
    exact rounds_safe (fun x w k => (head x w k).1) m
      (Halts.rounds em (fault_perm em) hd j htx) x rfl h
  · intro o
    constructor
    · rintro ⟨_, _, _, e, rfl⟩
      obtain ⟨_, _, _, j, eq⟩ := e.rounds en hc hsx
      rw [eq]
      exact rounds_exit em hm hd ht f n j x rfl h
    · rintro ⟨_, _, _, e, rfl⟩
      obtain ⟨_, _, _, j, eq⟩ := e.rounds em hd htx
      rw [eq]
      exact rounds_exit en hn hc hs b m j x rfl h
  · constructor
    · intro j
      exact (rounds_div en em hc hs f (fun x w k => (head x w k).2.2.mp) m
        (j.rounds en hc D) h).diverges em hd ht
    · intro j
      exact (rounds_div em en hd ht b (fun x w k => (head x w k).2.2.mpr) n
        (j.rounds em hd D) h).diverges en hc hs

end SSA.Ref.ImplementationMaps.Proofs
