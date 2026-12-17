module

public import Silmaril.SSA.UniformTotal.Levels.Defs

/-! Independent Silmaril proofs for **Neel Krishnaswami**'s *ssa-v2*,
`notes/concurrent/total-runs.md` §§3.4–4 at
`d074be4b2ee66ad5192b7889c8ffc0100a9e300d`.
See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Pool.TotalBounds.Proofs

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)} {lvl : F → ℕ}
  {D : Finset A} {p : Part A W F} {c : Tree (thrSigF A F S).R X}
  {m m' : WithTop ℕ} {O : Finset ℕ}

variable {K : Set ℕ} {q r : Part A W F}

private abbrev Tracks (lvl : F → ℕ) (K : Set ℕ) (p : Part A W F) (O : Finset ℕ) : Prop :=
  HeldInv lvl p O ∧ extra lvl p O = K

omit [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F] in
private theorem levels_mono (h : HeldLe p q) : heldLevels lvl p ⊆ heldLevels lvl q := by
  rintro n ⟨a, v, hv, yes, rfl⟩
  obtain ⟨w, hw, yep, same⟩ := h a v hv yes
  exact ⟨a, w, hw, yep, congrArg lvl same⟩

omit [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F] in
private theorem tracks_same (h : Tracks lvl K p O) (pq : HeldLe p q) (qp : HeldLe q p) :
    Tracks lvl K q O := by
  have same := Set.Subset.antisymm (levels_mono (lvl := lvl) qp) (levels_mono pq)
  exact ⟨HeldInv.of_le qp h.1, by rw [extra, same]; exact h.2⟩

private theorem tracks_join (j : Join p r q) (no : NoHeld r) :
    Tracks lvl K p O ↔ Tracks lvl K q O := by
  have pq := HeldLe.of_join_left j
  have qp := heldLe_of_join_noHeld j no
  exact ⟨fun h => tracks_same h pq qp, fun h => tracks_same h qp pq⟩

private theorem levels_held {a : A} {cl : LCell F} (yes : cl.held = true)
    (j : Join p (cell W a cl) q) :
    heldLevels lvl q = insert (lvl cl.fml) (heldLevels lvl p) := by
  ext n
  constructor
  · rintro ⟨b, v, hv, hh, rfl⟩
    by_cases e : b = a
    · subst b
      exact Or.inl (congrArg lvl (join_cell_fml j hv))
    · exact Or.inr ⟨b, v, (join_cell_val_of_ne j e).symm.trans hv, hh, rfl⟩
  · rintro (rfl | hn)
    · exact levels_mono (HeldLe.of_join_right j) ⟨a, cl, FMap.val_single_self .., yes, rfl⟩
    · exact levels_mono (HeldLe.of_join_left j) hn

private theorem levels_free (j : Join p r q) (no : NoHeld r) :
    heldLevels lvl q = heldLevels lvl p :=
  Set.Subset.antisymm (levels_mono (heldLe_of_join_noHeld j no)) (levels_mono (HeldLe.of_join_left j))

private theorem tracks_acquire {a : A} {cl : LCell F} (h : Tracks lvl K p O)
    (j : Join r (cell W a cl) p) (no : cl.held = false)
    (j' : Join r (cell W a (cl.setHeld true)) q) (low : Below (lvl cl.fml) m O) :
    Tracks lvl K q (insert (lvl cl.fml) O) := by
  refine ⟨h.1.acquire j j' low.2, ?_⟩
  have fresh : lvl cl.fml ∉ O := fun mem => Nat.lt_irrefl _ (low.2 _ mem)
  rw [← h.2, extra, extra, levels_held rfl j', levels_free j (noHeld_cell_iff.mpr no)]
  change (↑(insert (lvl cl.fml) O) : Set ℕ) \ insert (lvl cl.fml) _ = _
  ext n
  by_cases eq : n = lvl cl.fml <;> simp [eq, fresh]

private theorem tracks_release {a : A} {cl : LCell F} {x y : Part A W F}
    (h : Tracks lvl K p O) (j : Join r (cell W a cl) p) (yes : cl.held = true)
    (split : Join x y r) (no : NoHeld x) (j' : Join y (cell W a (cl.setHeld false)) q) :
    Tracks lvl K q (O.erase (lvl cl.fml)) := by
  refine ⟨h.1.release j yes (Sub.of_join_right split) j', ?_⟩
  rw [← h.2, extra, extra, levels_held yes j, levels_free (join_comm split) no,
    levels_free j' (noHeld_cell_iff.mpr rfl)]
  ext n
  by_cases eq : n = lvl cl.fml <;> simp [eq]

variable {Q : PostT A W F X} {Sp : PostP A W F}

/-- The portion of the tracked lockset outside the held cells is
constant along a totally safe thread. A forked child keeps its own post. -/
theorem track (semFree : ∀ f v, v ∈ sem f → NoHeld v)
    (h : M.SafeDTotRev True sem lvl Q Sp D c p m O) (hi : HeldInv lvl p O) :
    M.SafeDTotRev True sem lvl (fun L B => {y | y ∈ Q L B ∧ HeldInv lvl y.2 L ∧
      extra lvl y.2 L = extra lvl p O}) Sp D c p m O := by
  let K := extra lvl p O
  refine Machine.SafeDTotRev.induction (P := fun Q Sp D c p m O => Tracks lvl K p O →
    M.SafeDTotRev True sem lvl (fun L B => {y | y ∈ Q L B ∧ Tracks lvl K y.2 L})
      Sp D c p m O) ?_ h ⟨hi, rfl⟩
  intro Q Sp D c p m O g ok
  apply Machine.SafeDTotRev.fold
  refine ⟨g.sup, g.bot, fun x e => ⟨g.ret x e, ok⟩, g.stop, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k v κ e w z j
    obtain ⟨safe, nb, rest⟩ := g.base k v κ e w z j
    refine ⟨safe, nb, fun B b z' step fresh => ?_⟩
    obtain ⟨r, jr, _, ih⟩ := rest B b z' step fresh
    exact ⟨r, jr, ih (tracks_same ok (HeldLe.of_tok_eq rfl) (HeldLe.of_tok_eq rfl))⟩
  · intro f t κ e
    obtain ⟨prec, x, y, mem, j, hn, rest⟩ := g.fork f t κ e
    have par := (tracks_join (join_comm j) (hn trivial)).mpr ok
    exact ⟨prec, x, y, mem, j, hn, fun a ha =>
      ⟨(rest a ha).1.1, fun r jr => ((rest a ha).2 r jr).2 ((tracks_join jr noHeld_hdl).mp par)⟩⟩
  · intro a κ e
    obtain ⟨f, r, j, hb, rest⟩ := g.join a κ e
    have par := (tracks_join j noHeld_hdl).mpr ok
    exact ⟨f, r, j, hb, fun q mem v jv => (rest q mem v jv).2 ((tracks_join jv (semFree f q mem)).mp par)⟩
  · intro a κ e
    obtain ⟨f, r, j, he, _, ih⟩ := g.detach a κ e
    exact ⟨f, r, j, he, ih ((tracks_join j noHeld_hdl).mpr ok)⟩
  · intro f κ e
    obtain ⟨prec, x, y, mem, j, hn, rest⟩ := g.newlock f κ e
    have par := (tracks_join (join_comm j) (hn trivial)).mpr ok
    exact ⟨prec, x, y, mem, j, hn, fun a ha r jr => (rest a ha r jr).2
      ((tracks_join jr (noHeld_cell_iff.mpr rfl)).mp par)⟩
  · intro a κ e
    obtain ⟨cl, r, unheld, j, hb, rest⟩ := g.acquire a κ e
    refine ⟨cl, r, unheld, j, hb, fun q mem x y jx jy => (rest q mem x y jx jy).2 ?_⟩
    exact (tracks_join jy (semFree _ q mem)).mp (tracks_acquire ok j unheld jx (hb trivial))
  · intro a κ e
    obtain ⟨cl, r, x, y, held, prec, j, mem, split, hn, rest⟩ := g.release a κ e
    exact ⟨cl, r, x, y, held, prec, j, mem, split, hn, fun u ju =>
      (rest u ju).2 (tracks_release ok j held split (hn trivial) ju)⟩
  · intro a κ e
    obtain ⟨f, r, j, rest⟩ := g.destroy a κ e
    have par := (tracks_join j (noHeld_cell_iff.mpr rfl)).mpr ok
    exact ⟨f, r, j, fun q mem v jv => (rest q mem v jv).2 ((tracks_join jv (semFree _ q mem)).mp par)⟩

omit [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F] in
/-- At identical ownership and with the same extra levels, compatible
locksets agree. The extra levels need not be empty. -/
theorem same_lockset {L : Finset ℕ} (h : HeldInv lvl p O) (h' : HeldInv lvl p L)
    (same : extra lvl p O = extra lvl p L) : O = L := by
  ext n
  by_cases held : n ∈ heldLevels lvl p
  · obtain ⟨a, v, hv, hh, rfl⟩ := held
    exact iff_of_true (h.mem hv hh) (h'.mem hv hh)
  · have iff := Set.ext_iff.mp same n
    simpa [extra, held] using iff

end SSA.Pool.TotalBounds.Proofs
