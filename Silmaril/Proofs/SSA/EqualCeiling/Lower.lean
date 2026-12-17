module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDTotLaws.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolSafe.Thms

/-! **Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/total-runs.md` §4 (O1)(c),
revision `95e9c8ce9ffb4a0ef2b90529e09df2e79f50fad2`.
Independent Silmaril extension to a common ceiling. See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Pool.EqualCeiling.Proofs

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)} {lvl : F → ℕ}
  {D : Finset A} {p : Part A W F} {c : Tree (thrSigF A F S).R X}
  {m : WithTop ℕ} {O : Finset ℕ}

variable {pf f : Part A W F} {Q : PostT A W F X} {Sp : PostP A W F}
  {P : Finset A → Set (X × Part A W F)} {U : Finset A → Set (Part A W F)}

/-- If zero belongs to the entry lockset, partial safety on a subpart
without held cells suffices to lower the principal ceiling to zero.
The full part may hold locks. Child ceilings and both posts are unchanged. -/
theorem lower_of_safe_subpart (semFree : ∀ q r, r ∈ sem q → NoHeld r)
    (total : M.SafeDTotRev True sem lvl Q Sp D c pf m O) (zero : 0 ∈ O)
    (split : Join p f pf) (free : NoHeld p) (safe : M.SafeDRev sem P U D c p) :
    M.SafeDTotRev True sem lvl Q Sp D c pf 0 O := by
  refine Machine.SafeDTotRev.induction (P := fun Q Sp D c pf _ O =>
    ∀ p, 0 ∈ O → Join p f pf → NoHeld p → M.SafeDRev sem P U D c p →
      M.SafeDTotRev True sem lvl Q Sp D c pf 0 O) ?_ total p zero split free safe
  intro Q Sp D c pf m O big p zero split free safe
  have small := safe.unfold
  -- If the larger part accepts a new resource, the smaller part accepts
  -- it too. Keep the frame on the principal thread.
  have grow {r s x t : Part A W F} (j : Join r f s) (jx : Join s x t)
      (nr : NoHeld r) (nx : NoHeld x) : ∃ y, Join r x y ∧ Join y f t ∧ NoHeld y := by
    obtain ⟨y, jy, jf⟩ := join_xchg j jx
    exact ⟨y, jy, jf, NoHeld.join jy nr nx⟩
  apply Machine.SafeDTotRev.fold
  refine ⟨big.sup, big.bot, big.ret, big.stop, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k v κ e g w j
    obtain ⟨ok, nb, rest⟩ := big.base k v κ e g w j
    obtain ⟨fg, jfg, jw⟩ := join_assoc split.1 j
    refine ⟨ok, nb, fun B b w' step hd => ?_⟩
    obtain ⟨u, ju, _, ih⟩ := rest B b w' step hd
    obtain ⟨r, jr, next⟩ := (small.base k v κ e fg w jw).2 B b w' step hd
    obtain ⟨u', frame, ju'⟩ := join_assoc' jr jfg
    obtain rfl := join_cancel ju ju'
    exact ⟨_, ju, ih (r, p.2) zero ⟨frame, split.2⟩ free next⟩
  · intro a b κ e
    obtain ⟨prec, x, y, mem, j, hn, rest⟩ := big.fork a b κ e
    obtain ⟨_, x', r, mem', j', next⟩ := small.fork a b κ e
    obtain ⟨s, frame, js⟩ := join_assoc j' split
    obtain rfl := prec _ _ _ mem mem' (Sub.of_join_left j) (Sub.of_join_left js)
    obtain rfl := join_cancel (join_comm j) (join_comm js)
    refine ⟨prec, x, y, mem, j, hn, fun t ht => ⟨(rest t ht).1.1, fun u ju => ?_⟩⟩
    obtain ⟨v, jv, jf, nv⟩ := grow frame ju (free.of_heldLe (HeldLe.of_join_right j')) noHeld_hdl
    exact ((rest t ht).2 u ju).2 v zero jf nv ((next t ht).2 v jv)
  · intro a κ e
    obtain ⟨_, _, _, below, _⟩ := big.join a κ e
    exact (Nat.not_lt_zero _ ((below trivial).2 0 zero)).elim
  · intro a κ e
    obtain ⟨q, s, j, eq, _, ih⟩ := big.detach a κ e
    obtain ⟨q', r, j', _, next⟩ := small.detach a κ e
    obtain ⟨s', frame, js⟩ := join_xchg j' split
    obtain rfl : q = q' := congrArg Excl.val (Option.some.inj
      ((hdl_sub (Sub.of_join_right j)).symm.trans (hdl_sub (Sub.of_join_right js))))
    obtain rfl := join_cancel j js
    exact ⟨q, s, j, eq, ih r zero frame (free.of_heldLe (HeldLe.of_join_left j')) next⟩
  · intro a κ e
    obtain ⟨prec, x, y, mem, j, hn, rest⟩ := big.newlock a κ e
    obtain ⟨_, x', r, mem', j', next⟩ := small.newlock a κ e
    obtain ⟨s, frame, js⟩ := join_assoc j' split
    obtain rfl := prec _ _ _ mem mem' (Sub.of_join_left j) (Sub.of_join_left js)
    obtain rfl := join_cancel (join_comm j) (join_comm js)
    refine ⟨prec, x, y, mem, j, hn, fun t ht u ju => ?_⟩
    obtain ⟨v, jv, jf, nv⟩ := grow frame ju (free.of_heldLe (HeldLe.of_join_right j'))
      (noHeld_cell_iff.mpr rfl)
    exact (rest t ht u ju).2 v zero jf nv (next t ht v jv)
  · intro a κ e
    obtain ⟨_, _, _, _, below, _⟩ := big.acquire a κ e
    exact (Nat.not_lt_zero _ ((below trivial).2 0 zero)).elim
  · intro a κ e
    obtain ⟨_, _, _, _, held, _, j, _⟩ := small.release a κ e
    have no := noHeld_cell_iff.mp (free.of_heldLe (HeldLe.of_join_right j))
    cases no.symm.trans held
  · intro a κ e
    obtain ⟨q, s, j, rest⟩ := big.destroy a κ e
    obtain ⟨q', r, j', next⟩ := small.destroy a κ e
    obtain ⟨s', frame, js⟩ := join_xchg j' split
    obtain rfl : q = q' := congrArg LCell.fml (Option.some.inj
      ((cell_full_sub (Sub.of_join_right j)).symm.trans (cell_full_sub (Sub.of_join_right js))))
    obtain rfl := join_cancel j js
    refine ⟨q, s, j, fun x mem u ju => ?_⟩
    obtain ⟨v, jv, jf, nv⟩ := grow frame ju (free.of_heldLe (HeldLe.of_join_left j')) (semFree q x mem)
    exact (rest x mem u ju).2 v zero jf nv (next x mem v jv)

end SSA.Pool.EqualCeiling.Proofs
