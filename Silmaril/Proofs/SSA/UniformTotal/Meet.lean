module

public import Silmaril.SSA.Krishnaswami.Thread.TEqRefl.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDTotLaws.Thms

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

variable {Q Q' : PostT A W F X} {Sp Sp' : PostP A W F}

/-- A single tree checked at two ceilings and the same lockset can satisfy
both postconditions together at the first ceiling. -/
theorem meet (h : M.SafeDTotRev True sem lvl Q Sp D c p m O)
    (h' : M.SafeDTotRev True sem lvl Q' Sp' D c p m' O) :
    M.SafeDTotRev True sem lvl (fun L K => Q L K ∩ Q' L K)
      (fun L K => Sp L K ∩ Sp' L K) D c p m O := by
  revert m' Q' Sp'
  refine Machine.SafeDTotRev.induction (P := fun Q Sp D c p m O => ∀ {m' Q' Sp'},
    M.SafeDTotRev True sem lvl Q' Sp' D c p m' O →
    M.SafeDTotRev True sem lvl (fun L K => Q L K ∩ Q' L K)
      (fun L K => Sp L K ∩ Sp' L K) D c p m O) ?_ h
  intro Q Sp D c p m O h m' Q' Sp' high
  have g := high.unfold
  -- Align the resource splits as in Krishnaswami's SafeDF.gives.
  have handle {a : A} {f f' : F} {r r' : Part A W F}
      (j : Join r (hdl W a f) p) (j' : Join r' (hdl W a f') p) : f = f' ∧ r = r' := by
    have e := (hdl_sub (Sub.of_join_right j)).symm.trans (hdl_sub (Sub.of_join_right j'))
    obtain rfl : f = f' := congrArg Excl.val (Option.some.inj e)
    exact ⟨rfl, join_cancel j j'⟩
  apply Machine.SafeDTotRev.fold
  refine ⟨h.sup, h.bot, fun x e => ⟨h.ret x e, g.ret x e⟩,
    fun κ e => ⟨h.stop κ e, g.stop κ e⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k v κ e w z j
    obtain ⟨ok, nb, rest⟩ := h.base k v κ e w z j
    refine ⟨ok, nb, fun B b z' step fresh => ?_⟩
    obtain ⟨r, jr, _, ih⟩ := rest B b z' step fresh
    obtain ⟨r', jr', safe⟩ := (g.base k v κ e w z j).2.2 B b z' step fresh
    obtain rfl := join_cancel jr jr'
    exact ⟨r, jr, ih safe⟩
  · intro f t κ e
    obtain ⟨prec, x, y, mem, j, hn, rest⟩ := h.fork f t κ e
    obtain ⟨_, x', y', mem', j', _, rest'⟩ := g.fork f t κ e
    obtain rfl := prec p x x' mem mem' (Sub.of_join_left j) (Sub.of_join_left j')
    obtain rfl := join_cancel (join_comm j) (join_comm j')
    exact ⟨prec, x, y, mem, j, hn, fun a ha =>
      ⟨(rest a ha).1.1, fun r jr => ((rest a ha).2 r jr).2 ((rest' a ha).2 r jr)⟩⟩
  · intro a κ e
    obtain ⟨f, r, j, hb, rest⟩ := h.join a κ e
    obtain ⟨f', r', j', _, rest'⟩ := g.join a κ e
    obtain ⟨rfl, rfl⟩ := handle j j'
    exact ⟨f, r, j, hb, fun q mem v jv => (rest q mem v jv).2 (rest' q mem v jv)⟩
  · intro a κ e
    obtain ⟨f, r, j, he, _, ih⟩ := h.detach a κ e
    obtain ⟨f', r', j', _, safe⟩ := g.detach a κ e
    obtain ⟨rfl, rfl⟩ := handle j j'
    exact ⟨f, r, j, he, ih safe⟩
  · intro f κ e
    obtain ⟨prec, x, y, mem, j, hn, rest⟩ := h.newlock f κ e
    obtain ⟨_, x', y', mem', j', _, rest'⟩ := g.newlock f κ e
    obtain rfl := prec p x x' mem mem' (Sub.of_join_left j) (Sub.of_join_left j')
    obtain rfl := join_cancel (join_comm j) (join_comm j')
    exact ⟨prec, x, y, mem, j, hn, fun a ha r jr => (rest a ha r jr).2 (rest' a ha r jr)⟩
  · intro a κ e
    obtain ⟨cl, r, unheld, j, hb, rest⟩ := h.acquire a κ e
    obtain ⟨cl', r', _, j', _, rest'⟩ := g.acquire a κ e
    obtain ⟨whole, atKey, _⟩ := cell_sub (Sub.of_join_right j)
    have ef := (join_cell_fml j' atKey).symm.trans (join_cell_fml j atKey)
    rw [ef] at rest'
    refine ⟨cl, r, unheld, j, hb, fun q mem x y jx jy => ?_⟩
    have free := cell_unheld j unheld jx atKey
    obtain rfl := join_func jx (cell_set j atKey (.inr free) true)
    exact (rest q mem _ y jx jy).2 (rest' q mem _ y (cell_set j' atKey (.inr free) true) jy)
  · intro a κ e
    obtain ⟨cl, r, x, y, held, prec, j, mem, split, hn, rest⟩ := h.release a κ e
    obtain ⟨cl', r', x', y', held', _, j', mem', split', _, rest'⟩ := g.release a κ e
    obtain ⟨whole, atKey, _⟩ := cell_sub (Sub.of_join_right j)
    have ef := (join_cell_fml j' atKey).symm.trans (join_cell_fml j atKey)
    rw [ef] at mem' rest'
    obtain rfl := prec p x x' mem mem'
      ((Sub.of_join_left split).trans (Sub.of_join_left j))
      ((Sub.of_join_left split').trans (Sub.of_join_left j'))
    obtain ⟨v, jv, jx⟩ := join_assoc split (cell_set j atKey (.inl held) false)
    obtain ⟨v', jv', jx'⟩ := join_assoc split' (cell_set j' atKey (.inl held') false)
    obtain rfl := join_cancel (join_comm jx) (join_comm jx')
    refine ⟨cl, r, x, y, held, prec, j, mem, split, hn, fun u ju => ?_⟩
    obtain rfl := join_func jv ju
    exact (rest v jv).2 (rest' v jv')
  · intro a κ e
    obtain ⟨f, r, j, rest⟩ := h.destroy a κ e
    obtain ⟨f', r', j', rest'⟩ := g.destroy a κ e
    have eq := (cell_full_sub (Sub.of_join_right j)).symm.trans (cell_full_sub (Sub.of_join_right j'))
    obtain rfl : f = f' := congrArg LCell.fml (Option.some.inj eq)
    obtain rfl := join_cancel j j'
    exact ⟨f, r, j, fun q mem v jv => (rest q mem v jv).2 (rest' q mem v jv)⟩

end SSA.Pool.TotalBounds.Proofs
