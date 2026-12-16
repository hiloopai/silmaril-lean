module

public import Silmaril.Proofs.SSA.RAVPool.Footprint

public section

namespace SSA.RAV.OpenPool.Proofs

open Pool Nom SepAlg
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {W U F X : Type} [NomSepAlg A W] [NomSepAlg A U] [Nominal A F] [Nominal A X]
  {M : Machine A S W}
  {H : Over M U} {sem : F → Set (Part A W F)} {E : Pool.Env A W F X}
  {s : Cfg A S W F X} {q : E.Q} {D : Finset A}

private theorem first {p : Part A W F} (h : supp (𝔸 := A) p ⊆ D) :
    supp (𝔸 := A) p.1 ⊆ D := by
  rw [supp_prod] at h
  exact Finset.subset_union_left.trans h

variable [MulAction (FinPerm A) E.Q]

private theorem support (hk : Known E D s q) (i : Slot A) :
    supp (𝔸 := A) (footprint s (E.part q) i) ⊆ D := by
  have h0 : supp (𝔸 := A) (emp : W) ⊆ D := by simp [SSA.supp_emp]
  have hb := Cfg.supports_tbl hk.pool
  unfold footprint
  cases i with
  | env => exact first (hk.env.supp_part Finset.Subset.rfl hk.state)
  | rest => exact first (Cfg.supp_rest hk.pool)
  | tok t => change supp (s.tokPart t).1 ⊆ D; rw [tok]; exact h0
  | thr t =>
    cases he : s.pool.val t with
    | none => simp only [Cfg.part, he]; exact h0
    | some e =>
      obtain ⟨c, p⟩ := e
      rw [Cfg.part_thr_of he]
      exact first (Cfg.supports_thr hk.pool he).2.2
  | out t =>
    cases he : s.out.val t with
    | none => simp only [Cfg.part, he]; exact h0
    | some e =>
      obtain ⟨x, p⟩ := e
      rw [Cfg.part_out_of he]
      exact first (Cfg.supports_out hk.pool he).2.2
  | ent a =>
    cases he : s.th.val a with
    | none => simp only [Cfg.part, he]; exact h0
    | some e =>
      obtain ⟨Q, e⟩ := e
      rw [Cfg.part_ent_of he]
      cases e with
      | running => exact h0
      | stopped p => exact first (ThrE.supp_of_stopped (Tbl.supports_th hb he).2.2)
  | lock a =>
    cases he : s.lk.val a with
    | none => simp only [Cfg.part, he]; exact h0
    | some e =>
      obtain ⟨Q, e⟩ := e
      rw [Cfg.part_lock_of he]
      cases e with
      | held => exact h0
      | free p => exact first (LockE.supp_of_free (Tbl.supports_lk hb he).2.2)

theorem extend (hk : Known E D s q) {i : Slot A} {x : U × RA.View A}
    (hx : Current H D (footprint s (E.part q) i) x) :
    ∃ r, Valid H E ((D, s, q), r) ∧ r i = x := by
  let w := footprint s (E.part q)
  let r := fun j => (H.lift (w j), H.vlift (w j))
  have ha : Aligned H D w r := fun j => freshLift H (support hk j)
  have he := put ha i (w := w i) hx
  rw [Function.update_eq_self] at he
  exact ⟨_, he, Function.update_self ..⟩

variable {T : Tbl A W F} {t : A} {o : Option F} {p : Part A W F}
  {c d : Tree (thrSigF A F S).R X}

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
theorem one_same (g : Part A W F) :
    footprint (Cfg.one T t c p o) g = footprint (Cfg.one T t d p o) g := by
  funext i
  cases i <;> try rfl
  case thr a =>
    by_cases he : a = t <;> simp [footprint, Cfg.part, Cfg.one, he]

theorem calibratedOne {K : Finset A} {r : Store A U} {Sp : Finset A → Set (Part A W F)}
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D c p) (hd : D ⊆ K)
    (hk : Start E K T t p o q) (ho : StopOk sem Sp o) (hf : Fits sem (Cfg.one T t d p o) (E.part q))
    (hr : Valid H E ((K, Cfg.one T t d p o, q), r)) :
    Calibrated H sem E ((K, Cfg.one T t c p o, q), r) := by
  have hg := good_one_of_safeDRev hs hd ho (fits_one_iff.mp hf)
  have hc : Supports (↑K : Set A) c := hs.unfold.sup.mono (Finset.coe_subset.mpr hd)
  refine ⟨?_, hg, hk.known hc⟩
  change Aligned H K (footprint (Cfg.one T t c p o) (E.part q)) r
  rwa [one_same (d := d)]

end SSA.RAV.OpenPool.Proofs
