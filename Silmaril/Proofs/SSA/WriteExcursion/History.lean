module

public import Silmaril.Proofs.SSA.WriteExcursion.Criterion

/-! # What a sequence of changing writes and resets retains

Independent proofs in Neel Krishnaswami’s [concurrent SSA](../../../../NOTICES/KrishnaswamiSSA/README.md). -/

public section
noncomputable section

namespace SSA.WriteExcursion.Proofs

open Ref SSA.Std HavocDerivations
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
local notation "I" => model A
local notation "T" => thr A
local notation "D" => CDer (specs A) (eff A) (ax A)
local notation "sp" => Specs.sp (specs A)
variable {Γ : Ctx sig} {k : sig.LTy}
variable {x y : Key Γ} {u v w : Word Γ} {Q : Assn (model A) Γ}
  {F P : CAssn (thr A) Γ} {L : LTyR (thr A).parts Γ k} {b : Bool}
  {s t : CTm (thr A) Γ k .reg} {ε : Fx}

/-! ## Normalize changing stores and complete resets -/

section Normalize

open History

theorem typed_history (h : History Γ) (u : Word Γ)
    (hs : D (.reg .part L s (known x y (h.summary u).2) ε)) :
    D (.reg .part L (h.run x y s) (known x y u) Fx.none) := by
  induction h generalizing u with
  | stop => exact .subEffectReg .part hs (Fx.le_none _)
  | store v more ih => exact put_type u (ih v hs)
  | havoc more ih => exact reset_type (ih u hs)

private theorem prefix_store (u v : Word Γ) (z : Option (Word Γ))
    (hs : D (.reg .part L s (known x y w) ε)) :
    D (.eqReg b L (put y v (normal x y (z, w) s)) (normal x y (z, w) s) (known x y u)) := by
  cases z with
  | none => exact overwrite u v hs
  | some a => exact overwrite u v (reset_type (put_type a hs))

private theorem prefix_reset (u : Word Γ) (z : Option (Word Γ))
    (hs : D (.reg .part L s (known x y w) ε)) :
    D (.eqReg b L (reset x (normal x y (z, w) s)) (visit x y w (z.getD u) s) (known x y u)) := by
  cases z with
  | none => exact (same (reset_type (put_type u hs))).symmReg
  | some a => exact twice u (put_type a hs)

theorem normalize (h : History Γ) (u : Word Γ)
    (hs : D (.reg .part L s (known x y (h.summary u).2) ε)) :
    D (.eqReg b L (h.run x y s) (normal x y (h.summary u) s) (known x y u)) := by
  induction h generalizing u with
  | stop => exact (same hs).symmReg
  | store v more ih =>
    exact (put_eq u (ih v hs)).transReg (prefix_store u v (more.summary v).1 hs)
  | havoc more ih =>
    exact (reset_eq (ih u hs)).transReg (prefix_reset u (more.summary u).1 hs)

theorem before_test (h : History Γ) (e : h.summary u = (some v, w))
    (hs : D (.reg .part L s (known x y w) ε)) :
    D (.eqReg b L (h.run x y s) (visit x y w v s) (known x y u)) := by
  have t : D (.reg .part L s (known x y (h.summary u).2) ε) := by rw [e]; exact hs
  have eq := normalize (b := b) h u t
  rwa [e] at eq

end Normalize

/-! ## Derivability for histories with the same final store -/

section Compare

variable {a z : Word Γ}

private theorem close_visit (u₀ u v z : Word Γ) (hs : D (.reg .part L s (known x y w) ε)) :
    D (.eqReg b L (put y u (visit x y z v (put y w s))) (visit x y w v s) (known x y u₀)) := by
  have e := overwrite (b := b) u₀ u (reset_type (put_type v (put_type z hs)))
  exact e.transReg (put_eq u₀ (reset_eq (overwrite v z hs)))

/-- Enter from v and append a write of w. Eliminate the surrounding
overwrites and get a switch to w with the stronger exit. -/
private theorem extract
    (e : D (.eqReg b (retTy (owned x y)) (visit x y z v done) (visit x y z w done) (start x y a u))) :
    Exchange A b x y v w := by
  have t := done_type (known (A := A) x y w)
  have middle := put_eq v (extend_pair e (wide_type t))
  have left := (close_visit (b := b) v u v z t).transReg (same (reset_type (put_type v t)))
  have right := (close_visit (b := b) v u w z t).transReg (put_eq v (reset_eq (same t)))
  exact of_switch (left.symmReg.transReg (middle.transReg right))

/-- Insert a write of w after the last reset, exchange it, then
absorb either neighboring write. -/
private theorem change_visit (u : Word Γ) (e : Exchange A b x y v w)
    (hs : D (.reg .part L s (known x y z) ε)) :
    D (.eqReg b L (visit x y z v s) (visit x y z w s) (known x y u)) := by
  have expand := put_eq u (reset_eq (overwrite (b := b) v w hs))
  have move := put_eq u (at_tail e (put_type w hs))
  exact expand.symmReg.transReg (move.transReg (overwrite u v (reset_type (put_type w hs))))

theorem compare {h g : History Γ} (l : h.summary u = (some v, z)) (r : g.summary u = (some w, z))
    (e : Exchange A b x y v w) (hs : D (.reg .part L s (known x y z) ε)) :
    D (.eqReg b L (h.run x y s) (g.run x y s) (known x y u)) :=
  (before_test h l hs).transReg ((change_visit u e hs).transReg (before_test g r hs).symmReg)

theorem compare_iff {h g : History Γ} (l : h.summary u = (some v, z)) (r : g.summary u = (some w, z))
    (a : Word Γ) :
    D (.eqReg b (retTy (owned x y)) (h.run x y done) (g.run x y done) (start x y a u)) ↔
      Exchange A b x y v w := by
  have t := (done_type (owned (A := A) x y)).conseq .part (drop_value (u := z))
  constructor
  · intro e
    have left := (before_test (b := b) h l t).eqConseq (weaken_start (u := a))
    have right := (before_test (b := b) g r t).eqConseq (weaken_start (u := a))
    exact extract (left.symmReg.transReg (e.transReg right))
  · intro e
    exact (compare l r e t).eqConseq weaken_start

end Compare

/-! ## A necessary observation for any relational separator -/

section Observations

universe i

variable {X : Type i} {O : Observer Γ X} {h g : History Γ} {a z : Word Γ}

/-- A matching summary gives an actual equation using the original table. -/
private theorem identical (ok : O.Respects A b x y a u)
    (l : h.summary u = (some v, z)) (r : g.summary u = (some v, z)) :
    O.sees h u ↔ O.sees g u :=
  ok _ _ ((compare_iff l r a).2 (refl v))

/-- Expand both histories around the same three operations, differing
only in the insertion of one full reset just before the final write. -/
theorem loses (ok : O.Respects A b x y a u)
    (l : h.summary u = (some v, z)) (r : g.summary u = (some w, z))
    (yes : O.sees h u) (no : ¬ O.sees g u) : O.Loses u v w z := by
  let pre (s : History Γ) := History.store v (.havoc (.store w s))
  let endWrite := History.store z .stop
  have e : O.sees (pre endWrite) u := (identical (g := pre endWrite) ok l rfl).1 yes
  obtain ⟨p, hp, q, hq, m, hm, t, ht, out⟩ := e
  refine ⟨p, q, m, t, hp, hq, hm, ht, out, fun retry => no ?_⟩
  exact (identical (g := pre (.havoc endWrite)) ok r rfl).2 ⟨p, hp, q, hq, m, hm, t, ht, retry⟩

private theorem survives (stay : ∀ q, O.havoc w q q) : ¬ O.Loses u v w z := by
  rintro ⟨_, _, _, t, _, _, _, _, yes, no⟩
  exact no ⟨t, stay t, yes⟩

theorem agrees (ok : O.Respects A b x y a u)
    (l : h.summary u = (some v, z)) (r : g.summary u = (some w, z))
    (left : ∀ q, O.havoc v q q) (right : ∀ q, O.havoc w q q) :
    O.sees h u ↔ O.sees g u := by
  constructor
  · intro yes
    by_contra no
    exact survives right (loses ok l r yes no)
  · intro yes
    by_contra no
    exact survives left (loses ok r l yes no)

end Observations

end SSA.WriteExcursion.Proofs
