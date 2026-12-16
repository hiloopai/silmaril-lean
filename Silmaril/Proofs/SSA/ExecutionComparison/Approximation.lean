module

public import Silmaril.SSA.ExecutionComparison.Approximation.Defs

public section

namespace SSA.ExecutionComparison.Approximation.Proofs

universe u

open Nom Machine SepAlg
open scoped Pointwise

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

variable {P : S.Act → W → Prop} {c : Tree S.R X} {w : W} {n : ℕ}
  {o : Option (Res 𝔸 (X × W))}

private theorem forget (h : Finite M P c w n o) :
    o.elim (M.Halts P c w) (M.ExitsTo c w) := by
  induction h with
  | ret => exact ⟨_,_,_,.ret _ _,rfl⟩
  | halt _ _ _ ha => exact ⟨_,_,_,_,.refl _ _,rfl,ha⟩
  | @step _ _ _ _ _ _ o h _ ih =>
    cases o with
    | none =>
      obtain ⟨_,_,_,_,hr,e,hp⟩ := ih
      exact ⟨_,_,_,_,.step h hr,e,hp⟩
    | some =>
      obtain ⟨_,_,_,hr,rfl⟩ := ih
      exact ⟨_,_,_,.step h hr,rfl⟩

theorem counted : (∃ n, Finite M P c w n o) ↔ o.elim (M.Halts P c w) (M.ExitsTo c w) := by
  refine ⟨fun ⟨_,h⟩ => forget h, ?_⟩
  cases o with
  | some =>
    rintro ⟨_,_,_,h,rfl⟩
    induction h with
    | ret => exact ⟨0,.ret _ _⟩
    | step h _ ih => obtain ⟨_,t⟩ := ih; exact ⟨_,.step h t⟩
  | none =>
    rintro ⟨_,_,a,κ,h,e,hp⟩
    induction h with
    | refl => subst_vars; exact ⟨0,.halt _ _ _ hp⟩
    | step h _ ih => obtain ⟨_,t⟩ := ih e hp; exact ⟨_,.step h t⟩

variable (he : M.Equivariant) (hi : M.NoInvent)
  (hp : ∀ (π : FinPerm 𝔸) a w, P a w → P (π • a) (π • w))

include he hp in
private theorem permute (π : FinPerm 𝔸) (h : Finite M P c w n o) :
    Finite M P (π • c) (π • w) n (o.map (π • ·)) := by
  induction h with
  | ret x w =>
    simp only [Tree.smul_ret, Option.map_some, Res.smul_mk, Finset.map_empty]
    exact .ret _ _
  | halt a κ w ht => rw [Tree.smul_node]; exact .halt _ _ _ (hp π a w ht)
  | @step _ _ _ _ B _ o h _ ih =>
    have k := Finite.step (h.smul he π) ih
    cases o with
    | none => exact k
    | some z =>
      induction z using Res.ind with
      | h C y => simpa only [Option.map_some, Res.nu_mk, Res.smul_mk, Finset.map_union] using k

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
private theorem root (z : X ⊕ S.Act) (h : z ∈ c.val []) :
    match z with
    | .inl x => c = Tree.ret x
    | .inr a => ∃ κ, c = Tree.node a κ := by
  rcases Tree.cases c with rfl | ⟨x,rfl⟩ | ⟨a,κ,rfl⟩
  · exact (Part.notMem_none _ h).elim
  · have e : z = Sum.inl x := Part.mem_some_iff.mp h
    subst z; rfl
  · have e : z = Sum.inr a := Part.mem_some_iff.mp h
    subst z; exact ⟨κ,rfl⟩

include he hi hp in
theorem certificate (h : Finite M P c w n o) (D : Finset 𝔸) :
    ∃ L : List (Path S.R), ∀ t : Tree S.R X, Supports (↑D : Set 𝔸) t →
      (∀ p ∈ L, c.val p ≤ t.val p) → Finite M P t w n o := by
  induction n generalizing D c w o with
  | zero =>
    cases h with
    | ret x w =>
      refine ⟨[[]],fun t _ ht => ?_⟩
      have e : t = Tree.ret x := root (.inl x) (ht [] (by simp) _ (Part.mem_some _))
      subst t
      exact .ret _ _
    | halt a κ w ha =>
      refine ⟨[[]],fun t _ ht => ?_⟩
      obtain ⟨_,rfl⟩ := root (.inr a) (ht [] (by simp) _ (Part.mem_some _))
      exact .halt _ _ _ ha
  | succ n ih =>
    cases h with
    | @step _ d _ v B _ o h tail =>
      obtain ⟨π,C,st,hd,hr⟩ := Names.fresh he hi h 1 D
      simp only [one_smul] at st hr
      obtain ⟨a,κ,O,b,rfl,hO,hb,sub,_,hw,eq⟩ := st
      have p := permute he hp π tail
      rw [eq] at p
      obtain ⟨L,hL⟩ := ih p (D ∪ supp w ∪ C)
      refine ⟨[] :: L.map (fun q => ⟨a,b⟩ :: q), fun t ts ht => ?_⟩
      obtain ⟨f,rfl⟩ := root (.inr a) (ht [] (by simp) _ (Part.mem_some _))
      have step : M.Step (Tree.node a f) w C (f b) (π • v) :=
        ⟨a,f,O,b,rfl,hO,hb,sub,⟨D,ts,hd⟩,hw,rfl⟩
      have k := Finite.step step (hL (f b) (step.supports hi ts).1 (by
        intro q hq
        rw [← Tree.node_sub a κ b, ← Tree.node_sub a f b]
        exact ht _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q,hq,rfl⟩))))
      cases o with
      | none => exact k
      | some z => simpa only [Option.map_some, hr z (forget tail)] using k

open OmegaCompletePartialOrder

include he hi hp in
theorem mono (h : Finite M P c w n o) {t : Tree S.R X} {D : Finset 𝔸}
    (ht : Supports (↑D : Set 𝔸) t) (le : c ≤ t) : Finite M P t w n o := by
  obtain ⟨_,hl⟩ := certificate he hi hp h D
  exact hl t ht (fun p _ => le p)

private theorem captures (C : Chain (Tree S.R X)) (L : List (Path S.R)) :
    ∃ i, ∀ p ∈ L, (ωSup C).val p ≤ (C i).val p := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons p L ih =>
    have head : ∃ j, (ωSup C).val p ≤ (C j).val p := by
      by_cases h : ∃ x, x ∈ (ωSup C).val p
      · obtain ⟨x,hx⟩ := h
        obtain ⟨j,hj⟩ := (Part.mem_ωSup x _).mp hx
        change Part.some x = (C j).val p at hj
        refine ⟨j,?_⟩
        rw [← hj]
        exact fun y hy => Part.mem_some_iff.mpr (Part.mem_unique hy hx)
      · exact ⟨0,fun x hx => (h ⟨x,hx⟩).elim⟩
    obtain ⟨j,hj⟩ := head
    obtain ⟨i,hi⟩ := ih
    refine ⟨max i j, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hj.trans (C.monotone (le_max_right i j) q)
    · exact (hi q hq).trans (C.monotone (le_max_left i j) q)

include he hi hp in
theorem chain {C : Chain (Tree S.R X)} {D : Finset 𝔸}
    (hs : ∀ i, Supports (↑D : Set 𝔸) (C i)) (h : Finite M P (ωSup C) w n o) :
    ∃ i, Finite M P (C i) w n o := by
  obtain ⟨L,hl⟩ := certificate he hi hp h D
  obtain ⟨i,hp⟩ := captures C L
  exact ⟨i,hl _ (hs i) hp⟩

end SSA.ExecutionComparison.Approximation.Proofs
