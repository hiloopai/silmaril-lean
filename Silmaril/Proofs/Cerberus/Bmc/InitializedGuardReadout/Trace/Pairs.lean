module

public import Silmaril.Cerberus.Bmc.InitializedGuardReadout.Trace.Defs
public import Silmaril.Cerberus.Bmc.DirectScalarCandidate.Defs

@[expose] public section

namespace Silmaril.Proofs.Cerberus.Bmc.InitializedGuardReadout.Trace

open Silmaril.Cerberus Core Core.Dynamics
open Bmc Bmc.CoreAdapter Bmc.CoreVariadic Bmc.InitializedGuardReadout
open Bmc.DirectScalarCandidate (sequenceSites armSequenceSites SeqSite)

variable {a : Type} {file : Program} {fuel : Nat} {results : ReadCells}

private def ChildZone (p : Path) (i : Nat) (q : Path) : Prop := ∃ j, i ≤ j ∧ List.IsPrefix (child p j) q

private theorem parent {p q : Path} {i : Nat} (h : (child p i).IsPrefix q) : p.IsPrefix q :=
  (List.prefix_append p [i]).trans h

private theorem separate {p q : Path} {i j : Nat} (h : (child p i).IsPrefix q) (h' : (child p j).IsPrefix q) : i = j := by
  obtain ⟨xs, hx⟩ := h
  obtain ⟨ys, hy⟩ := h'
  have he : i = j ∧ xs = ys := by simpa [child, List.append_assoc] using hx.trans hy.symm
  exact he.1

mutual
private theorem site_zone (p : Path) (e : E Codec.wireModel a) (s : SeqSite Codec.wireModel a)
    (hs : s ∈ sequenceSites p e) : p.IsPrefix s.1 := by
  cases e with
  | mk ann node =>
    cases node <;> simp only [sequenceSites, List.mem_cons, List.mem_append, List.not_mem_nil] at hs
    case wseq pat x y | sseq pat x y =>
      rcases hs with rfl | hx | hy
      · exact ⟨[], List.append_nil _⟩
      · exact parent (site_zone (child p 0) x s hx)
      · exact parent (site_zone (child p 1) y s hy)
    case if_ cond x y =>
      exact hs.elim (fun h => parent (site_zone (child p 0) x s h)) (fun h => parent (site_zone (child p 1) y s h))
    case let_ _ _ x | bound x => exact parent (site_zone (child p 0) x s hs)
    case par xs =>
      obtain ⟨_, _, h⟩ := arm_site_zone p 0 xs s hs
      exact parent h
termination_by sizeOf e

private theorem arm_site_zone (p : Path) (i : Nat) (es : List (E Codec.wireModel a)) (s : SeqSite Codec.wireModel a)
    (hs : s ∈ armSequenceSites p i es) : ChildZone p i s.1 := by
  cases es with
  | nil => simp [armSequenceSites] at hs
  | cons x xs =>
    simp only [armSequenceSites, List.mem_append] at hs
    rcases hs with hs | hs
    · exact ⟨i, Nat.le_refl _, site_zone (child p i) x s hs⟩
    · obtain ⟨j, hj, h⟩ := arm_site_zone p (i + 1) xs s hs
      exact ⟨j, by omega, h⟩
termination_by sizeOf es
end

private theorem static_branch {p : Path} {x y : E Codec.wireModel a}
    (s : SeqSite Codec.wireModel a) (hs : s ∈ sequenceSites (child p 0) x ++ sequenceSites (child p 1) y)
    (b : Bool) (hw : (child p (if b then 0 else 1)).IsPrefix (child s.1 1)) :
    s ∈ sequenceSites (child p (if b then 0 else 1)) (if b then x else y) := by
  rcases List.mem_append.mp hs with hl | hr
  · have h0 := (site_zone _ _ _ hl).trans (List.prefix_append s.1 [1])
    have he := separate hw h0
    cases b <;> simp_all
  · have h1 := (site_zone _ _ _ hr).trans (List.prefix_append s.1 [1])
    have he := separate hw h1
    cases b <;> simp_all

private def Pair (results : ReadCells) (rows : List (Visit a)) (s : SeqSite Codec.wireModel a) (r : Visit a) : Prop :=
  ∃ ann load env,
    s.2.2.1 = .mk ann (.action load) ∧ ((child s.1 0, load), env) ∈ rows ∧
      sequenceEnv results s.1 env s.2.1 = some r.2 ∧ ∃ rann, s.2.2.2 = .mk rann (.action r.1.2)

private theorem Pair.mono {rows more : List (Visit a)} {s : SeqSite Codec.wireModel a} {r : Visit a}
    (h : Pair results rows s r) (hm : ∀ o ∈ rows, o ∈ more) : Pair results more s r := by
  obtain ⟨ann, act, env, he, hl, hr, ha⟩ := h
  exact ⟨ann, act, env, he, hm _ hl, hr, ha⟩

private def Direct (s : SeqSite Codec.wireModel a) : Prop :=
  (∃ ann act, s.2.2.1 = .mk ann (.action act)) ∧ (∃ ann act, s.2.2.2 = .mk ann (.action act))

private def Receipt (results : ReadCells) (rows : List (Visit a)) (sites : List (SeqSite Codec.wireModel a)) : Prop :=
  ∀ s ∈ sites, Direct s → ∀ r ∈ rows, r.1.1 = child s.1 1 → Pair results rows s r

private theorem paired_append {l r : List (Visit a)} {ls rs : List (SeqSite Codec.wireModel a)}
    (hl : Receipt results l ls) (hr : Receipt results r rs)
    (hlr : ∀ s ∈ ls, ∀ o ∈ r, o.1.1 ≠ child s.1 1)
    (hrl : ∀ s ∈ rs, ∀ o ∈ l, o.1.1 ≠ child s.1 1) : Receipt results (l ++ r) (ls ++ rs) := by
  intro s hs hd o ho he
  rcases List.mem_append.mp hs with hs | hs <;> rcases List.mem_append.mp ho with ho | ho
  · exact (hl s hs hd o ho he).mono (fun _ => List.mem_append_left _)
  · exact (hlr s hs o ho he).elim
  · exact (hrl s hs o ho he).elim
  · exact (hr s hs hd o ho he).mono (fun _ => List.mem_append_right _)

private theorem distinct_children {p : Path} {i j : Nat} {x : E Codec.wireModel a}
    (hne : i ≠ j) (s : SeqSite Codec.wireModel a) (hs : s ∈ sequenceSites (child p i) x)
    (row : Visit a) (hr : (child p j).IsPrefix row.1.1) (he : row.1.1 = child s.1 1) : False := by
  have h' : (child p j).IsPrefix (child s.1 1) := by rw [← he]; exact hr
  exact hne (separate ((site_zone _ _ _ hs).trans (List.prefix_append s.1 [1])) h')

private theorem seq_receipt {env body : Env} {p : Path} {pat : Pattern Sym} {x y : E Codec.wireModel a}
    {l r : List (Visit a)} (hm : sequenceEnv results p env pat = some body)
    (hx : Trace file fuel results env (child p 0) x l) (hy : Trace file fuel results body (child p 1) y r)
    (hl : ∀ o ∈ l, (child p 0).IsPrefix o.1.1) (hr : ∀ o ∈ r, (child p 1).IsPrefix o.1.1)
    (hpl : Receipt results l (sequenceSites (child p 0) x)) (hpr : Receipt results r (sequenceSites (child p 1) y)) :
    Receipt results (l ++ r) ((p, pat, x, y) :: (sequenceSites (child p 0) x ++ sequenceSites (child p 1) y)) := by
  intro s hs hd o ho he
  rcases List.mem_cons.mp hs with rfl | hs
  · obtain ⟨⟨lann, la, rfl⟩, ⟨rann, ra, rfl⟩⟩ := hd
    cases hx
    cases hy
    rcases List.mem_append.mp ho with ho | ho
    · cases List.mem_singleton.mp ho
      simp [child] at he
    · cases List.mem_singleton.mp ho
      exact ⟨lann, la, env, rfl, List.mem_cons_self, hm, rann, rfl⟩
  · exact paired_append hpl hpr (fun s hs o ho => distinct_children (by decide) s hs o (hr _ ho))
      (fun s hs o ho => distinct_children (by decide) s hs o (hl _ ho)) s hs hd o ho he

private theorem receipts {env : Env} {p : Path} {e : E Codec.wireModel a} {rows : List (Visit a)}
    (h : Trace file fuel results env p e rows) :
    (∀ o ∈ rows, p.IsPrefix o.1.1) ∧ Receipt results rows (sequenceSites p e) := by
  refine CollectsWith.rec
    (motive_1 := fun _ p e rs _ => (∀ o ∈ rs, p.IsPrefix o.1.1) ∧ Receipt results rs (sequenceSites p e))
    (motive_2 := fun _ p i es rs _ => (∀ o ∈ rs, ChildZone p i o.1.1) ∧ Receipt results rs (armSequenceSites p i es))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intros; simp [Receipt, sequenceSites]
  · intro env p ann act
    refine ⟨?_, by simp [Receipt, sequenceSites]⟩
    intro o ho
    cases List.mem_singleton.mp ho
    exact ⟨[], List.append_nil _⟩
  · intro env p ann cond x y b rs _ _ ih
    refine ⟨fun o ho => parent (ih.1 o ho), ?_⟩
    simp only [sequenceSites]
    exact fun s hs hd o ho he => ih.2 s (static_branch s hs b (by rw [← he]; exact ih.1 o ho)) hd o ho he
  · intro env p ann pann s rhs x b bs rs _ _ _ ih
    exact ⟨fun o ho => parent (ih.1 o ho), by simpa only [sequenceSites] using ih.2⟩
  · intro env body p ann pat x y l r hm hx hy hl hr
    refine ⟨?_, by simpa only [sequenceSites] using seq_receipt hm hx hy hl.1 hr.1 hl.2 hr.2⟩
    exact fun o ho => (List.mem_append.mp ho).elim (fun h => parent (hl.1 o h)) (fun h => parent (hr.1 o h))
  · intro env body p ann pat x y l r hm hx hy hl hr
    refine ⟨?_, by simpa only [sequenceSites] using seq_receipt hm hx hy hl.1 hr.1 hl.2 hr.2⟩
    exact fun o ho => (List.mem_append.mp ho).elim (fun h => parent (hl.1 o h)) (fun h => parent (hr.1 o h))
  · intro env p ann x rs _ ih
    exact ⟨fun o ho => parent (ih.1 o ho), by simpa only [sequenceSites] using ih.2⟩
  · intro env p ann es rs _ ih
    exact ⟨fun o ho => let ⟨_, _, h⟩ := ih.1 o ho; parent h, by simpa only [sequenceSites] using ih.2⟩
  · intros; simp [Receipt, armSequenceSites]
  · intro env p i x es l r _ _ hl hr
    refine ⟨?_, ?_⟩
    · intro o ho
      rcases List.mem_append.mp ho with ho | ho
      · exact ⟨i, Nat.le_refl _, hl.1 o ho⟩
      · obtain ⟨j, hj, h⟩ := hr.1 o ho
        exact ⟨j, by omega, h⟩
    · simp only [armSequenceSites]
      apply paired_append hl.2 hr.2
      · intro s hs o ho he
        obtain ⟨j, hj, hp⟩ := hr.1 o ho
        exact distinct_children (by omega) s hs o hp he
      · intro s hs o ho he
        obtain ⟨j, hj, hp⟩ := arm_site_zone _ _ _ _ hs
        have hi : (child p i).IsPrefix (child s.1 1) := by rw [← he]; exact hl.1 o ho
        have heq := separate (hp.trans (List.prefix_append s.1 [1])) hi
        omega

theorem direct_pair {env : Env} {p q : Path} {e : E Codec.wireModel a} {rows : List (Visit a)}
    (h : Trace file fuel results env p e rows) {pat : Pattern Sym} {lann rann : List Annot}
    {load store : PolarizedAction Codec.wireModel a BaseType Sym}
    (hs : (q, pat, .mk lann (.action load), .mk rann (.action store)) ∈ sequenceSites p e)
    (right : Visit a) (hr : right ∈ rows) (he : right.1.1 = child q 1) :
    right.1.2 = store ∧ ∃ before, ((child q 0, load), before) ∈ rows ∧
      sequenceEnv results q before pat = some right.2 := by
  obtain ⟨_, _, env', hlact, hl, hr, _, hract⟩ := (receipts h).2 _ hs ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩ right hr he
  cases hlact
  cases hract
  exact ⟨rfl, env', hl, hr⟩

end Silmaril.Proofs.Cerberus.Bmc.InitializedGuardReadout.Trace
