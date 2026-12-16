module

public import Silmaril.SSA.PoolTraces.History.Defs
import Silmaril.SSA.PoolTraces.Thms

/-! Exact finite traces for Neel Krishnaswami's *ssa-v2*, concurrent model §5.10.
An event retains both endpoints and the names made by the environment. -/


namespace SSA.Pool.PoolTraces.History.Proofs

universe u

open SSA Nom SepAlg SSA.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {E : Env 𝔸 W Fml X}
  [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸}

private structure Log (E : Env 𝔸 W Fml X) where
  now : E.Q
  seen : List (Event E)

private def rename (π : FinPerm 𝔸) (e : Event E) : Event E :=
  ⟨π • e.src, e.made.map π.toEmbedding, π • e.label, e.mark, π • e.dst⟩

private instance : MulAction (FinPerm 𝔸) (Log E) where
  smul π v := ⟨π • v.now, v.seen.map (rename π)⟩
  one_smul v := by
    have h : rename (E := E) 1 = id := by
      funext e
      simp only [rename, one_smul, id_eq]
      rw [FinPerm.map_eq_of_fixes (fun _ _ => rfl)]
    change Log.mk (1 • v.now) (v.seen.map (rename 1)) = v
    rw [one_smul, h, List.map_id]
  mul_smul π ρ v := by
    have h : rename (E := E) (π * ρ) = rename π ∘ rename ρ := by
      funext e
      simp only [rename, Function.comp_apply, mul_smul, Finset.map_map]
      rfl
    change Log.mk ((π * ρ) • v.now) (v.seen.map (rename (π * ρ))) =
      Log.mk (π • ρ • v.now) ((v.seen.map (rename ρ)).map (rename π))
    rw [mul_smul, List.map_map, h]

/-- Keep past moves. No future names are in the state of this observer. -/
private def recorder (E : Env 𝔸 W Fml X) : Env 𝔸 W Fml X where
  Q := Log E
  part v := E.part v.now
  move v B N l b v' := E.move v.now B N l b v'.now ∧
    v'.seen = v.seen ++ [⟨v.now, B, l, b, v'.now⟩]

private instance : MulAction (FinPerm 𝔸) (recorder E).Q :=
  inferInstanceAs (MulAction (FinPerm 𝔸) (Log E))

private theorem namedLog (hn : E.Named D) : (recorder E).Named D where
  part π hπ v := hn.part π hπ v.now
  move π hπ v B N l b v' h := by
    refine ⟨hn.move π hπ _ _ _ _ _ _ h.1, ?_⟩
    change v'.seen.map (rename π) = _
    rw [h.2, List.map_append]
    rfl
  known _ _ _ _ _ _ h := hn.known _ _ _ _ _ _ h.1
  fresh _ _ _ _ _ _ h := hn.fresh _ _ _ _ _ _ h.1
  made s v B N l b v' hd hv h := by
    have hq : Supports (↑s : Set 𝔸) v.now := fun π hp => congrArg Log.now (hv π hp)
    obtain ⟨hnew, hl⟩ := hn.made _ _ _ _ _ _ _ hd hq h.1
    refine ⟨fun π hp => ?_, hl⟩
    have hs : s ⊆ s ∪ B ∪ l.given := Finset.subset_union_left.trans Finset.subset_union_left
    have hB : B ⊆ s ∪ B ∪ l.given := Finset.subset_union_right.trans Finset.subset_union_left
    have hold := hv π (fun a ha => hp a (hs ha))
    have hw : v.seen.map (rename π) = v.seen := congrArg Log.seen hold
    have hq' : π • v.now = v.now := congrArg Log.now hold
    change Log.mk (π • v'.now) (v'.seen.map (rename π)) = Log.mk v'.now v'.seen
    rw [h.2, List.map_append, hw, List.map_singleton]
    simp only [rename, hq', FinPerm.map_eq_of_fixes (fun a ha => hp a (hB ha)), hl π hp, hnew π hp]

private abbrev St (S : ActSig.{u}) (E : Env 𝔸 W Fml X) := Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q

private def keep (s : St S E) (w : List (Event E)) : St S (recorder E) :=
  (s.1, s.2.1, ⟨s.2.2, w⟩)

private def drop (s : St S (recorder E)) : St S E := (s.1, s.2.1, s.2.2.now)

variable {s t : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {w : List (Event E)}

section
variable {u v : St S (recorder E)}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] [MulAction (FinPerm 𝔸) E.Q]

private theorem loggedStep (hs : (sys M sem E).step s t) (w : List (Event E)) :
    (sys M sem (recorder E)).step (keep s w) (keep t w) := by
  cases hs with
  | mk hf hs hd => exact .mk hf hs hd

private theorem eraseStep (hs : (sys M sem (recorder E)).step u v) :
    (sys M sem E).step (drop u) (drop v) := by
  cases hs with
  | mk hf hs hd => exact .mk hf hs hd

private theorem logged (hr : Along M sem E w s t) :
    (sys M sem (recorder E)).Reach (keep s []) (keep t w) := by
  induction hr with
  | refl => exact .refl _
  | step _ hs ih => exact ih.trans (.step (loggedStep hs _))
  | move e _ hm ih =>
    cases hm with
    | mk hf he hv hf' hd =>
      exact ih.trans (.move (b := e.mark) (.mk hf ⟨he.1, congrArg (fun z => _ ++ [z]) he.2⟩ hv hf' hd))

private theorem unlogged (hr : (sys M sem (recorder E)).Reach u v) (he : u.2.2.seen = []) :
    Along M sem E v.2.2.seen (drop u) (drop v) := by
  induction hr with
  | refl => rw [he]; exact .refl _
  | tail _ ht ih =>
    rcases ht with hs | ⟨b, hm⟩
    · have hh := eraseStep hs
      cases hs
      exact .step ih hh
    cases hm with
    | @mk D σ τ q q' B N l z hf he hv hf' hd =>
      change Along M sem E q'.seen _ _
      rw [he.2]
      exact .move _ ih (.mk hf ⟨he.1, rfl⟩ hv hf' hd)

private theorem dive : (sys M sem (recorder E)).Div (keep s w) ↔ (sys M sem E).Div s :=
  ⟨Sys.div_of (R := fun u v => drop u = v)
    (fun _ _ _ h hs => h ▸ ⟨_, eraseStep hs, rfl⟩) (fun _ _ h hb => h ▸ hb) rfl,
   Sys.div_of (R := fun u v => keep u w = v)
    (fun _ _ _ h hs => h ▸ ⟨_, loggedStep hs w, rfl⟩) (fun _ _ h hb => h ▸ hb) rfl⟩

end

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] [MulAction (FinPerm 𝔸) E.Q] in
public theorem reach_iff : (sys M sem E).Reach s t ↔ ∃ w, Along M sem E w s t := by
  constructor
  · intro hr
    induction hr with
    | refl => exact ⟨[], .refl _⟩
    | tail _ ht ih =>
      obtain ⟨w, hw⟩ := ih
      rcases ht with hs | ⟨b, hm⟩
      · exact ⟨_, .step hw hs⟩
      cases hm with
      | @mk D σ τ q q' B N l z hf he hv hf' hd =>
        exact ⟨_, .move ⟨q, B, l, b, q'⟩ hw (.mk hf ⟨he, rfl⟩ hv hf' hd)⟩
  · rintro ⟨w, hw⟩
    induction hw with
    | refl => exact .refl _
    | step _ hs ih => exact ih.trans (.step hs)
    | move e _ hm ih =>
      cases hm with
      | mk hf he hv hf' hd => exact ih.trans (.move (b := e.mark) (.mk hf he.1 hv hf' hd))

variable {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml}


omit [∀ k, Nominal 𝔸 (S.Arg k)] in
public theorem shows_iff : ShowsLeS M sem Sp D c c' p ↔ Shows M sem Sp D c c' p := by
  constructor
  · intro h E _ A q t T o hs hk ho hf
    have start : Start (recorder E) A T t p o ⟨q, []⟩ :=
      ⟨namedLog hk.env, hk.id, hk.tbl, hk.part, hk.tok,
        fun π hp => congrArg (fun q => Log.mk q []) (hk.state π hp)⟩
    refine ⟨⟨?_, ?_, ?_⟩, (PoolTraces.shows_iff.1 h E A q t T o hs hk ho hf).infs⟩
    · intro w D' σ' q' hr he
      obtain ⟨_, D'', hr'⟩ := h.ends _ A _ t T o hs start ho hf σ' ⟨q', w⟩ ⟨he, D', logged hr⟩
      exact ⟨D'', unlogged hr' rfl⟩
    · intro w D' σ' q' hr
      obtain ⟨D'', τ, hr'⟩ := h.covers _ A _ t T o hs start ho hf ⟨q', w⟩ ⟨D', σ', logged hr⟩
      exact ⟨D'', τ, unlogged hr' rfl⟩
    · intro w D' σ' q' hr hv
      obtain ⟨D'', τ, hr', hv'⟩ := h.divAt _ A _ t T o hs start ho hf ⟨q', w⟩
        ⟨D', σ', logged hr, (dive (w := w)).2 hv⟩
      exact ⟨D'', τ, unlogged hr' rfl, (dive (w := w)).1 hv'⟩
  · intro h
    constructor
    · rintro E _ A q t T o hs hk ho hf σ' q' ⟨he, D', hr⟩
      obtain ⟨w, hw⟩ := reach_iff.1 hr
      obtain ⟨D'', hw'⟩ := (h E A q t T o hs hk ho hf).1.ends _ _ _ _ hw he
      exact ⟨he, D'', reach_iff.2 ⟨w, hw'⟩⟩
    · rintro E _ A q t T o hs hk ho hf q' ⟨D', σ', hr⟩
      obtain ⟨w, hw⟩ := reach_iff.1 hr
      obtain ⟨D'', τ, hw'⟩ := (h E A q t T o hs hk ho hf).1.covers _ _ _ _ hw
      exact ⟨D'', τ, reach_iff.2 ⟨w, hw'⟩⟩
    · rintro E _ A q t T o hs hk ho hf q' ⟨D', σ', hr, hv⟩
      obtain ⟨w, hw⟩ := reach_iff.1 hr
      obtain ⟨D'', τ, hw', hv'⟩ := (h E A q t T o hs hk ho hf).1.divAt _ _ _ _ hw hv
      exact ⟨D'', τ, reach_iff.2 ⟨w, hw'⟩, hv'⟩
    · intro E _ A q t T o hs hk ho hf hi
      obtain ⟨w, f, hiw⟩ := (PoolTraces.infs_iff hk.env).1 hi
      exact (PoolTraces.infs_iff hk.env).2 ⟨w, f, (h E A q t T o hs hk ho hf).2 w f hiw⟩

end SSA.Pool.PoolTraces.History.Proofs
