module

public import Silmaril.SSA.LoopConversion.Defs

/-! Project the local steps and replay all observer moves beside the entry part. -/

public section
universe u
namespace SSA.LoopConversion.Proofs

open Nom SepAlg Machine

variable {A W X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} [Nominal A X] (hw : NomSepAlg.W1 A W)
  {c d : Tree S.R X} {h v : W} {E : Env A W} {q r : E.Q} {B D N : Finset A} {x : X}

include hw in
theorem localInv : M.LocalInv (Confined (X := X) M) :=
  localInv_acts hw (fun _ ha => ha.localAct)

private theorem preserves (hc : Confined M c h) (s : M.Step c h B d v) :
    B = ∅ ∧ ∀ g, (∃ w, Join v g w) → ∃ w, Join h g w := by
  obtain ⟨_, _, _, _, rfl, so, sb, bn, _⟩ := s
  exact hc.1.node.1.preserves so sb bn

include hw

private theorem strip {g w w' : W} (hc : Confined M c h) (j : Join h g w)
    (s : M.Step c w B d w') (j' : Join v g w') :
    Confined M d v ∧ M.Step c h B d v := by
  obtain ⟨z, jz, hd⟩ := (localInv hw).frame hc j s
  have eq := join_cancel jz j'
  subst z
  obtain ⟨z, jz, step⟩ := (localInv hw).move hc j s j' (join_emp h)
    (by rw [NomSepAlg.supp_emp]; exact Finset.disjoint_empty_right _)
  rw [join_func jz (join_emp v)] at step
  exact ⟨hd, step⟩

private theorem projectFrom (t : M.ARuns E D c h q B N d v r) (hc : Confined M c h) :
    ∀ z : W, supp z ⊆ D → (∀ g, (∃ w, Join h g w) → ∃ w, Join z g w) →
      B = ∅ ∧ Confined M d v ∧ M.Reaches c h d v ∧ E.Moves z D q N r ∧
        ∀ g, (∃ w, Join v g w) → ∃ w, Join z g w := by
  induction t with
  | refl => exact fun _ _ room => ⟨rfl, hc, .refl _ _, .refl _ _, room⟩
  | step j s j' _ _ ih =>
    intro z hz room
    obtain ⟨hc', st⟩ := strip hw hc j s j'
    obtain ⟨rfl, sub⟩ := preserves hc st
    simp only [Finset.union_empty, Finset.empty_union] at ih ⊢
    obtain ⟨b, tail, path, moves, room'⟩ := ih hc' z hz (fun g f => room g (sub g f))
    exact ⟨b, tail, .step st path, moves, room'⟩
  | move m j hd _ _ ih =>
    intro z hz room
    obtain ⟨w, jw⟩ := room _ ⟨_, j⟩
    obtain ⟨b, tail, path, moves, room'⟩ := ih hc z (hz.trans Finset.subset_union_left) room
    exact ⟨b, tail, path, .move m jw hd (hd.mono_right hz) moves, room'⟩

theorem project (t : M.ARuns E D c h q B N d v r) (hc : Confined M c h)
    (known : supp h ⊆ D) :
    B = ∅ ∧ Confined M d v ∧ M.Reaches c h d v ∧ E.Moves h D q N r ∧
      ∀ g, (∃ w, Join v g w) → ∃ w, Join h g w :=
  projectFrom hw t hc h known (fun _ => id)

private theorem solo (t : M.AExits E D c h q B N x v r) (hc : Confined M c h) :
    M.Exits c h B x v := by
  induction t with
  | ret => exact .ret _ _
  | step j s j' _ _ ih =>
    obtain ⟨hc', st⟩ := strip hw hc j s j'
    exact .step st (ih hc')
  | move _ _ _ _ _ ih => exact ih hc

private theorem replay (t : M.Exits c h B x v) (hc : Confined M c h) (hf : E.Fits h q) :
    M.AExits E D c h q B ∅ x v q := by
  induction t generalizing D with
  | ret => exact .ret _ _ _ _
  | step st _ ih =>
    obtain ⟨rfl, _⟩ := preserves hc st
    obtain ⟨w, j⟩ := hf
    obtain ⟨w', j', s⟩ := (localInv hw).move hc (join_emp _) st (join_emp _) j
      (Finset.disjoint_empty_left _)
    exact .step j s j' (Finset.disjoint_empty_left _) (ih (strip hw hc j s j').1 ⟨w', j'⟩)

theorem exits (hc : Confined M c h) (known : supp h ⊆ D) (hf : E.Fits h q) :
    M.AExits E D c h q B N x v r ↔ E.Moves h D q N r ∧ M.Exits c h B x v := by
  constructor
  · intro t
    exact ⟨(project hw t.runs hc known).2.2.2.1, solo hw t hc⟩
  · rintro ⟨m, t⟩
    simpa only [Finset.union_empty] using m.exits (replay hw t hc (m.fits hf))

theorem covers (hc : Confined M c h) (known : supp h ⊆ D) :
    M.ACovers E D c h q r ↔ ∃ N, E.Moves h D q N r := by
  constructor
  · intro obs
    obtain ⟨_, _, _, _, t⟩ := aCovers_iff.mp obs
    exact ⟨_, (project hw t hc known).2.2.2.1⟩
  · rintro ⟨_, m⟩
    exact (m.runs c).covers

theorem infs (hc : Confined M c h) (known : supp h ⊆ D) :
    M.AInfs E D c h q ↔ E.Inf h D q := by
  refine ⟨fun hi => ?_, Env.Inf.ainfs c⟩
  let I (K : Finset A) (r : E.Q) := supp h ⊆ K ∧
    ∃ (e : Tree S.R X) (v : W), Confined M e v ∧ M.AInfs E K e v r ∧
      ∀ g, (∃ w, Join v g w) → ∃ w, Join h g w
  refine ⟨I, ⟨known, c, h, hc, hi, fun _ => id⟩, ?_⟩
  rintro K z ⟨hk, e, v, he, inf, room⟩
  obtain ⟨B, N, d, v', q₁, N₀, q₂, w, t, mark, j, hd, _, tail⟩ := inf.unfold
  obtain ⟨rfl, he', _, moves, room'⟩ := projectFrom hw t he h hk room
  obtain ⟨w', j'⟩ := room' _ ⟨w, j⟩
  rw [Finset.union_empty] at hd tail
  have hk' : supp h ⊆ K ∪ N := hk.trans Finset.subset_union_left
  exact ⟨N, q₁, N₀, q₂, w', moves, mark, j', hd, hd.mono_right hk',
    hk'.trans Finset.subset_union_left, d, v', he', tail, room'⟩

private theorem diverges (hc : Confined M c h) (hd : M.ADiv E D c h q) :
    M.Diverges c h := by
  let I (e : Tree S.R X) (v : W) := Confined M e v ∧ ∃ K, M.ADiv E K e v q
  refine ⟨I, ⟨hc, D, hd⟩, ?_⟩
  rintro e v ⟨he, K, div⟩
  rcases div.unfold with bot | ⟨w, B, e', w', v', j, s, j', _, tail⟩
  · exact .inl bot
  · obtain ⟨he', st⟩ := strip hw he j s j'
    exact .inr ⟨B, e', v', st, he', _, tail⟩

private theorem div_in_frame (hc : Confined M c h) (hd : M.Diverges c h) (hf : E.Fits h q) :
    M.ADiv E D c h q := by
  refine ADiv.coind (fun _ e v r => Confined M e v ∧ M.Diverges e v ∧ E.Fits v r)
    ⟨hc, hd, hf⟩ ?_
  rintro K e v r ⟨he, div, w, j⟩
  rcases div.unfold with bot | ⟨B, e', v', s, tail⟩
  · exact .inl bot
  · obtain ⟨rfl, _⟩ := preserves he s
    obtain ⟨w', j', st⟩ := (localInv hw).move he (join_emp v) s (join_emp v') j
      (Finset.disjoint_empty_left _)
    exact .inr ⟨w, ∅, e', w', v', j, st, j', Finset.disjoint_empty_left _,
      (strip hw he j st j').1, tail, w', j'⟩

omit hw in
private theorem prefix_div (t : M.Reaches c h d v) (hd : M.Diverges d v) :
    M.Diverges c h := by
  induction t with
  | refl => exact hd
  | step s _ ih => exact .step s (ih hd)

theorem divAt (hc : Confined M c h) (known : supp h ⊆ D) (hf : E.Fits h q) :
    M.ADivAt E D c h q r ↔ (∃ N, E.Moves h D q N r) ∧ M.Diverges c h := by
  constructor
  · intro obs
    obtain ⟨_, N, _, _, t, hd⟩ := aDivAt_iff.mp obs
    obtain ⟨_, he, path, moves, _⟩ := project hw t hc known
    exact ⟨⟨N, moves⟩, prefix_div path (diverges hw he hd)⟩
  · rintro ⟨⟨_, m⟩, hd⟩
    exact (m.runs c).divAt (div_in_frame hw hc hd (m.fits hf))

end SSA.LoopConversion.Proofs
