module

public import Silmaril.SSA.SignatureRestriction.Segment.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PsiAgree.Thms
import all Silmaril.Proofs.SSA.SignatureRestriction.Segment

/-! Transport the three standard segment predicates of Neel Krishnaswami. -/

public section

namespace SSA.SignatureRestriction.Proofs

open Nom SepAlg Machine
open scoped ProdAlg

universe u

variable {𝔸 W F X : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 F] [Nominal 𝔸 X] {S U : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (U.Arg k)] [∀ k, Nominal 𝔸 (U.Ret k)]
  {f : ActSig.Hom 𝔸 S U} (hf : f.RetBij)
  {M : Machine 𝔸 U W} {D B N : Finset 𝔸} {w w' : W}

section Runs

variable {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {q q' : E.Q}

variable {Y : Type u} [Nominal 𝔸 Y] {L : Machine 𝔸 S W}
  {R : Finset 𝔸 → Tree S.R X → Tree U.R Y → Prop} {Z : X → Y → Prop}
  {c c' : Tree S.R X} {d : Tree U.R Y} (hI : L.NoInvent) (hW : NomSepAlg.W1 𝔸 W)

private theorem trivKnown (hc : Supports (↑D : Set 𝔸) c) (hw : supp w ⊆ D) :
    AKnown (Env.triv 𝔸 W) D c w PUnit.unit :=
  ⟨Env.triv_named _, hc, hw, Env.triv_supports _ _⟩

include hI hW

private theorem liftRuns (g : Lift L M R Z) (h : L.ARuns E D c w q B N c' w' q')
    (k : AKnown E D c w q) (hd : R D c d) :
    ∃ d', M.ARuns E D d w q B N d' w' q' ∧ R (D ∪ B ∪ N) c' d' := by
  induction h generalizing d with
  | refl => exact ⟨d, .refl _ _ _ _, by simpa only [Finset.union_empty] using hd⟩
  | step hj hs hj' hb _ ih =>
    obtain ⟨_, hs', hr⟩ := g.go hd (by
      rw [hW _ _ _ hj]
      exact Finset.union_subset k.part (k.env.supp_frame k.state)) hb hs
    obtain ⟨d', he, hz⟩ := ih (k.step hI hW hj hs hj') hr
    exact ⟨d', .step hj hs' hj' hb he, by simpa only [Finset.union_assoc] using hz⟩
  | move hm hj hn hw _ ih =>
    obtain ⟨d', he, hz⟩ := ih (k.move hm) (g.more Finset.subset_union_left hd)
    exact ⟨d', .move hm hj hn hw he, by
      simpa only [Finset.union_assoc, Finset.union_left_comm, Finset.union_comm] using hz⟩

private theorem liftEnds (g : Lift L M R Z) (k : AKnown E D c w q) (hd : R D c d)
    (h : L.AEnds E D c w q q') : M.AEnds E D d w q q' := by
  rcases h with ⟨B, N, x, v, he⟩ | ⟨B, N, c', v, hr, hv⟩
  · obtain ⟨y, hy, _⟩ := liftExits hI hW g he k hd
    exact .inl ⟨B, N, y, v, hy⟩
  · obtain ⟨d', he, hz⟩ := liftRuns hI hW g hr k hd
    exact .inr ⟨B, N, d', v, he, (liftSim (E := E.still) hI hW g).div
      (v := (_, d', v, q')) ⟨rfl, rfl, (hr.known hI hW k).still, hz⟩ hv⟩

private theorem liftDiverges (hE : L.Equivariant) (g : Lift L M R Z)
    (hc : Supports (↑D : Set 𝔸) c) (hw : supp w ⊆ D) (hd : R D c d)
    (hv : L.Diverges c w) : M.Diverges d w := by
  have ha := DivD.along_triv (hv.divD hE hI hc D)
  have hb : M.ADiv (Env.triv 𝔸 W) D d w PUnit.unit :=
    (liftSim (E := Env.triv 𝔸 W) hI hW g).div (v := (D, d, w, PUnit.unit))
      ⟨rfl, rfl, trivKnown hc hw, hd⟩ ha
  exact hb.diverges_triv

private theorem liftClosed (hE : L.Equivariant) (g : Lift L M R Z)
    (hc : Supports (↑D : Set 𝔸) c) (hw : supp w ⊆ D) (hd : R D c d)
    {o : Res 𝔸 (X × W)} (h : L.ExitsTo c w o) :
    ∃ B x y v, M.Exits d w B y v ∧ Z x y ∧ o = Res.mk B (x, v) := by
  obtain ⟨_, _, _, he, rfl⟩ := h
  obtain ⟨B, x, v, ha, heq⟩ := he.avoiding hE D
  obtain ⟨y, he', hxy⟩ := liftExits hI hW g ha.along_triv (trivKnown hc hw) hd
  exact ⟨B, x, y, v, he'.exits_triv.1, hxy, heq⟩

end Runs

variable {t : Tree (thrSigF 𝔸 F S).R X} (hE : M.Equivariant) (hI : M.NoInvent)
  (hW : NomSepAlg.W1 𝔸 W)

local notation "Src" => Tree.End 𝔸 F S X
local notation "Dst" => Tree.End 𝔸 F U X
local notation "im" => Tree.relabel f hf
local notation "L" => M.restrict f

omit [Infinite 𝔸] in
private theorem end_smul (π : FinPerm 𝔸) (z : Src) :
    segmentEnd hf (π • z) = π • segmentEnd hf z := by
  cases z with
  | inl _ => rfl
  | inr v => exact congrArg Sum.inr (Subtype.ext (Tree.smul_relabel (hf := hf) π v.1).symm)

include hE hI hW

private theorem faultBack (ht : Supports (↑D : Set 𝔸) t) (hw : supp w ⊆ D)
    (bad : M.Faults (Tree.cut (im t)) w) : (L).Faults (Tree.cut t) w := by
  obtain ⟨_, _, _, a, κ, hr, rfl, he⟩ := bad.runs_triv hE D PUnit.unit
  obtain ⟨c, hc, rel⟩ := liftRuns hI hW (cuts_back hf hI) hr
    (trivKnown (Tree.supports_cut (Tree.relabel_supports ht)) hw) ⟨t, ht, rfl, rfl⟩
  rcases forms hf rel with ⟨_, eq⟩ | ⟨_, _, eq⟩ | ⟨b, k, _, eq, e, _⟩
  · exact (Tree.bot_ne_node _ _ eq.symm).elim
  · exact (Tree.ret_ne_node _ _ _ eq.symm).elim
  · rw [Tree.node_act_inj e] at he
    exact ⟨_, _, b, k, hc.reaches_triv, eq, (M.restrict_step_eq_none f _ _).mpr he⟩

/-- Nonblocking beside every named environment. The reverse simulation reaches
the very same observer state. The forward one transfers its completion. -/
theorem psiNb (ht : Supports (↑D : Set 𝔸) t) (h : (L).psiNb Src D (Tree.cut t) w) :
    M.psiNb Dst D (Tree.cut (im t)) w := by
  intro g v hj
  obtain ⟨no, nb⟩ := h g v hj
  refine ⟨mt (faultBack hf hE hI hW (ht.mono Finset.subset_union_left)
    (Finset.subset_union_right (s₁ := D))) no, ?_⟩
  intro E _ A q q' ha hn hs fit B N c' w' hr
  have hc := ht.mono (Finset.subset_union_left.trans ha)
  have hw := Finset.subset_union_right.trans ha
  obtain ⟨_, path, _⟩ := liftRuns hI hW (cuts_back hf hI) hr
    ⟨hn, Tree.supports_cut (Tree.relabel_supports hc), hw, hs⟩ ⟨t, hc, rfl, rfl⟩
  exact liftEnds (restrict_noInvent hI f) hW (cuts_lift hf hI)
    ⟨hn, Tree.supports_cut hc, hw, hs⟩ ⟨t, hc, rfl, rfl⟩ (nb E A q q' ha hn hs fit _ _ _ _ path)

/-- Equality of bound outcomes is preserved by the equivariant map of ends.
The map need not be injective on the suspended continuations. -/
theorem psiDet (ht : Supports (↑D : Set 𝔸) t) (h : (L).psiDet Src D (Tree.cut t) w) :
    M.psiDet Dst D (Tree.cut (im t)) w := by
  intro p hp g v hj
  obtain ⟨no, hh⟩ := h p hp g v hj
  let A := D ∪ supp v
  have hw : supp v ⊆ A := Finset.subset_union_right
  have hs : Supports (↑A : Set 𝔸) t := ht.mono Finset.subset_union_left
  have hc := Tree.supports_cut hs
  have hd := Tree.supports_cut (Tree.relabel_supports (hf := hf) hs)
  have r : Cuts hf A (Tree.cut t) (Tree.cut (im t)) := ⟨t, hs, rfl, rfl⟩
  have fw := cuts_lift (F := F) (X := X) hf hI
  have bk := cuts_back (F := F) (X := X) hf hI
  have ei := restrict_equivariant hE f
  have ii := restrict_noInvent hI f
  refine ⟨mt (faultBack hf hE hI hW hs hw) no, ?_⟩
  rcases hh with ⟨div, never⟩ | ⟨o, ex, nd, only⟩
  · refine .inl ⟨liftDiverges ii hW ei fw hc hw r div, fun _ he => ?_⟩
    obtain ⟨_, _, _, _, he', _⟩ := liftClosed hI hW hE bk hd hw r he
    exact never _ ⟨_, _, _, he', rfl⟩
  · let m : Src × W → Dst × W := fun z => (segmentEnd hf z.1, z.2)
    have hm : ∀ (π : FinPerm 𝔸) z, m (π • z) = π • m z :=
      fun π z => Prod.ext (end_smul hf π z.1) rfl
    refine .inr ⟨Res.map m hm o, ?_, mt (liftDiverges hI hW hE bk hd hw r) nd, ?_⟩
    · obtain ⟨B, x, _, v', he, rfl, rfl⟩ := liftClosed ii hW ei fw hc hw r ex
      exact ⟨B, _, v', he, rfl⟩
    · intro _ he
      obtain ⟨B, _, x, v', he', rfl, rfl⟩ := liftClosed hI hW hE bk hd hw r he
      exact congrArg (Res.map m hm) (only _ ⟨B, x, v', he', rfl⟩)

private theorem agreeCut {t' : Tree (thrSigF 𝔸 F S).R X} (ht : Supports (↑D : Set 𝔸) t)
    (hu : Supports (↑D : Set 𝔸) t') (hw : supp w ⊆ D)
    (h : (L).AgreeNom D (Tree.cut t) (Tree.cut t') w) :
    M.AgreeNom D (Tree.cut (im t)) (Tree.cut (im t')) w := by
  have rel := (agreeNom_iff_relNom (restrict_equivariant hE f) (restrict_noInvent hI f)
    hW (Tree.supports_cut ht) (Tree.supports_cut hu) hw).mp h
  refine (agreeNom_iff_relNom hE hI hW (Tree.supports_cut (Tree.relabel_supports ht))
    (Tree.supports_cut (Tree.relabel_supports hu)) hw).mpr ?_
  exact SignatureRestriction.segment hf hI hW hw ht hu (fun _ _ _ _ h => congrArg _ h) rel

/-- A witness of return must be a possible first-segment end, so even a
suspended thread node is itself the cut of a supported tree. -/
private theorem returnCut {x : Src} (ht : Supports (↑D : Set 𝔸) t) (hw : supp w ⊆ D)
    (h : (L).AgreeNom D (Tree.cut t) (Tree.ret x) w) :
    ∃ u : Tree (thrSigF 𝔸 F S).R X, Supports (↑D : Set 𝔸) u ∧ Tree.cut u = Tree.ret x := by
  have hx := (supp_supports x).mono (h.supp_ret (restrict_noInvent hI f) hW (Tree.supports_cut ht) hw)
  cases x with
  | inl a =>
    exact ⟨Tree.ret a, Tree.supports_ret_iff.mpr (fun π hπ => Sum.inl.inj (hx π hπ)), Tree.cut_ret a⟩
  | inr a =>
    obtain ⟨_, path⟩ := h.exitsAv_ret (restrict_equivariant hE f) D
    obtain ⟨k, v, κ, e⟩ := path.along_triv.cut_end rfl ⟨D, ht⟩ a rfl
    refine ⟨a.1, fromEnd hx, ?_⟩
    rw [e, Tree.cut_thr, ← e]
    exact congrArg Tree.ret (congrArg Sum.inr (Subtype.ext (Tree.fs_val (fromEnd hx))))

/-- Read-only agreement with bottom or a return in every frame. -/
theorem psiRo (ht : Supports (↑D : Set 𝔸) t) (h : (L).psiRo Src D (Tree.cut t) w) :
    M.psiRo Dst D (Tree.cut (im t)) w := by
  intro g v hj
  obtain ⟨no, hh⟩ := h g v hj
  let A := D ∪ supp v
  have hw : supp v ⊆ A := Finset.subset_union_right
  have hs : Supports (↑A : Set 𝔸) t := ht.mono Finset.subset_union_left
  refine ⟨mt (faultBack hf hE hI hW hs hw) no, ?_⟩
  rcases hh with div | ⟨z, ex⟩
  · have hb : Supports (↑A : Set 𝔸) (⊥ : Tree (thrSigF 𝔸 F S).R X) := fun π _ => Tree.smul_bot π
    have hd := agreeCut hf hE hI hW hs hb hw (by rw [Tree.cut_bot]; exact div)
    exact .inl (by simpa only [Tree.relabel_bot, Tree.cut_bot] using hd)
  · obtain ⟨u, hu, eq⟩ := returnCut hE hI hW hs hw ex
    have he := agreeCut hf hE hI hW hs hu hw (eq.symm ▸ ex)
    obtain ⟨y, hy, _⟩ := (cuts_lift hf hI).ret (d := Tree.cut (im u)) ⟨u, hu, eq.symm, rfl⟩
    exact .inr ⟨y, hy ▸ he⟩

omit hE hI hW in
/-- Every target segment end comes from a source end with exactly the
same known names and part. The reply map preserves support. -/
theorem segEnd_back (ht : Supports (↑D : Set 𝔸) t) {G : Finset 𝔸} {y : Dst}
    (he : M.SegEnd D (Tree.cut (im t)) w G y w') :
    ∃ x, (L).SegEnd D (Tree.cut t) w G x w' ∧ segmentEnd hf x = y := by
  suffices ∀ {D G : Finset 𝔸} {c : Tree S.R Src} {d : Tree U.R Dst} {w w' : W} {y},
      M.SegEnd D d w G y w' → Cuts hf D c d → ∃ x, (L).SegEnd D c w G x w' ∧ segmentEnd hf x = y from
    this he ⟨t, ht, rfl, rfl⟩
  intro D G c d w w' y h
  induction h generalizing c with
  | ret =>
    intro r
    rcases forms hf r with ⟨_, e⟩ | ⟨x, rfl, e⟩ | ⟨_, _, _, _, e, _⟩
    · exact (Tree.bot_ne_ret _ e.symm).elim
    · exact ⟨x, .ret _ _ _, (Tree.ret_inj e).symm⟩
    · exact (Tree.ret_ne_node _ _ _ e).elim
  | @step D G k v κ h g w w' h' h'' B b y hj hs hd hj' _ ih =>
    intro r
    rcases forms hf r with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨⟨a, x⟩, η, _, rfl, e, both⟩
    · exact (Tree.bot_ne_node _ _ e.symm).elim
    · exact (Tree.ret_ne_node _ _ _ e.symm).elim
    · obtain rfl := congrArg ActSig.Act.kind (Tree.node_act_inj e)
      obtain rfl := eq_of_heq (ActSig.Act.mk.inj (Tree.node_act_inj e)).2
      obtain rfl := Tree.node_inj e
      obtain ⟨z, hr, eq⟩ := ih (both b _ (Finset.subset_union_left.trans Finset.subset_union_left)
        (by rw [← supp_reply hf a b w', supp_prod]; exact Finset.subset_union_left.trans Finset.subset_union_right))
      refine ⟨z, .step hj ((restrict_actStep hf).mpr hs) hd hj' ?_, eq⟩
      rwa [supp_reply hf]

end SSA.SignatureRestriction.Proofs
