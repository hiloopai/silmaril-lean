module

public import Silmaril.SSA.KrishnaswamiRevised.Compatibility.Safety.Defs

/-!
# Proofs comparing the two release clauses

The invariant carried by the simulation is `LocksPrecise sem p`. Base steps
keep the tokens of the part. Joining, acquiring and destroying can import
tokens from a part in a formula's interpretation.
-/

public section

universe u

namespace SSA.Machine.Proofs.Safety

open Nom SepAlg
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [Nominal 𝔸 X] {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml}

private theorem precise_cell {ℓ : 𝔸} {cl : LCell Fml} {p₀ : Part 𝔸 W Fml}
    (hL : LocksPrecise sem p) (hj : Join p₀ (cell W ℓ cl) p) : Precise sem cl.fml :=
  hL.sub (Sub.of_join_right hj) ℓ cl (FMap.val_single_self ℓ cl)

section Partial

variable {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {R : SafeRelD 𝔸 S W Fml X}

theorem stepDF (h : M.SafeDFRev sem R Q Sp D c p) : M.SafeDF sem R Q Sp D c p where
  sup := h.sup
  ret := h.ret
  stop := h.stop
  base := h.base
  fork := h.fork
  join := h.join
  detach := h.detach
  newlock := h.newlock
  acquire := h.acquire
  release ℓ κ e := by
    obtain ⟨cl, p₀, pR, p₁, held, -, rest⟩ := h.release ℓ κ e
    exact ⟨cl, p₀, pR, p₁, held, rest⟩
  destroy := h.destroy

theorem stepDFRev (h : M.SafeDF sem R Q Sp D c p) (hL : LocksPrecise sem p) :
    M.SafeDFRev sem R Q Sp D c p where
  sup := h.sup
  ret := h.ret
  stop := h.stop
  base := h.base
  fork := h.fork
  join := h.join
  detach := h.detach
  newlock := h.newlock
  acquire := h.acquire
  release ℓ κ e := by
    obtain ⟨cl, p₀, pR, p₁, held, hj, rest⟩ := h.release ℓ κ e
    exact ⟨cl, p₀, pR, p₁, held, precise_cell hL hj, hj, rest⟩
  destroy := h.destroy

private theorem locks_stepD (h : M.SafeDF sem R Q Sp D c p)
    (hsem : ∀ φ p, p ∈ sem φ → LocksPrecise sem p) (hL : LocksPrecise sem p) :
    M.SafeDF sem (fun Q Sp D c p => R Q Sp D c p ∧ LocksPrecise sem p) Q Sp D c p where
  sup := h.sup
  ret := h.ret
  stop := h.stop
  base k v κ e g w hj := by
    obtain ⟨hnf, st⟩ := h.base k v κ e g w hj
    refine ⟨hnf, fun B b w' hs hd => ?_⟩
    obtain ⟨h', hj', hr⟩ := st B b w' hs hd
    exact ⟨h', hj', hr, hL⟩
  fork P Qf κ e := by
    obtain ⟨hP, pc, pp, hm, hj, st⟩ := h.fork P Qf κ e
    refine ⟨hP, pc, pp, hm, hj, fun a ha => ?_⟩
    obtain ⟨child, parent⟩ := st a ha
    exact ⟨⟨child, hL.sub (Sub.of_join_left hj)⟩, fun _ hj' =>
      ⟨parent _ hj', (hL.sub (Sub.of_join_right hj)).join hj' LocksPrecise.hdl⟩⟩
  join a κ e := by
    obtain ⟨Qf, p₀, hj, st⟩ := h.join a κ e
    exact ⟨Qf, p₀, hj, fun _ hm _ hj' =>
      ⟨st _ hm _ hj', (hL.sub (Sub.of_join_left hj)).join hj' (hsem _ _ hm)⟩⟩
  detach a κ e := by
    obtain ⟨Qf, p₀, hj, he, st⟩ := h.detach a κ e
    exact ⟨Qf, p₀, hj, he, st, hL.sub (Sub.of_join_left hj)⟩
  newlock Rf κ e := by
    obtain ⟨hP, pR, p₀, hm, hj, st⟩ := h.newlock Rf κ e
    exact ⟨hP, pR, p₀, hm, hj, fun _ hl _ hj' =>
      ⟨st _ hl _ hj', (hL.sub (Sub.of_join_right hj)).join hj' (LocksPrecise.cell hP)⟩⟩
  acquire ℓ κ e := by
    obtain ⟨cl, p₀, held, hj, st⟩ := h.acquire ℓ κ e
    refine ⟨cl, p₀, held, hj, fun _ hm _ _ hj₁ hj' => ⟨st _ hm _ _ hj₁ hj', ?_⟩⟩
    have hc := precise_cell hL hj
    exact ((hL.sub (Sub.of_join_left hj)).join hj₁ (LocksPrecise.cell hc)).join hj' (hsem _ _ hm)
  release ℓ κ e := by
    obtain ⟨cl, p₀, pR, p₁, held, hj, hm, hs, st⟩ := h.release ℓ κ e
    have h₁ := (hL.sub (Sub.of_join_left hj)).sub (Sub.of_join_right hs)
    exact ⟨cl, p₀, pR, p₁, held, hj, hm, hs, fun _ hj' =>
      ⟨st _ hj', h₁.join hj' (LocksPrecise.cell (precise_cell (cl := cl) hL hj))⟩⟩
  destroy ℓ κ e := by
    obtain ⟨Rf, p₀, hj, st⟩ := h.destroy ℓ κ e
    exact ⟨Rf, p₀, hj, fun _ hm _ hj' =>
      ⟨st _ hm _ hj', (hL.sub (Sub.of_join_left hj)).join hj' (hsem _ _ hm)⟩⟩

theorem safeDRev (h : M.SafeD sem Q Sp D c p)
    (hsem : ∀ φ p, p ∈ sem φ → LocksPrecise sem p) (hL : LocksPrecise sem p) :
    M.SafeDRev sem Q Sp D c p :=
  ⟨fun Q Sp D c p => M.SafeD sem Q Sp D c p ∧ LocksPrecise sem p, ⟨h, hL⟩,
    fun _ _ _ _ _ hs => stepDFRev (locks_stepD hs.1.unfold hsem hs.2) hs.2⟩

end Partial

section Total

variable {tot : Prop} {lvl : Fml → ℕ} {m : WithTop ℕ} {O : Finset ℕ}
  {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml} {R : SafeRelDT 𝔸 S W Fml X}

theorem stepDTF (h : M.SafeDTFRev tot sem lvl R Q Sp D c p m O) : M.SafeDTF tot sem lvl R Q Sp D c p m O where
  sup := h.sup
  bot := h.bot
  ret := h.ret
  stop := h.stop
  base := h.base
  fork := h.fork
  join := h.join
  detach := h.detach
  newlock := h.newlock
  acquire := h.acquire
  release ℓ κ e := by
    obtain ⟨cl, p₀, pR, p₁, held, -, rest⟩ := h.release ℓ κ e
    exact ⟨cl, p₀, pR, p₁, held, rest⟩
  destroy := h.destroy

theorem stepDTFRev (h : M.SafeDTF tot sem lvl R Q Sp D c p m O) (hL : LocksPrecise sem p) :
    M.SafeDTFRev tot sem lvl R Q Sp D c p m O where
  sup := h.sup
  bot := h.bot
  ret := h.ret
  stop := h.stop
  base := h.base
  fork := h.fork
  join := h.join
  detach := h.detach
  newlock := h.newlock
  acquire := h.acquire
  release ℓ κ e := by
    obtain ⟨cl, p₀, pR, p₁, held, hj, rest⟩ := h.release ℓ κ e
    exact ⟨cl, p₀, pR, p₁, held, precise_cell hL hj, hj, rest⟩
  destroy := h.destroy

private theorem locks_stepDT (h : M.SafeDTF tot sem lvl R Q Sp D c p m O)
    (hsem : ∀ φ p, p ∈ sem φ → LocksPrecise sem p) (hL : LocksPrecise sem p) :
    M.SafeDTF tot sem lvl (fun Q Sp D c p m O => R Q Sp D c p m O ∧ LocksPrecise sem p) Q Sp D c p m O where
  sup := h.sup
  bot := h.bot
  ret := h.ret
  stop := h.stop
  base k v κ e g w hj := by
    obtain ⟨hnf, hne, st⟩ := h.base k v κ e g w hj
    refine ⟨hnf, hne, fun B b w' hs hd => ?_⟩
    obtain ⟨h', hj', hr⟩ := st B b w' hs hd
    exact ⟨h', hj', hr, hL⟩
  fork P Qf κ e := by
    obtain ⟨hP, pc, pp, hm, hj, hn, st⟩ := h.fork P Qf κ e
    refine ⟨hP, pc, pp, hm, hj, hn, fun a ha => ?_⟩
    obtain ⟨child, parent⟩ := st a ha
    exact ⟨⟨child, hL.sub (Sub.of_join_left hj)⟩, fun _ hj' =>
      ⟨parent _ hj', (hL.sub (Sub.of_join_right hj)).join hj' LocksPrecise.hdl⟩⟩
  join a κ e := by
    obtain ⟨Qf, p₀, hj, hb, st⟩ := h.join a κ e
    exact ⟨Qf, p₀, hj, hb, fun _ hm _ hj' =>
      ⟨st _ hm _ hj', (hL.sub (Sub.of_join_left hj)).join hj' (hsem _ _ hm)⟩⟩
  detach a κ e := by
    obtain ⟨Qf, p₀, hj, he, st⟩ := h.detach a κ e
    exact ⟨Qf, p₀, hj, he, st, hL.sub (Sub.of_join_left hj)⟩
  newlock Rf κ e := by
    obtain ⟨hP, pR, p₀, hm, hj, hn, st⟩ := h.newlock Rf κ e
    exact ⟨hP, pR, p₀, hm, hj, hn, fun _ hl _ hj' =>
      ⟨st _ hl _ hj', (hL.sub (Sub.of_join_right hj)).join hj' (LocksPrecise.cell hP)⟩⟩
  acquire ℓ κ e := by
    obtain ⟨cl, p₀, held, hj, hb, st⟩ := h.acquire ℓ κ e
    refine ⟨cl, p₀, held, hj, hb, fun _ hm _ _ hj₁ hj' => ⟨st _ hm _ _ hj₁ hj', ?_⟩⟩
    have hc := precise_cell hL hj
    exact ((hL.sub (Sub.of_join_left hj)).join hj₁ (LocksPrecise.cell hc)).join hj' (hsem _ _ hm)
  release ℓ κ e := by
    obtain ⟨cl, p₀, pR, p₁, held, hj, hm, hs, hn, st⟩ := h.release ℓ κ e
    have h₁ := (hL.sub (Sub.of_join_left hj)).sub (Sub.of_join_right hs)
    exact ⟨cl, p₀, pR, p₁, held, hj, hm, hs, hn, fun _ hj' =>
      ⟨st _ hj', h₁.join hj' (LocksPrecise.cell (precise_cell (cl := cl) hL hj))⟩⟩
  destroy ℓ κ e := by
    obtain ⟨Rf, p₀, hj, st⟩ := h.destroy ℓ κ e
    exact ⟨Rf, p₀, hj, fun _ hm _ hj' =>
      ⟨st _ hm _ hj', (hL.sub (Sub.of_join_left hj)).join hj' (hsem _ _ hm)⟩⟩

theorem stageDTO {α : Ordinal.{u}} (h : M.SafeDTORev tot sem lvl α Q Sp D c p m O) :
    M.SafeDTO tot sem lvl α Q Sp D c p m O := by
  induction α using WellFoundedLT.induction generalizing Q Sp D c p m O with
  | _ α ih =>
    obtain ⟨β, hβ, hF⟩ := safeDTO_iffRev.1 h
    exact safeDTO_iff.2 ⟨β, hβ, (stepDTF hF).mono fun _ _ _ _ _ _ _ hr => ih β hβ hr⟩

theorem stageDTORev {α : Ordinal.{u}} (h : M.SafeDTO tot sem lvl α Q Sp D c p m O)
    (hsem : ∀ φ p, p ∈ sem φ → LocksPrecise sem p) (hL : LocksPrecise sem p) :
    M.SafeDTORev tot sem lvl α Q Sp D c p m O := by
  induction α using WellFoundedLT.induction generalizing Q Sp D c p m O with
  | _ α ih =>
    obtain ⟨β, hβ, hF⟩ := safeDTO_iff.1 h
    have hf' := stepDTFRev (locks_stepDT hF hsem hL) hL
    exact safeDTO_iffRev.2 ⟨β, hβ, hf'.mono fun _ _ _ _ _ _ _ hr => ih β hβ hr.1 hr.2⟩

end Total

section Equality

variable {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

/-- Carry lock precision through the common segment ends. This adapts the
segment argument in Krishnaswami's pinned `Bisim.tEq`. Weakening the left
end's posts to the full sets suffices to recover precision at every split. -/
theorem eqRev (h : M.TEq sem Q Sp D c c' p) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ φ p, p ∈ sem φ → LocksPrecise sem p) (hL : LocksPrecise sem p) :
    M.TEqRev sem Q Sp D c c' p := by
  refine ⟨fun Q Sp D c c' p => M.TEq sem Q Sp D c c' p ∧ LocksPrecise sem p, ⟨h, hL⟩, ?_⟩
  clear h hL
  rintro Q Sp D c c' p ⟨ht, hL⟩
  obtain ⟨hp, hs, hs', seg⟩ := ht.unfold
  refine ⟨hp, safeDRev hs hsem hL, safeDRev hs' hsem hL, seg.mono_exits ?_⟩
  intro E _ D₂ q hD₂ hN hq _ B N e h₁ q₁ B' e' ex _ hee
  rcases hee with ht | ⟨t, t', k, v, κ, κ', rfl, rfl, e₃, e₄, hn⟩
  · exact Or.inl ht
  · refine Or.inr ⟨t, t', k, v, κ, κ', rfl, rfl, e₃, e₄, fun r m G' p' hg => ?_⟩
    have kn : AKnown E D₂ (Tree.cut c) p.1 q :=
      ⟨hN, (Tree.supports_cut hs.supports).mono (Finset.coe_subset.2 hD₂),
        (supp_fst_sub hp).trans hD₂, hq⟩
    have hsp : supp ((h₁, p.2) : Part 𝔸 W Fml) ⊆ D₂ ∪ N ∪ (B ∪ B') := by
      rw [supp_prod]
      exact Finset.union_subset ((ex.known hI hW kn).part.trans ends_sub_left)
        (((supp_snd_sub hp).trans hD₂).trans
          (Finset.subset_union_left.trans Finset.subset_union_left))
    obtain ⟨Da, hDa, -, hta⟩ := SafeD.aexits (τ := p.2) hI hW ex rfl kn hD₂ hs
    have hst := ((hta t rfl).1).weaken (Q' := fun _ => Set.univ) (Sp' := fun _ => Set.univ)
      (hDa.trans (ends_sub_left (B' := B')))
      (fun _ _ _ => Set.subset_univ _) (fun _ _ _ => Set.subset_univ _)
    rw [e₃] at hst
    exact ⟨hn r m G' p' hg, (hst.unfold.gives hW hsem hsp hL hg).2.2⟩

end Equality

end SSA.Machine.Proofs.Safety
