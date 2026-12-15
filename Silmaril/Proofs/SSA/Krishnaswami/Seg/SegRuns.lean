module

public import Silmaril.SSA.Krishnaswami.Seg.SegRuns.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/SegRuns.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

namespace Env

omit [Infinite 𝔸] in
theorem Named.proof_marks {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} (hN : E.Named G) :
    E.marks.Named G where
  frame := fun π hπ q => hN.frame π hπ (q : E.Q × Seg.Mark).1
  move := fun π hπ q N acc q' hm =>
    ⟨hN.move π hπ (q : E.Q × Seg.Mark).1 N acc (q' : E.Q × Seg.Mark).1 hm.1, hm.2⟩
  made := fun s q N acc q' hs hq hm π hπ => by
    have h1 := hN.made s (q : E.Q × Seg.Mark).1 N acc (q' : E.Q × Seg.Mark).1 hs
      (fun π hπ => congrArg Prod.fst (hq π hπ)) hm.1 π hπ
    exact Prod.ext h1 rfl

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] in
theorem proof_supports_marks {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {s : Set 𝔸} {q : E.Q}
    (m : Seg.Mark) : Supports s (E.withMarks q m) ↔ Supports s q :=
  ⟨fun h π hπ => congrArg Prod.fst (h π hπ), fun h π hπ => Prod.ext (h π hπ) rfl⟩

end Env

namespace Machine

variable (M : Machine 𝔸 S W) {X : Type u} [Nominal 𝔸 X] {E : Env 𝔸 W}
  [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

variable {M}

theorem proof_aKnown_marks (hN : E.Named G) (c : FsTree 𝔸 S X) (p : W × E.FsQ) {D : Finset 𝔸}
    (hD : segKnown G c p ⊆ D) : AKnown E.marks D c.1 p.1 (E.withMarks p.2.1 1) where
  env := hN.proof_marks.mono fun a ha => hD (by simp [segKnown, ha])
  tree := fun π hπ => congrArg Subtype.val (supp_supports c π fun a ha =>
    hπ a (Finset.mem_coe.2 (hD (by simp [segKnown, Finset.mem_coe.1 ha]))))
  part := fun a ha => hD (by simp [segKnown, ha])
  state := (Env.proof_supports_marks 1).2 fun π hπ => p.2.supports π fun a ha =>
    hπ a (Finset.mem_coe.2 (hD (by simp [segKnown, Finset.mem_coe.1 ha])))

theorem proof_segFam_ex_change (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hN : E.Named G) (c : FsTree 𝔸 S X) (p : W × E.FsQ) {D : Finset 𝔸} (D' : Finset 𝔸)
    (hD : segKnown G c p ⊆ D) {B N : Finset 𝔸} {x : X} {h' : W} {q' : E.Q} {m : Seg.Mark}
    (e : M.AExits E.marks D c.1 p.1 (E.withMarks p.2.1 1) B N x h' (E.withMarks q' m)) :
    ∃ (B' N' : Finset 𝔸) (x' : X) (h'' : W) (q'' q₀ : E.FsQ), q₀.1 = q' ∧
      M.AExits E.marks D' c.1 p.1 (E.withMarks p.2.1 1) B' N' x' h'' (E.withMarks q''.1 m) ∧
      Res.mk (B' ∪ N') (x', (h'', q'')) = Res.mk (B ∪ N) (x, (h', q₀)) := by
  have k₁ := proof_aKnown_marks hN c p (D := segKnown G c p) subset_rfl
  have kx := e.known hI hW k₁
  let q₀ : E.FsQ := ⟨q', _, (Env.proof_supports_marks m).1 kx.state⟩
  obtain ⟨π, hπ, e'⟩ := e.rename hE k₁ hD D'
  refine ⟨B.map π.toEmbedding, N.map π.toEmbedding, π • x, π • h', π • q₀, q₀, rfl, e', ?_⟩
  have h1 : π • Res.mk (B ∪ N) (x, (h', q₀)) = Res.mk (B ∪ N) (x, (h', q₀)) := by
    refine smul_eq_of_fixes_supp fun a ha => hπ a ?_
    rw [Res.supp_mk, supp_prod, supp_prod] at ha
    have h2 : a ∈ supp x → a ∈ segKnown G c p ∪ B ∪ N := fun h => kx.supp_ret h
    have h3 : a ∈ supp h' → a ∈ segKnown G c p ∪ B ∪ N := fun h => kx.part h
    have h4 : a ∈ supp q₀ → a ∈ segKnown G c p ∪ B ∪ N := fun h =>
      Env.FsQ.supp_subset ((Env.proof_supports_marks m).1 kx.state) h
    simp only [Finset.mem_sdiff, Finset.mem_union] at ha h2 h3 h4
    tauto
  have h2 : π • Res.mk (B ∪ N) (x, (h', q₀)) =
      Res.mk (B.map π.toEmbedding ∪ N.map π.toEmbedding) (π • x, (π • h', π • q₀)) := by
    rw [← Finset.map_union]
    rfl
  exact h2.symm.trans h1

theorem proof_segFam_ex_iff (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hN : E.Named G) (c : FsTree 𝔸 S X) (p : W × E.FsQ) {D : Finset 𝔸}
    (hD : segKnown G c p ⊆ D) (m : Seg.Mark) (o : Res 𝔸 (X × (W × E.FsQ))) :
    (m, o) ∈ (M.segFam E G c p).ex ↔ ∃ (B N : Finset 𝔸) (x : X) (h' : W) (q' : E.FsQ),
      M.AExits E.marks D c.1 p.1 (E.withMarks p.2.1 1) B N x h' (E.withMarks q'.1 m) ∧
      o = Res.mk (B ∪ N) (x, (h', q')) := by
  constructor
  · rintro ⟨B, N, x, h', q', e, rfl⟩
    obtain ⟨B', N', x', h'', q'', q₀, hq₀, e', he⟩ :=
      proof_segFam_ex_change hE hI hW hN c p D subset_rfl e
    obtain rfl : q₀ = q' := Subtype.ext hq₀
    exact ⟨B', N', x', h'', q'', e', he.symm⟩
  · rintro ⟨B, N, x, h', q', e, rfl⟩
    obtain ⟨B', N', x', h'', q'', q₀, hq₀, e', he⟩ :=
      proof_segFam_ex_change hE hI hW hN c p (segKnown G c p) hD e
    obtain rfl : q₀ = q' := Subtype.ext hq₀
    exact ⟨B', N', x', h'', q'', e', he.symm⟩

end Machine

end SSA
