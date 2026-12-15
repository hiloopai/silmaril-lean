module

public import Silmaril.SSA.Krishnaswami.Run.Agree.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Agree.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

variable {M}

theorem proof_out_eq_iff {c c' : Tree S.R X} {w : W} :
    M.out c w = M.out c' w ↔ (M.Faults c w ↔ M.Faults c' w) ∧
      (¬ M.Faults c w → (∀ o, M.ExitsTo c w o ↔ M.ExitsTo c' w o) ∧
        (M.Diverges c w ↔ M.Diverges c' w)) := by
  by_cases hf : M.Faults c w <;> by_cases hf' : M.Faults c' w
  · simp [out, hf, hf']
  · simp [out, hf, hf']
  · simp [out, hf, hf']
  · simp only [out, hf, hf', ite_false, Option.some.injEq, iff_self, true_and, not_false_eq_true,
      forall_true_left]
    constructor
    · intro hS
      refine ⟨fun o => ?_, ?_⟩
      · have := Set.ext_iff.1 hS (some o)
        simpa [ExitsTo] using this
      · have := Set.ext_iff.1 hS none
        simpa using this
    · rintro ⟨h1, h2⟩
      ext o
      cases o with
      | none => simpa using h2
      | some o => simpa [ExitsTo] using h1 o

theorem Agree.proof_symm {c c' : Tree S.R X} {P : Set W} (h : M.Agree c c' P) : M.Agree c' c P :=
  fun h₀ hh g w hj => (h h₀ hh g w hj).symm

theorem Triple.proof_of_agree {c c' : Tree S.R X} {P : Set W} {Q : Set (X × W)} (hT : M.Triple c P Q)
    (hA : M.Agree c c' P) : M.Triple c' P Q := by
  intro h hh g w hj
  obtain ⟨hnf, hex⟩ := hT h hh g w hj
  obtain ⟨hF, hrest⟩ := proof_out_eq_iff.1 (hA h hh g w hj)
  refine ⟨fun hf => hnf (hF.2 hf), fun B x w' hx => ?_⟩
  obtain ⟨B₀, x₀, w₀, hx₀, heq⟩ := ((hrest hnf).1 _).2 ⟨B, x, w', hx, rfl⟩
  obtain ⟨B₁, x₁, h', w₁, heq₁, r⟩ := hex B₀ x₀ w₀ hx₀
  exact ⟨B₁, x₁, h', w₁, heq.trans heq₁, r⟩

theorem Agree.proof_bind_aux (hE : M.Equivariant) (hI : M.NoInvent) {c c' : Tree S.R X}
    {d d' : X → Tree S.R Y} {P : Set W} {Q : Set (X × W)} {s sd sd' sQ : Finset 𝔸}
    (hs : Supports (↑s : Set 𝔸) c)
    (hd : FunSupports (↑sd : Set 𝔸) d) (hd' : FunSupports (↑sd' : Set 𝔸) d')
    (hQ : Supports (↑sQ : Set 𝔸) Q) (hc : M.Triple c P Q) (hcc : M.Agree c c' P)
    (hdd : ∀ x, M.Agree (d x) (d' x) {h | (x, h) ∈ Q}) {h g w : W} (hh : h ∈ P)
    (hj : SepAlg.Join h g w) :
    (M.Faults (Tree.bind c d) w → M.Faults (Tree.bind c' d') w) ∧
    (¬ M.Faults (Tree.bind c d) w →
      (∀ o, M.ExitsTo (Tree.bind c d) w o → M.ExitsTo (Tree.bind c' d') w o) ∧
      (M.Diverges (Tree.bind c d) w → M.Diverges (Tree.bind c' d') w)) := by
  obtain ⟨hnf, -⟩ := hc h hh g w hj
  obtain ⟨-, hrest⟩ := proof_out_eq_iff.1 (hcc h hh g w hj)
  obtain ⟨hEO, hDV⟩ := hrest hnf
  let D : Finset 𝔸 := supp g ∪ sQ ∪ sd ∪ sd'
  have hDg : supp g ∪ sQ ⊆ D := Finset.subset_union_left.trans Finset.subset_union_left
  have hDd : sd ⊆ D := Finset.subset_union_right.trans Finset.subset_union_left
  have hDd' : sd' ⊆ D := Finset.subset_union_right
  -- what an exit of `c` with names off `D` gives
  have key : ∀ {B₁ : Finset 𝔸} {x : X} {w' : W}, M.Exits c w B₁ x w' → Disjoint B₁ D →
      M.out (d x) w' = M.out (d' x) w' ∧
      ∃ B₁' x' w₁', M.Exits c' w B₁' x' w₁' ∧ Res.mk B₁ (x, w') = Res.mk B₁' (x', w₁') ∧
        Disjoint B₁' D := by
    intro B₁ x w' hex hdis
    obtain ⟨h₁, hj₁, hm⟩ := hc.exits hQ hh hj hex (hdis.mono_right hDg)
    refine ⟨hdd x h₁ hm g w' hj₁, ?_⟩
    obtain ⟨B₀, x₀, w₀, hx₀, heq⟩ := (hEO _).1 ⟨B₁, x, w', hex, rfl⟩
    obtain ⟨B₁', x', w₁', hx', heq', hdis'⟩ := hx₀.exists_rep_disjoint hE D
    exact ⟨B₁', x', w₁', hx', heq.trans heq', hdis'⟩
  refine ⟨fun hf => ?_, fun hnfb => ⟨?_, fun hdiv => ?_⟩⟩
  · rcases Halts.of_bind hE hE.fault hs hf D with h1 | ⟨B₁, x, w', hex, hdis, hf'⟩
    · exact (hnf h1).elim
    · obtain ⟨hout, B₁', x', w₁', hx', heq, hdis'⟩ := key hex hdis
      have hf'' : M.Faults (d' x) w' := (proof_out_eq_iff.1 hout).1.1 hf'
      exact Halts.bind_right hd' hx' (hdis'.mono_right hDd')
        (Halts.transport hE hE.fault hd' heq (hdis.mono_right hDd') (hdis'.mono_right hDd') hf'')
  · rintro o ⟨B, y, w'', hex, rfl⟩
    obtain ⟨B₁, x, w', B₂, y₁, w₁, h1, h2, hdis, heq⟩ := hex.of_bind hE hs D
    have hdis₁ : Disjoint B₁ D := hdis.mono_left Finset.subset_union_left
    obtain ⟨hout, B₁', x', w₁', hx', heq', hdis'⟩ := key h1 hdis₁
    have hnfd : ¬ M.Faults (d x) w' := fun hf =>
      hnfb (Halts.bind_right hd h1 (hdis₁.mono_right hDd) hf)
    obtain ⟨B₂', y₂, w₂, h2', heq₂⟩ := (((proof_out_eq_iff.1 hout).2 hnfd).1 _).1 ⟨B₂, y₁, w₁, h2, rfl⟩
    obtain ⟨B'', y', w''', h3, heq₃⟩ := h2'.transport hE hI hd' heq'
      (hdis₁.mono_right hDd') (hdis'.mono_right hDd')
    refine ⟨_, _, _, hx'.bind hd' (hdis'.mono_right hDd') h3, ?_⟩
    rw [heq, ← Res.nu_mk, heq₂, Res.nu_mk, heq₃]
  · rcases Diverges.of_bind hE hs hdiv D with h1 | ⟨B₁, x, w', hex, hdis, hd1⟩
    · exact Diverges.bind_left hE hd' (hDV.1 h1)
    · obtain ⟨hout, B₁', x', w₁', hx', heq, hdis'⟩ := key hex hdis
      have hnfd : ¬ M.Faults (d x) w' := fun hf =>
        hnfb (Halts.bind_right hd hex (hdis.mono_right hDd) hf)
      have hd2 : M.Diverges (d' x) w' := ((proof_out_eq_iff.1 hout).2 hnfd).2.1 hd1
      exact Diverges.bind_right hd' hx' (hdis'.mono_right hDd')
        (Diverges.transport hE hd' heq (hdis.mono_right hDd') (hdis'.mono_right hDd') hd2)

theorem Agree.proof_bind (hE : M.Equivariant) (hI : M.NoInvent) {c c' : Tree S.R X}
    {d d' : X → Tree S.R Y} {P : Set W} {Q : Set (X × W)} {s s' sd sd' sQ : Finset 𝔸}
    (hs : Supports (↑s : Set 𝔸) c) (hs' : Supports (↑s' : Set 𝔸) c')
    (hd : FunSupports (↑sd : Set 𝔸) d) (hd' : FunSupports (↑sd' : Set 𝔸) d')
    (hQ : Supports (↑sQ : Set 𝔸) Q) (hc : M.Triple c P Q) (hcc : M.Agree c c' P)
    (hdd : ∀ x, M.Agree (d x) (d' x) {h | (x, h) ∈ Q}) :
    M.Agree (Tree.bind c d) (Tree.bind c' d') P := by
  intro h hh g w hj
  obtain ⟨f1, r1⟩ := Agree.proof_bind_aux hE hI hs hd hd' hQ hc hcc hdd hh hj
  obtain ⟨f2, r2⟩ := Agree.proof_bind_aux hE hI hs' hd' hd hQ (hc.proof_of_agree hcc) hcc.proof_symm
    (fun x => (hdd x).proof_symm) hh hj
  refine proof_out_eq_iff.2 ⟨⟨f1, f2⟩, fun hnf => ?_⟩
  have hnf' : ¬ M.Faults (Tree.bind c' d') w := fun hf => hnf (f2 hf)
  exact ⟨fun o => ⟨(r1 hnf).1 o, (r2 hnf').1 o⟩, (r1 hnf).2, (r2 hnf').2⟩

end Machine

end SSA
