module

public import Silmaril.SSA.Krishnaswami.Run.Prefix.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Prefix.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

theorem ExitsTo.proof_bind (hE : M.Equivariant) (hI : M.NoInvent) {sd : Finset 𝔸}
    {d : X → Tree S.R Y} (hd : FunSupports (↑sd : Set 𝔸) d) {c : Tree S.R X} {w w' : W}
    {B : Finset 𝔸} {x : X} {o' : Res 𝔸 (Y × W)} (h : M.ExitsTo c w (Res.mk B (x, w')))
    (hB : Disjoint B sd) (h' : M.ExitsTo (d x) w' o') : M.ExitsTo (Tree.bind c d) w (Res.nu B o') := by
  obtain ⟨B₀, x₀, w₀, hex, heq⟩ := h
  obtain ⟨B₁, x₁, w₁, hex₁, heq₁, hdis₁⟩ := hex.exists_rep_disjoint hE sd
  obtain ⟨B', y, w'', hex', rfl⟩ := h'
  obtain ⟨B'', y', w''', h3, heq₃⟩ := hex'.transport hE hI hd (heq.trans heq₁) hB hdis₁
  exact ⟨_, _, _, hex₁.bind hd hdis₁ h3, by rw [Res.nu_mk, heq₃]⟩

theorem proof_out_bind_congr_aux (hE : M.Equivariant) (hI : M.NoInvent) {c c' : Tree S.R X}
    {d : X → Tree S.R Y} {s sd : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) c)
    (hd : FunSupports (↑sd : Set 𝔸) d) {w : W} (h : M.out c w = M.out c' w) :
    (M.Faults (Tree.bind c d) w → M.Faults (Tree.bind c' d) w) ∧
    (¬ M.Faults (Tree.bind c d) w →
      (∀ o, M.ExitsTo (Tree.bind c d) w o → M.ExitsTo (Tree.bind c' d) w o) ∧
      (M.Diverges (Tree.bind c d) w → M.Diverges (Tree.bind c' d) w)) := by
  obtain ⟨hF, hrest⟩ := out_eq_iff.1 h
  have key : ¬ M.Faults c w → ∀ {B₁ : Finset 𝔸} {x : X} {w' : W}, M.Exits c w B₁ x w' →
      ∃ B₁' x' w₁', M.Exits c' w B₁' x' w₁' ∧ Res.mk B₁ (x, w') = Res.mk B₁' (x', w₁') ∧
        Disjoint B₁' sd := by
    intro hnf B₁ x w' hex
    obtain ⟨B₀, x₀, w₀, hx₀, heq⟩ := ((hrest hnf).1 _).1 ⟨B₁, x, w', hex, rfl⟩
    obtain ⟨B₁', x', w₁', hx', heq', hdis'⟩ := hx₀.exists_rep_disjoint hE sd
    exact ⟨B₁', x', w₁', hx', heq.trans heq', hdis'⟩
  refine ⟨fun hf => ?_, fun hnfb => ?_⟩
  · by_cases hnf : M.Faults c w
    · exact Halts.bind_left hE hE.fault hd (hF.1 hnf)
    rcases Halts.of_bind hE hE.fault hs hf sd with h1 | ⟨B₁, x, w', hex, hdis, hf'⟩
    · exact (hnf h1).elim
    · obtain ⟨B₁', x', w₁', hx', heq, hdis'⟩ := key hnf hex
      exact Halts.bind_right hd hx' hdis'
        (Halts.transport hE hE.fault hd heq hdis hdis' hf')
  · have hnf : ¬ M.Faults c w := fun hf => hnfb (Halts.bind_left hE hE.fault hd hf)
    refine ⟨?_, fun hdiv => ?_⟩
    · rintro o ⟨B, y, w'', hex, rfl⟩
      obtain ⟨B₁, x, w', B₂, y₁, w₁, h1, h2, hdis, heq⟩ := hex.of_bind hE hs sd
      have hdis₁ : Disjoint B₁ sd := hdis.mono_left Finset.subset_union_left
      obtain ⟨B₁', x', w₁', hx', heq', hdis'⟩ := key hnf h1
      obtain ⟨B'', y', w''', h3, heq₃⟩ := h2.transport hE hI hd heq' hdis₁ hdis'
      exact ⟨_, _, _, hx'.bind hd hdis' h3, by rw [heq, heq₃]⟩
    · rcases Diverges.of_bind hE hs hdiv sd with h1 | ⟨B₁, x, w', hex, hdis, hd1⟩
      · exact Diverges.bind_left hE hd ((hrest hnf).2.1 h1)
      · obtain ⟨B₁', x', w₁', hx', heq, hdis'⟩ := key hnf hex
        exact Diverges.bind_right hd hx' hdis'
          (Diverges.transport hE hd heq hdis hdis' hd1)

theorem proof_out_bind_congr (hE : M.Equivariant) (hI : M.NoInvent) {c c' : Tree S.R X}
    {d : X → Tree S.R Y} {s s' sd : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) c)
    (hs' : Supports (↑s' : Set 𝔸) c') (hd : FunSupports (↑sd : Set 𝔸) d) {w : W}
    (h : M.out c w = M.out c' w) : M.out (Tree.bind c d) w = M.out (Tree.bind c' d) w := by
  obtain ⟨f1, r1⟩ := proof_out_bind_congr_aux hE hI hs hd h
  obtain ⟨f2, r2⟩ := proof_out_bind_congr_aux hE hI hs' hd h.symm
  refine out_eq_iff.2 ⟨⟨f1, f2⟩, fun hnf => ?_⟩
  have hnf' : ¬ M.Faults (Tree.bind c' d) w := fun hf => hnf (f2 hf)
  exact ⟨fun o => ⟨(r1 hnf).1 o, (r2 hnf').1 o⟩, (r1 hnf).2, (r2 hnf').2⟩

theorem Agree.proof_prefix (hE : M.Equivariant) (hI : M.NoInvent) {c c' : Tree S.R X}
    {d : X → Tree S.R Y} {s s' sd : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) c)
    (hs' : Supports (↑s' : Set 𝔸) c') (hd : FunSupports (↑sd : Set 𝔸) d) {P : Set W}
    (h : M.Agree c c' P) : M.Agree (Tree.bind c d) (Tree.bind c' d) P :=
  fun h₀ hh g w hj => proof_out_bind_congr hE hI hs hs' hd (h h₀ hh g w hj)

theorem proof_out_eq_of_exits {c c' : Tree S.R X} {w : W} (hf : ¬ M.Faults c w)
    (hf' : ¬ M.Faults c' w) (hd : ¬ M.Diverges c w) (hd' : ¬ M.Diverges c' w)
    (h : ∀ o, M.ExitsTo c w o ↔ M.ExitsTo c' w o) : M.out c w = M.out c' w :=
  out_eq_iff.2 ⟨⟨fun h => (hf h).elim, fun h => (hf' h).elim⟩, fun _ =>
    ⟨h, ⟨fun h => (hd h).elim, fun h => (hd' h).elim⟩⟩⟩

theorem proof_not_diverges_op_bind (hE : M.Equivariant) {a : S.Act}
    {d : S.R a → Tree S.R Y} (hd : ∀ x w', ¬ M.Diverges (d x) w') (w : W) :
    ¬ M.Diverges (Tree.bind (Tree.op a) d) w := fun h => by
  rcases Diverges.of_bind hE (Tree.supports_op (supp_supports a)) h ∅ with h1 | ⟨_, x, w', _, _, h2⟩
  · exact not_diverges_op h1
  · exact hd x w' h2

theorem proof_not_faults_of_bind (hE : M.Equivariant) {c : Tree S.R X} {d : X → Tree S.R Y}
    {sd : Finset 𝔸} (hd : FunSupports (↑sd : Set 𝔸) d) {w : W}
    (h : ¬ M.Faults (Tree.bind c d) w) : ¬ M.Faults c w :=
  fun hf => h (Halts.bind_left hE hE.fault hd hf)

theorem _root_.SSA.Nom.Res.proof_nu_empty {α : Type*} [Nominal 𝔸 α] (o : Res 𝔸 α) : Res.nu ∅ o = o := by
  induction o using Res.ind with
  | h B x => rw [Res.nu_mk, Finset.empty_union]

theorem proof_out_eq_iff' {c c' : Tree S.R X} {w w' : W} :
    M.out c w = M.out c' w' ↔ (M.Faults c w ↔ M.Faults c' w') ∧
      (¬ M.Faults c w → (∀ o, M.ExitsTo c w o ↔ M.ExitsTo c' w' o) ∧
        (M.Diverges c w ↔ M.Diverges c' w')) := by
  by_cases hf : M.Faults c w <;> by_cases hf' : M.Faults c' w'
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

theorem ExitsTo.proof_halts_bind (hE : M.Equivariant) {P : S.Act → W → Prop}
    (hP : ∀ (π : FinPerm 𝔸) a w, P a w → P (π • a) (π • w)) {sd : Finset 𝔸}
    {d : X → Tree S.R Y} (hd : FunSupports (↑sd : Set 𝔸) d) {c : Tree S.R X} {w w' : W}
    {B : Finset 𝔸} {x : X} (h : M.ExitsTo c w (Res.mk B (x, w'))) (hB : Disjoint B sd)
    (h' : M.Halts P (d x) w') : M.Halts P (Tree.bind c d) w := by
  obtain ⟨B₀, x₀, w₀, hex, heq⟩ := h
  obtain ⟨B₁, x₁, w₁, hex₁, heq₁, hdis₁⟩ := hex.exists_rep_disjoint hE sd
  exact Halts.bind_right hd hex₁ hdis₁
    (Halts.transport hE hP hd (heq.trans heq₁) hB hdis₁ h')

theorem ExitsTo.proof_diverges_bind (hE : M.Equivariant) {sd : Finset 𝔸}
    {d : X → Tree S.R Y} (hd : FunSupports (↑sd : Set 𝔸) d) {c : Tree S.R X} {w w' : W}
    {B : Finset 𝔸} {x : X} (h : M.ExitsTo c w (Res.mk B (x, w'))) (hB : Disjoint B sd)
    (h' : M.Diverges (d x) w') : M.Diverges (Tree.bind c d) w := by
  obtain ⟨B₀, x₀, w₀, hex, heq⟩ := h
  obtain ⟨B₁, x₁, w₁, hex₁, heq₁, hdis₁⟩ := hex.exists_rep_disjoint hE sd
  exact Diverges.bind_right hd hex₁ hdis₁
    (Diverges.transport hE hd (heq.trans heq₁) hB hdis₁ h')

section Uniq

variable {c : Tree S.R X} {d : X → Tree S.R Y} {s sd : Finset 𝔸} {w w₁ : W} {B₁ : Finset 𝔸}
  {x : X}

theorem proof_bind_uniq (hE : M.Equivariant) (hI : M.NoInvent)
    (hs : Supports (↑s : Set 𝔸) c) (hd : FunSupports (↑sd : Set 𝔸) d)
    (hnf : ¬ M.Faults c w) (hnd : ¬ M.Diverges c w) (hex : M.ExitsTo c w (Res.mk B₁ (x, w₁)))
    (huniq : ∀ o', M.ExitsTo c w o' → o' = Res.mk B₁ (x, w₁)) (hB₁ : Disjoint B₁ sd) :
    (M.Faults (Tree.bind c d) w ↔ M.Faults (d x) w₁) ∧
    (∀ o, M.ExitsTo (Tree.bind c d) w o ↔ ∃ o', M.ExitsTo (d x) w₁ o' ∧ o = Res.nu B₁ o') ∧
    (M.Diverges (Tree.bind c d) w ↔ M.Diverges (d x) w₁) := by
  refine ⟨⟨fun h => halts_bind_uniq hE hE.fault hs hd huniq hB₁ h hnf,
    fun h => hex.proof_halts_bind hE hE.fault hd hB₁ h⟩, fun o => ⟨?_, ?_⟩,
    ⟨fun h => diverges_bind_uniq hE hs hd huniq hB₁ h hnd,
      fun h => hex.proof_diverges_bind hE hd hB₁ h⟩⟩
  · rintro ⟨B, y, w₂, h, rfl⟩
    obtain ⟨B₂, y₂, w₃, h3, heq⟩ := exits_bind_uniq hE hI hs hd huniq hB₁ h
    exact ⟨_, ⟨B₂, y₂, w₃, h3, rfl⟩, heq⟩
  · rintro ⟨o', ho', rfl⟩
    exact hex.proof_bind hE hI hd hB₁ ho'

theorem proof_out_bind_uniq (hE : M.Equivariant) (hI : M.NoInvent)
    (hs : Supports (↑s : Set 𝔸) c) (hd : FunSupports (↑sd : Set 𝔸) d)
    (hnf : ¬ M.Faults c w) (hnd : ¬ M.Diverges c w) (hex : M.ExitsTo c w (Res.mk ∅ (x, w₁)))
    (huniq : ∀ o', M.ExitsTo c w o' → o' = Res.mk ∅ (x, w₁)) :
    M.out (Tree.bind c d) w = M.out (d x) w₁ := by
  obtain ⟨hF, hX, hD⟩ := proof_bind_uniq hE hI hs hd hnf hnd hex huniq (Finset.disjoint_empty_left _)
  refine proof_out_eq_iff'.2 ⟨hF, fun _ => ⟨fun o => ?_, hD⟩⟩
  rw [hX]
  constructor
  · rintro ⟨o', ho', rfl⟩
    rwa [Res.proof_nu_empty]
  · intro ho
    exact ⟨o, ho, (Res.proof_nu_empty o).symm⟩

end Uniq

theorem proof_out_op_bind_uniq (hE : M.Equivariant) (hI : M.NoInvent) {a : S.Act}
    {d : S.R a → Tree S.R Y} {sd : Finset 𝔸} (hd : FunSupports (↑sd : Set 𝔸) d) {w w₁ : W}
    {x : S.R a} (h : M.step a w = some {Res.mk ∅ (x, w₁)}) :
    M.out (Tree.bind (Tree.op a) d) w = M.out (d x) w₁ := by
  refine proof_out_bind_uniq hE hI (Tree.supports_op (supp_supports a)) hd ?_ not_diverges_op ?_ ?_
  · rw [faults_op_iff, h]
    simp
  · exact exitsTo_op_iff.2 ⟨_, h, rfl⟩
  · intro o' ho'
    obtain ⟨O, hO, hm⟩ := exitsTo_op_iff.1 ho'
    rw [h] at hO
    cases hO
    exact hm

theorem proof_outIs_ret (x : X) (w : W) : M.OutIs (Tree.ret x : Tree S.R X) w {Res.mk ∅ (x, w)} := by
  refine ⟨M.not_faults_ret, M.not_diverges_ret, fun o => ⟨?_, ?_⟩⟩
  · rintro ⟨B, y, w', h, rfl⟩
    obtain ⟨rfl, rfl, rfl⟩ := M.exits_ret_iff.1 h
    rfl
  · rintro rfl
    exact ⟨∅, x, w, Exits.ret x w, rfl⟩

theorem proof_outIs_op {a : S.Act} {w : W} {O : Set (Res 𝔸 (S.R a × W))} (h : M.step a w = some O) :
    M.OutIs (Tree.op a) w O := by
  refine ⟨?_, not_diverges_op, fun o => ?_⟩
  · rw [faults_op_iff, h]
    simp
  · rw [exitsTo_op_iff]
    constructor
    · rintro ⟨O', hO', hm⟩
      rw [h] at hO'
      cases hO'
      exact hm
    · exact fun hm => ⟨O, h, hm⟩

theorem OutIs.proof_bind (hE : M.Equivariant) (hI : M.NoInvent) {c : Tree S.R X}
    {d : X → Tree S.R Y} {s sd : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) c)
    (hd : FunSupports (↑sd : Set 𝔸) d) {w : W} {O : Set (Res 𝔸 (X × W))} (hc : M.OutIs c w O)
    (D : Finset 𝔸) (hD : sd ⊆ D) {O' : Finset 𝔸 → X → W → Set (Res 𝔸 (Y × W))}
    (hdd : ∀ B x w', M.Exits c w B x w' → Disjoint B D → M.OutIs (d x) w' (O' B x w')) :
    M.OutIs (Tree.bind c d) w {o | ∃ B x w' o', M.Exits c w B x w' ∧ Disjoint B D ∧
      o' ∈ O' B x w' ∧ o = Res.nu B o'} := by
  refine ⟨fun hf => ?_, fun hdiv => ?_, fun o => ⟨?_, ?_⟩⟩
  · rcases Halts.of_bind hE hE.fault hs hf D with h1 | ⟨B₁, x, w', hex, hdis, hf'⟩
    · exact hc.1 h1
    · exact (hdd B₁ x w' hex hdis).1 hf'
  · rcases Diverges.of_bind hE hs hdiv D with h1 | ⟨B₁, x, w', hex, hdis, hd1⟩
    · exact hc.2.1 h1
    · exact (hdd B₁ x w' hex hdis).2.1 hd1
  · rintro ⟨B, y, w₂, hex, rfl⟩
    obtain ⟨B₁, x, w', B₂, y₁, w₁, h1, h2, hdis, heq⟩ := hex.of_bind hE hs D
    have hdis₁ : Disjoint B₁ D := hdis.mono_left Finset.subset_union_left
    exact ⟨B₁, x, w', Res.mk B₂ (y₁, w₁), h1, hdis₁,
      ((hdd B₁ x w' h1 hdis₁).2.2 _).1 ⟨B₂, y₁, w₁, h2, rfl⟩, heq⟩
  · rintro ⟨B, x, w', o', hex, hdis, ho', rfl⟩
    exact ExitsTo.proof_bind hE hI hd ⟨B, x, w', hex, rfl⟩ (hdis.mono_right hD)
      (((hdd B x w' hex hdis).2.2 o').2 ho')

section Two

variable {Z : Type u} [Nominal 𝔸 Z]

variable {a b : S.Act} {f : S.R a → S.R b → Z}

theorem proof_funSupports_two_inner (hf : ∀ (π : FinPerm 𝔸) x y, π • f x y = f (π • x) (π • y)) :
    FunSupports (↑(supp (𝔸 := 𝔸) b) : Set 𝔸)
      (fun x : S.R a => Tree.bind (Tree.op b) fun y : S.R b => (Tree.ret (f x y) : Tree S.R Z)) := by
  intro π hπ x
  rw [Tree.smul_bind, Tree.supports_op (supp_supports b) π hπ]
  congr 1
  funext y
  rw [Tree.smul_ret, hf, smul_inv_smul]

theorem proof_supports_two (hf : ∀ (π : FinPerm 𝔸) x y, π • f x y = f (π • x) (π • y)) :
    Supports (↑(supp (𝔸 := 𝔸) a ∪ supp b) : Set 𝔸) (two a b f) := by
  have := Tree.supports_bind (Tree.supports_op (supp_supports a)) (proof_funSupports_two_inner (a := a) hf)
  rwa [← Finset.coe_union] at this

theorem proof_not_diverges_two (hE : M.Equivariant) (w : W) :
    ¬ M.Diverges (two a b f) w :=
  proof_not_diverges_op_bind hE (fun _ w' => proof_not_diverges_op_bind hE
    (fun _ _ => M.not_diverges_ret) w') w

theorem proof_exitsTo_two (hE : M.Equivariant) (hI : M.NoInvent)
    (hf : ∀ (π : FinPerm 𝔸) x y, π • f x y = f (π • x) (π • y)) {w w' w₂ : W}
    {B B' : Finset 𝔸} {x : S.R a} {y : S.R b} {Oa : Set (Res 𝔸 (S.R a × W))}
    {Ob : Set (Res 𝔸 (S.R b × W))} (ha : M.step a w = some Oa) (hx : Res.mk B (x, w') ∈ Oa)
    (hb : M.step b w' = some Ob) (hy : Res.mk B' (y, w₂) ∈ Ob) (hB : Disjoint B (supp b))
    (hB' : Disjoint B' (supp x)) : M.ExitsTo (two a b f) w (Res.mk (B ∪ B') (f x y, w₂)) := by
  have h1 : M.ExitsTo (Tree.op a) w (Res.mk B (x, w')) := exitsTo_op_iff.2 ⟨Oa, ha, hx⟩
  have h2 : M.ExitsTo (Tree.op b) w' (Res.mk B' (y, w₂)) := exitsTo_op_iff.2 ⟨Ob, hb, hy⟩
  have hd : FunSupports (↑(supp (𝔸 := 𝔸) x) : Set 𝔸)
      (fun y : S.R b => (Tree.ret (f x y) : Tree S.R Z)) := fun π hπ y => by
    rw [Tree.smul_ret, hf, smul_eq_of_fixes_supp hπ]
  have h3 := ExitsTo.proof_bind hE hI hd h2 hB' (o' := Res.mk ∅ (f x y, w₂)) ⟨∅, _, _, Exits.ret _ _, rfl⟩
  have h4 := ExitsTo.proof_bind hE hI (proof_funSupports_two_inner (a := a) hf) h1 hB h3
  rwa [Res.nu_mk, Res.nu_mk, Finset.union_empty] at h4

theorem proof_exitsTo_two_inv (hE : M.Equivariant)
    (_hf : ∀ (π : FinPerm 𝔸) x y, π • f x y = f (π • x) (π • y)) {w : W}
    {o : Res 𝔸 (Z × W)} (h : M.ExitsTo (two a b f) w o) (D : Finset 𝔸) :
    ∃ B x w' B' y w₂ Oa Ob, o = Res.mk (B ∪ B') (f x y, w₂) ∧ M.step a w = some Oa ∧
      Res.mk B (x, w') ∈ Oa ∧ B ⊆ supp (x, w') ∧ Disjoint B (D ∪ supp w ∪ supp a) ∧
      M.step b w' = some Ob ∧ Res.mk B' (y, w₂) ∈ Ob ∧ B' ⊆ supp (y, w₂) ∧
      Disjoint B' (D ∪ B ∪ supp x ∪ supp w ∪ supp w' ∪ supp b) := by
  obtain ⟨B₀, z, w₀, hex, rfl⟩ := h
  obtain ⟨B₁, x, w', B₂, z₁, w₁, h1, h2, hdis, heq⟩ :=
    hex.of_bind hE (Tree.supports_op (supp_supports a)) D
  obtain ⟨Oa, ha, hx, hsub, hda, hdw⟩ := exits_op_iff.1 h1
  obtain ⟨B₃, y, w₃, B₄, z₂, w₂, h3, h4, hdis', heq'⟩ :=
    h2.of_bind hE (Tree.supports_op (supp_supports b)) (D ∪ B₁ ∪ supp x ∪ supp w ∪ supp w')
  obtain ⟨Ob, hb, hy, hsub', hdb, hdw'⟩ := exits_op_iff.1 h3
  obtain ⟨rfl, rfl, rfl⟩ := M.exits_ret_iff.1 h4
  rw [Finset.union_empty] at hdis' heq'
  refine ⟨B₁, x, w', B₃, y, w₂, Oa, Ob, ?_, ha, hx, hsub, ?_, hb, hy, hsub', ?_⟩
  · rw [heq, ← Res.nu_mk, heq', Res.nu_mk]
  · have h1 := hdis.mono_left (Finset.subset_union_left (s₂ := B₂))
    simp only [Finset.disjoint_union_right] at h1 ⊢
    exact ⟨⟨h1, hdw⟩, hda⟩
  · simp only [Finset.disjoint_union_right] at hdis' ⊢
    exact ⟨hdis', hdb⟩

theorem proof_exitsTo_two_comm (hE : M.Equivariant) (hI : M.NoInvent) {f : S.R a → S.R b → Z}
    (hf : ∀ (π : FinPerm 𝔸) x y, π • f x y = f (π • x) (π • y)) {w : W} (D : Finset 𝔸)
    (h12 : ∀ B x w' B' y w₂ Oa Ob, M.step a w = some Oa → Res.mk B (x, w') ∈ Oa →
      B ⊆ supp (x, w') → Disjoint B (D ∪ supp w ∪ supp a) → M.step b w' = some Ob →
      Res.mk B' (y, w₂) ∈ Ob → B' ⊆ supp (y, w₂) →
      Disjoint B' (D ∪ B ∪ supp x ∪ supp w ∪ supp w' ∪ supp b) →
      ∃ v Ob' Oa', M.step b w = some Ob' ∧ Res.mk B' (y, v) ∈ Ob' ∧ M.step a v = some Oa' ∧
        Res.mk B (x, w₂) ∈ Oa' ∧ Disjoint B' (supp a) ∧ Disjoint B (supp y))
    {o : Res 𝔸 (Z × W)} (h : M.ExitsTo (two a b f) w o) :
    M.ExitsTo (two b a fun y x => f x y) w o := by
  obtain ⟨B, x, w', B', y, w₂, Oa, Ob, rfl, ha, hx, hsub, hd, hb, hy, hsub', hd'⟩ :=
    proof_exitsTo_two_inv hE hf h D
  obtain ⟨v, Ob', Oa', hb', hy', ha', hx', hBa, hBy⟩ :=
    h12 B x w' B' y w₂ Oa Ob ha hx hsub hd hb hy hsub' hd'
  have := proof_exitsTo_two hE hI (f := fun y x => f x y) (fun π y x => hf π x y) hb' hy' ha' hx' hBa hBy
  rwa [Finset.union_comm] at this

theorem OutIs.proof_of_out_eq {c c' : Tree S.R X} {w w' : W} {O : Set (Res 𝔸 (X × W))}
    (h' : M.OutIs c' w' O) (h : M.out c w = M.out c' w') : M.OutIs c w O := by
  obtain ⟨hF, hrest⟩ := proof_out_eq_iff'.1 h
  have hnf : ¬ M.Faults c w := fun hf => h'.1 (hF.1 hf)
  obtain ⟨hX, hD⟩ := hrest hnf
  exact ⟨hnf, fun hd => h'.2.1 (hD.1 hd), fun o => (hX o).trans (h'.2.2 o)⟩

section TwoComm

variable {Z : Type u} [Nominal 𝔸 Z] {a b : S.Act} {f : S.R a → S.R b → Z}

theorem proof_two_bind (k : Z → Tree S.R Y) :
    Tree.bind (two a b f) k =
      Tree.bind (Tree.op a) fun x => Tree.bind (Tree.op b) fun y => k (f x y) := by
  unfold two
  rw [Tree.bind_assoc]
  congr 1
  funext x
  rw [Tree.bind_assoc]
  congr 1
  funext y
  rw [Tree.ret_bind]

theorem Agree.proof_two_comm (hE : M.Equivariant) (hI : M.NoInvent)
    (hf : ∀ (π : FinPerm 𝔸) x y, π • f x y = f (π • x) (π • y)) {k : Z → Tree S.R Y}
    {sk : Finset 𝔸} (hk : FunSupports (↑sk : Set 𝔸) k) {P : Set W}
    (hnf₁ : ∀ h ∈ P, ∀ g w, SepAlg.Join h g w → ¬ M.Faults (Tree.bind (two a b f) k) w)
    (hnf₂ : ∀ h ∈ P, ∀ g w, SepAlg.Join h g w →
      ¬ M.Faults (Tree.bind (two b a fun y x => f x y) k) w)
    (hex : ∀ w o, M.ExitsTo (two a b f) w o ↔ M.ExitsTo (two b a fun y x => f x y) w o) :
    M.Agree (Tree.bind (two a b f) k) (Tree.bind (two b a fun y x => f x y) k) P :=
  Agree.proof_prefix hE hI (proof_supports_two hf) (proof_supports_two (f := fun y x => f x y) fun π y x => hf π x y)
    hk fun h hh g w hj => proof_out_eq_of_exits (proof_not_faults_of_bind hE hk (hnf₁ h hh g w hj))
      (proof_not_faults_of_bind hE hk (hnf₂ h hh g w hj)) (proof_not_diverges_two hE w)
      (proof_not_diverges_two hE w) (hex w)

end TwoComm

end Two

end Machine

end SSA
