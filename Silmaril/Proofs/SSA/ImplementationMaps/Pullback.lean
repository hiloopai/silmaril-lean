module

public import Silmaril.SSA.ImplementationMaps.Pullback.Defs

/-! Action outcomes and the nominal laws of Krishnaswami's §7.2 pullback. -/

public section

namespace SSA.Ref.ImplementationMaps.Proofs

open Nom

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S T : ActSig} {W X : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (T.Arg k)] [∀ k, Nominal 𝔸 (T.Ret k)]
  [NomSepAlg 𝔸 W] [Nominal 𝔸 X] {M : Machine 𝔸 T W} {N : Machine 𝔸 S W}
  {C : Code S T} {c : Tree T.R X} {w : W}

theorem collapse_some {O : Set (Res 𝔸 (X × W))} :
    collapse M c w = some O ↔ Accepts M c w ∧ O = {o | M.ExitsTo c w o} := by
  classical
  by_cases h : Accepts M c w <;> simp [collapse, h, eq_comm]

theorem collapse_none : collapse M c w = none ↔
    M.Faults c w ∨ M.Diverges c w ∨ ∀ o, ¬ M.ExitsTo c w o := by
  classical
  have h : collapse M c w = none ↔ ¬ Accepts M c w := by
    by_cases a : Accepts M c w <;> simp [collapse, a]
  rw [h, Accepts, not_and_or, not_and_or, not_not, not_not, not_exists]

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem pull_nonempty {a : S.Act} {O} (h : (pull M C).step a w = some O) : O.Nonempty := by
  obtain ⟨k, rfl⟩ := collapse_some.mp h
  exact k.2.2

theorem natural_support (h : Natural (𝔸 := 𝔸) C) (a : S.Act) :
    Supports (↑(supp (𝔸 := 𝔸) a) : Set 𝔸) (C a) := by
  intro π hπ
  rw [← h π a]
  have eq := congrArg (fun a : S.Act => (⟨a.kind, C a⟩ : Σ k, Tree T.R (S.Ret k)))
    (smul_eq_of_fixes_supp hπ)
  exact eq_of_heq (Sigma.mk.inj_iff.mp eq).2

theorem pull_noInvent (h : Natural (𝔸 := 𝔸) C) (hi : M.NoInvent) : (pull M C).NoInvent := by
  intro a w O k o ho
  rw [(collapse_some.mp k).2] at ho
  obtain ⟨B, x, w', e, rfl⟩ := ho
  exact e.supp_subset hi (natural_support h a)

private theorem exit_smul (he : M.Equivariant) (π : FinPerm 𝔸) {o : Res 𝔸 (X × W)}
    (h : M.ExitsTo c w o) : M.ExitsTo (π • c) (π • w) (π • o) := by
  obtain ⟨B, x, w', e, rfl⟩ := h
  exact ⟨_, _, _, e.smul he π, Res.smul_mk π _ _⟩

theorem collapse_smul (he : M.Equivariant) (π : FinPerm 𝔸) (c : Tree T.R X) (w : W) :
    collapse M (π • c) (π • w) = (collapse M c w).map fun O => (π • ·) '' O := by
  classical
  have es : {o | M.ExitsTo (π • c) (π • w) o} = (π • ·) '' {o | M.ExitsTo c w o} := by
    ext o
    constructor
    · intro h
      refine ⟨π⁻¹ • o, ?_, smul_inv_smul π o⟩
      simpa only [inv_smul_smul, Set.mem_ofPred_eq] using exit_smul he π⁻¹ h
    · rintro ⟨p, h, rfl⟩
      exact exit_smul he π h
  have hn := congrArg Set.Nonempty es
  simp only [Set.image_nonempty] at hn
  change (∃ o, M.ExitsTo _ _ o) = (∃ o, M.ExitsTo _ _ o) at hn
  have ha : Accepts M (π • c) (π • w) ↔ Accepts M c w := by
    simp only [Accepts, Machine.faults_smul_iff he, Machine.diverges_smul_iff he, hn]
  by_cases h : Accepts M c w <;> simp only [collapse, ha, h, ↓reduceIte, Option.map, es]

theorem pull_equivariant (h : Natural (𝔸 := 𝔸) C) (he : M.Equivariant) :
    (pull M C).Equivariant := by
  intro π a w
  change collapse M (C (π • a)) (π • w) = _
  rw [h]
  exact collapse_smul he π (C a) w

theorem out_iff {d : Tree S.R X} (hn : ¬ N.Faults d w) :
    N.out d w = M.out c w ↔ ¬ M.Faults c w ∧
      (∀ o, N.ExitsTo d w o ↔ M.ExitsTo c w o) ∧ (N.Diverges d w ↔ M.Diverges c w) := by
  classical
  by_cases hf : M.Faults c w
  · simp [Machine.out, hn, hf]
  simp only [Machine.out, hn, hf, ↓reduceIte, Option.some.injEq, not_false_eq_true, true_and,
    Set.ext_iff, Set.mem_ofPred_eq, Machine.ExitsTo]
  constructor
  · intro h
    exact ⟨fun o => by simpa using h (some o), by simpa using h none⟩
  · rintro ⟨hx, hd⟩ (_ | o)
    · simpa using hd
    · simpa using hx o

theorem pull_op (a : S.Act) : Preserves M (pull M C) (Tree.op a) (C a) := by
  intro w hn
  obtain ⟨O, hs⟩ := Option.ne_none_iff_exists'.mp (mt Machine.faults_op_iff.mpr hn)
  obtain ⟨⟨hf, hd, _⟩, rfl⟩ := collapse_some.mp hs
  refine (out_iff hn).mpr ⟨hf, ?_, iff_of_false Machine.not_diverges_op hd⟩
  intro o
  simp only [Machine.exitsTo_op_iff, hs, Option.some.injEq, exists_eq_left', Set.mem_ofPred_eq]

theorem collapse_op {a : T.Act} {O} (h : M.step a w = some O) (hn : O.Nonempty) :
    collapse M (Tree.op a) w = some O := by
  have e : O = {o | M.ExitsTo (Tree.op a) w o} := by
    ext o
    simp [Machine.exitsTo_op_iff, h]
  rw [e] at hn
  exact collapse_some.mpr ⟨⟨by simp [Machine.faults_op_iff, h], Machine.not_diverges_op, hn⟩, e⟩

theorem collapse_return (x : X) (w : W) :
    collapse M (Tree.ret x) w = some {Res.mk ∅ (x, w)} := by
  refine collapse_some.mpr ⟨⟨M.not_faults_ret, M.not_diverges_ret,
    ⟨_, _, x, w, .ret x w, rfl⟩⟩, ?_⟩
  ext o
  simp [Machine.ExitsTo, Machine.exits_ret_iff]

variable {Sg : Sig} {I : Model 𝔸 Sg W}

theorem code_natural (F : Syntax I) : Natural (𝔸 := 𝔸) F.code := by
  rintro π ⟨f, a⟩
  change F.code ⟨f, π • a⟩ = π • F.code ⟨f, a⟩
  simp only [Syntax.code]
  cases F.body f with
  | none => exact (I.smul_act π f a).symm
  | some t => exact (t.den_smul π (PUnit.unit, a)).symm

end SSA.Ref.ImplementationMaps.Proofs
