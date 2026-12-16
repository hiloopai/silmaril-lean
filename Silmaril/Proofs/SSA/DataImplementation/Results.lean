module

public import Silmaril.SSA.DataImplementation.Results.Defs

public section

namespace SSA.Ref.DataImplementation.Proofs

open Nom Machine ImplementationMaps

variable {X Y Z : Type} {S : ActSig} (e : X ≃ Y) (c : Tree S.R X)

theorem recode_inv : recode e.symm (recode e c) = c := by
  simp only [recode, Tree.bind_assoc, Tree.ret_bind, e.symm_apply_apply, Tree.bind_ret]

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 X] [Nominal 𝔸 Y]
  (he : ∀ (π : FinPerm 𝔸) x, e (π • x) = π • e x)

theorem onExit_mk (B : Finset 𝔸) (x : X) (w : W) :
    onExit e he (Res.mk B (x, w)) = Res.mk B (e x, w) := by
  rfl

theorem onExit_inv (o : Res 𝔸 (X × W)) :
    onExit e.symm (Values.inv_smul e he) (onExit e he o) = o := by
  induction o using Res.ind with
  | _ B p => cases p; rw [onExit_mk, onExit_mk, e.symm_apply_apply]

theorem onOut_inv (o : Option (Set (Option (Res 𝔸 (X × W))))) :
    onOut e.symm (Values.inv_smul e he) (onOut e he o) = o := by
  cases o with
  | none => rfl
  | some O =>
    simp only [onOut, Option.map_some, Set.image_image]
    have h (z : Option (Res 𝔸 (X × W))) :
        (z.map (onExit e he)).map (onExit e.symm (Values.inv_smul e he)) = z := by
      cases z <;> simp only [Option.map_none, Option.map_some, onExit_inv]
    simp only [h, Set.image_id']

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {w : W}

include he in
omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem recode_smul (π : FinPerm 𝔸) : recode e (π • c) = π • recode e c := by
  simp only [recode, Tree.smul_bind, Tree.smul_ret, he, smul_inv_smul]

include he in
omit [DecidableEq 𝔸] [Infinite 𝔸] in
private theorem fs :
    FunSupports (↑(∅ : Finset 𝔸) : Set 𝔸) (fun x => Tree.ret (R := S.R) (e x)) := by
  intro π _ x
  simp only [he, Tree.smul_ret]

include he in
private theorem exits {B x v} (h : M.Exits c w B x v) :
    M.Exits (recode e c) w B (e x) v := by
  simpa only [Finset.union_empty, recode] using
    h.bind (fs e he) (Finset.disjoint_empty_right _) (Exits.ret _ _)

include he in
theorem recode_exits {B x v} :
    M.Exits (recode e c) w B (e x) v ↔ M.Exits c w B x v := by
  refine ⟨fun h => ?_, exits e c he⟩
  simpa only [recode_inv, e.symm_apply_apply] using exits e.symm _ (Values.inv_smul e he) h

theorem exits_image :
    {o | M.ExitsTo (recode e c) w o} = onExit e he '' {o | M.ExitsTo c w o} := by
  ext o
  constructor
  · rintro ⟨B, y, v, h, rfl⟩
    obtain ⟨x, rfl⟩ := e.surjective y
    exact ⟨_, ⟨B, x, v, (recode_exits e c he).mp h, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨B, x, v, h, rfl⟩, rfl⟩
    exact ⟨B, e x, v, exits e c he h, rfl⟩

include he in
theorem recode_faults (hm : M.Equivariant) : M.Faults (recode e c) w ↔ M.Faults c w := by
  refine ⟨fun h => ?_, Halts.bind_left hm hm.fault (fs e he)⟩
  rw [← recode_inv e c]
  exact Halts.bind_left hm hm.fault (fs e.symm (Values.inv_smul e he)) h

include he in
theorem recode_diverges (hm : M.Equivariant) : M.Diverges (recode e c) w ↔ M.Diverges c w := by
  refine ⟨fun h => ?_, Diverges.bind_left hm (fs e he)⟩
  rw [← recode_inv e c]
  exact Diverges.bind_left hm (fs e.symm (Values.inv_smul e he)) h

theorem recode_out (hm : M.Equivariant) :
    M.out (recode e c) w = onOut e he (M.out c w) := by
  classical
  unfold Machine.out onOut
  rw [recode_faults e c he hm, recode_diverges e c he hm]
  split
  · rfl
  · apply congrArg some
    ext o
    constructor
    · rintro (⟨B, y, v, h, rfl⟩ | ⟨d, rfl⟩)
      · obtain ⟨x, rfl⟩ := e.surjective y
        exact ⟨_, .inl ⟨B, x, v, (recode_exits e c he).mp h, rfl⟩, rfl⟩
      · exact ⟨none, .inr ⟨d, rfl⟩, rfl⟩
    · rintro ⟨_, (⟨B, x, v, h, rfl⟩ | ⟨d, rfl⟩), rfl⟩
      · exact .inl ⟨B, e x, v, exits e c he h, rfl⟩
      · exact .inr ⟨d, rfl⟩

theorem recode_collapse (hm : M.Equivariant) :
    collapse M (recode e c) w = (collapse M c w).map (fun O => onExit e he '' O) := by
  have h : Accepts M (recode e c) w ↔ Accepts M c w := by
    unfold Accepts
    rw [recode_faults e c he hm, recode_diverges e c he hm]
    change _ ∧ _ ∧ {o | M.ExitsTo (recode e c) w o}.Nonempty ↔ _
    rw [exits_image e c he, Set.image_nonempty]
    rfl
  unfold collapse
  rw [h, exits_image e c he]
  split <;> rfl

end SSA.Ref.DataImplementation.Proofs
