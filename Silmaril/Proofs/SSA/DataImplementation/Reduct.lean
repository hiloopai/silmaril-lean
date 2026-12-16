module

public import Silmaril.SSA.DataImplementation.Reduct.Defs

public section

namespace SSA.Ref.DataImplementation.Values.Proofs

open Nom Machine ImplementationMaps

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S T : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {F : Image S T} {I : Model 𝔸 S W} {J : Model 𝔸 T W}
  (V : Values F I J) (C : Calls F J)

private theorem tree_smul {A B} (c : Call J A B) (π : FinPerm 𝔸) (x : J.ty A) :
    c.tree (π • x) = π • c.tree x := by
  cases c with
  | keep f => exact (J.smul_act π f x).symm
  | code t => exact (RTm.den_smul π t ((), x)).symm

theorem natural : Natural (𝔸 := 𝔸) (V.code C) := by
  rintro π ⟨f, a⟩
  change S.EOp at f
  change I.ty (S.esrc f) at a
  change recode (V.ty (S.etrg f)) ((C f).tree ((V.ty (S.esrc f)).symm (π • a))) =
    π • recode (V.ty (S.etrg f)) ((C f).tree ((V.ty (S.esrc f)).symm a))
  rw [inv_smul _ (V.ty_smul _) π, tree_smul, recode_smul _ _ (V.ty_smul _) π]

theorem full_natural : Natural (𝔸 := 𝔸) (V.fullCode C) := by
  rintro π ⟨f | k, p⟩
  · exact natural V C π ⟨f, p⟩
  · exact ghost_smul V k p π

theorem nonempty {a w O} (h : (V.machine C).step a w = some O) : O.Nonempty := by
  exact pull_nonempty h

theorem equivariant_machine (hm : J.mach.Equivariant) : (V.machine C).Equivariant := by
  exact pull_equivariant (natural V C) (withGhost_equivariant hm)

theorem noInvent (hi : J.mach.NoInvent) (hw : NomSepAlg.W1 𝔸 W) :
    (V.machine C).NoInvent := by
  exact pull_noInvent (natural V C) (withGhost_noInvent hi hw)

variable (red : I.mach = V.machine C) (hm : J.mach.Equivariant)

include red hm in
theorem primitive (a : I.sig.Act) : Preserves J.M I.M (Tree.op a) (V.fullCode C a) := by
  rcases a with ⟨f | k, p⟩
  · intro w safe
    obtain ⟨O, hs⟩ := Option.ne_none_iff_exists'.mp (mt faults_op_iff.mpr safe)
    have e : I.mach.step ⟨f, p⟩ w = some O := hs
    rw [red] at e
    have eq : collapse J.M (V.fullCode C ⟨.inl f, p⟩) w = some O := e
    obtain ⟨⟨hf, hd, _⟩, rfl⟩ := collapse_some.mp eq
    refine (out_iff safe).mpr ⟨hf, fun o => ?_, iff_of_false not_diverges_op hd⟩
    simp only [exitsTo_op_iff, hs, Option.some.injEq, exists_eq_left', Set.mem_ofPred_eq]
  · exact ghost_preserves V (withGhost_equivariant hm) k p

include red hm in
theorem tree_out (hi : J.mach.NoInvent) (hw : NomSepAlg.W1 𝔸 W)
    {X : Type} [Nominal 𝔸 X] {c : I.T X} {s : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) c)
    {w : W} (safe : ¬ I.M.Faults c w) :
    I.M.out c w = J.M.out (expand (V.fullCode C) c) w := by
  exact expansion (withGhost_equivariant (red.symm ▸ equivariant_machine V C hm))
    (withGhost_equivariant hm) (withGhost_noInvent (red.symm ▸ noInvent V C hi hw) hw)
    (withGhost_noInvent hi hw) (full_natural V C) (primitive V C red hm) hs w safe

include hm in
theorem step (f : S.EOp) (x : J.ty (F.ty (S.esrc f))) (w : W) :
    (V.machine C).step ⟨f, V.ty (S.esrc f) x⟩ w =
      (collapse J.M ((C f).tree x) w).map (fun O => onExit (V.ty (S.etrg f)) (V.ty_smul _) '' O) := by
  change collapse J.M (recode (V.ty (S.etrg f))
    ((C f).tree ((V.ty (S.esrc f)).symm (V.ty (S.esrc f) x)))) w = _
  rw [Equiv.symm_apply_apply]
  exact recode_collapse _ _ (V.ty_smul _) (withGhost_equivariant hm)

theorem collapse_keep (f : T.EOp) (x : J.ty (T.esrc f)) (w : W)
    (h0 : J.mach.step ⟨f, x⟩ w ≠ some ∅) :
    collapse J.M ((Call.keep (J := J) f).tree x) w = J.mach.step ⟨f, x⟩ w := by
  cases h : J.mach.step ⟨f, x⟩ w with
  | some O =>
    exact collapse_op (M := J.M) (a := ⟨.inl f, x⟩) h
      (Set.nonempty_iff_ne_empty.mpr (fun eq => h0 (h.trans (congrArg some eq))))
  | none => exact collapse_none.mpr (.inl (faults_op_iff.mpr h))

end SSA.Ref.DataImplementation.Values.Proofs
