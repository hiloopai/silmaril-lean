module

import all Silmaril.Logic.Lem.Shallow.Sized.Thms
import all Silmaril.Logic.Lem.Shallow.Sized.Check
meta import Lean.Util.CollectAxioms

/-! # Universal lengths in source, Lean and target goals -/

namespace Silmaril.Logic.Lem.Shallow.Sized.Tests
open Core
set_option maxRecDepth 12000

def input := lem_files% ["sizes.lem" =>
  "lemma p : forall f v. if (f : vector bool ''n -> bool) v then f v else true"]

noncomputable section

def hol := lem_standard% (lem_files% []) .hol with Standard.fullPredicates
def isa := lem_standard% (lem_files% []) .isabelle with Standard.fullPredicates
def hFile := lem_sizes% hol input
def iFile := lem_sizes% isa input
def h := lem_size_goal% hFile ["Sizes", "p"]
def i := lem_size_goal% iFile ["Sizes", "p"]

theorem repeated (n : Nat) (_ : TyEnv 0) (f : (Fin n → Bool) → Bool) (v : Fin n → Bool) :
    (if f v then f v else true) = true := by cases f v <;> rfl

theorem hol_all : h.SourceHolds hol ∧ h.Targets hol := by
  have hp := h.viaCurried hol repeated (by lem_rfl)
  exact ⟨(h.source_iff hol).mpr hp, (h.targets_iff hol).mpr hp⟩

theorem isa_all : i.SourceHolds isa ∧ i.Targets isa := by
  have hp := i.viaCurried isa repeated (by lem_rfl)
  exact ⟨(i.source_iff isa).mpr hp, (i.targets_iff isa).mpr hp⟩

example : hFile.claims = [h] ∧ iFile.claims = [i] := ⟨by lem_rfl, by lem_rfl⟩
example : h.body.params.sizes = ["n"] := by lem_rfl
example : (iFile.lookup ["Sizes", "other"]).isSome = false := by lem_rfl

-- An ordinary checked import, two independent lengths and a shared element type.
def lib := lem_files% ["lib.lem" => "let flip b = if b then false else true"]
def imports := lem_standard% lib .hol with Standard.fullPredicates
def flip := lem_export% imports.development ["Lib", "flip"] ⟨0, .arr .bool .bool⟩
theorem flip_false : flip.apply Fin.elim0 false = true := by lem_rfl

def client := lem_files% ["pair.lem" => "open import Lib
lemma both : forall f v w. if (f : vector 'a ''n -> vector 'a ''m -> bool) v w then true else flip (f v w)"]
def checked := lem_sizes% imports client
def both := lem_size_goal% checked ["Pair", "both"]
example : both.body.params.sizes = ["n", "m"] := by lem_rfl
example : both.body.params.types = ["a"] := by lem_rfl

theorem pair (n m : Nat) (δ : TyEnv 1)
    (f : (Fin n → (δ 0).carrier) → (Fin m → (δ 0).carrier) → Bool) (v : Fin n → (δ 0).carrier)
    (w : Fin m → (δ 0).carrier) : (if f v w then true else flip.apply Fin.elim0 (f v w)) = true := by
  cases f v w
  · exact flip_false
  · rfl

theorem pair_targets : both.Targets imports :=
  (both.targets_iff imports).mpr (both.viaCurried imports pair (by lem_rfl))

-- Resolution of a numeric family uses the entire caller domain.
-- This test checks the import and the matrix without asserting its truth.
def indexed := lem_files% ["lib.lem" =>
  "val keep : forall 'a ''k. vector 'a ''k -> vector 'a ''k let keep x = x"]
def base := lem_standard% indexed .hol with Standard.fullPredicates
def forward := lem_files% ["forward.lem" => "open import Lib
lemma pass : forall f v. if (f : vector 'a ''n -> bool) v then f (keep v) else true"]
def forwarding := lem_sizes% base forward
example : forwarding.claims.map Claim.key = [["Forward", "pass"]] := by lem_rfl

-- Well-typed does not imply true, even at zero length.
def counter := lem_sizes% isa (lem_files% ["no.lem" => "lemma bad : forall f v. (f : vector bool ''n -> bool) v"])
def bad := lem_size_goal% counter ["No", "bad"]
theorem refuted : ¬ bad.Targets isa := by
  intro hp
  have e : bad.curried isa = (∀ (n : Nat) (_ : TyEnv 0) (f : (Fin n → Bool) → Bool) v, f v = true) := by lem_rfl
  have claim := e.mp ((bad.curried_eq isa).mpr ((bad.targets_iff isa).mp hp))
  exact Bool.noConfusion (claim 0 Fin.elim0 (fun _ => false) Fin.elim0)

def split := lem_files% ["split.lem" => "lemma {hol} h : forall f v. (f : vector bool ''n -> bool) v
theorem {isabelle} i : forall f v. (f : vector bool ''m -> bool) v"]
example : (lem_sizes% hol split).claims.map Claim.key = [["Split", "h"]] := by lem_rfl
example : (lem_sizes% isa split).claims.map Claim.key = [["Split", "i"]] := by lem_rfl

def unsafeIndex := lem_files% ["bad.lem" => "lemma bad : forall v. (v : vector bool ''n).[0]"]
def conflict := lem_files% ["bad.lem" => "lemma bad : forall f v. (f : vector bool ''n -> bool) (v : vector bool ''m)"]
def extra := lem_files% ["bad.lem" => "lemma bad : forall f v x. (f : vector bool ''n -> bool) v"]
def duplicate := lem_files% ["bad.lem" => "lemma bad : forall f v v. (f : vector bool ''n -> bool) v"]

theorem bounds : (checkFile hol unsafeIndex).toOption.isSome = false := by lem_rfl
theorem independent : (checkFile isa conflict).toOption.isSome = false := by lem_rfl
example : (checkFile hol extra).toOption.isSome = false := by lem_rfl
example : (checkFile hol duplicate).toOption.isSome = false := by lem_rfl
example : (checkFile isa client).toOption.isSome = false := by lem_rfl
example : (checkFile isa lib).toOption.isSome = false := by lem_rfl

end

run_cmd do
  for n in [``File.origin, ``File.claimed, ``Claim.models_iff, ``Claim.entails_iff, ``Claim.ground_iff, ``hol_all, ``isa_all,
      ``pair_targets, ``forwarding, ``refuted, ``bounds, ``independent] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Shallow.Sized.Tests
