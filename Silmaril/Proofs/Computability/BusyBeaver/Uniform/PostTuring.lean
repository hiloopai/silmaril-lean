module

public import Silmaril.Computability.BusyBeaver.Uniform.Defs
public import Silmaril.Computability.BusyBeaver.Composition.Compiler.Defs
import Silmaril.Proofs.Computability.BusyBeaver.Uniform.Evaluation
import Silmaril.Proofs.Computability.BusyBeaver.Composition.BlankMachine
import Silmaril.Proofs.Computability.BusyBeaver.Composition.FiniteSupport
import Silmaril.Proofs.Computability.BusyBeaver.Composition.Indexing
import Silmaril.Proofs.Computability.BusyBeaver.Composition.Simulation

public section

namespace Silmaril.Computability.BusyBeaver.TableCode.Proofs

open Turing
open Composition.Compiler hiding encode decode

private theorem mk₁_trailing_blank {A : Type} [Inhabited A] (xs : List A) :
    Tape.mk₁ (xs ++ [default]) = Tape.mk₁ xs := by
  have h : ListBlank.mk (xs ++ [default]) = ListBlank.mk xs :=
    Quotient.sound' (Or.inr ⟨1, rfl⟩)
  exact congrArg (Tape.mk' (ListBlank.mk [])) h

private theorem view_init (p : TableCode) (q : Nat) (xs : List Nat) :
    p.view (init q xs) =
      (Fin.ofNat (p.1 + 1) q, Tape.mk₁ (xs.map (Fin.ofNat (p.2.1 + 1)))) := by
  cases xs <;> rfl

private theorem idx_of_val {n : Nat} (i : Fin (n + 1)) : Fin.ofNat (n + 1) i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

/-- A fixed, finitely supported TM0 table has a numerical body and entry state that work
for every input word. Only existence of this fixed table is needed for the reduction. -/
theorem tm0_body {A L : Type} [Inhabited A] [Inhabited L] [Fintype A]
    (m : TM0.Machine A L) (S : Finset L) (hs : TM0.Supports m ↑S) :
    ∃ (b : TableCode) (q : Nat) (symbol : A → Nat), q < b.1 + 1 ∧
      (∀ a, symbol a < b.2.1 + 1) ∧
      ∀ xs : List A,
        (∃ n, b.runFrom (init q (xs.map symbol ++ [0])) n = none) ↔ (TM0.eval m xs).Dom := by
  classical
  let ls := S.toList
  let states := controls ls
  let symbols := (Finset.univ : Finset A).toList
  let raw := blankMachine m (default : A)
  let program := indexed raw states symbols
  let b := TableCode.encode program
  let entry := Composition.Compiler.encode states (.read default)
  let symbol := Composition.Compiler.encode symbols
  have hls : TM0.Supports m {l | l ∈ ls} := by
    refine ⟨Finset.mem_toList.mpr hs.1, fun h hl =>
      Finset.mem_toList.mpr (hs.2 h (Finset.mem_toList.mp hl))⟩
  have symMem (a : A) : a ∈ default :: symbols :=
    List.mem_cons_of_mem _ (Finset.mem_toList.mpr (Finset.mem_univ a))
  have closed := Composition.Compiler.Proofs.controls_closed m ls hls (default : A)
  have entryMem : .read default ∈ default :: states :=
    List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_, by exact hls.1, by simp⟩)
  have entryExact : Composition.Compiler.decode states entry = .read default :=
    Composition.Compiler.Proofs.decode_encode _ _ entryMem
  have symbolExact (a : A) : Composition.Compiler.decode symbols (symbol a) = a :=
    Composition.Compiler.Proofs.decode_encode _ _ (symMem a)
  refine ⟨b, entry.val, fun a => (symbol a).val, entry.isLt, fun a => (symbol a).isLt, ?_⟩
  intro xs
  let c : Config (Fin (states.length + 1)) (Fin (symbols.length + 1)) :=
    ⟨entry, 0, Tape.mk₁ (xs.map symbol)⟩
  have tapeExact :
      (c.tape.map ⟨Composition.Compiler.decode symbols, rfl⟩) = (Tape.mk₁ xs : Tape A) := by
    change (Tape.mk₁ (xs.map symbol)).map ⟨Composition.Compiler.decode symbols, rfl⟩ = _
    rw [Tape.map_mk₁]
    congr 1
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [symbolExact, ih]
  have hcfg : decodeConfig states symbols c = boundary (TM0.init xs) 0 := by
    change Config.mk (Composition.Compiler.decode states entry) 0 (c.tape.map ⟨Composition.Compiler.decode symbols, rfl⟩) =
      Config.mk (.read (default : L)) 0 (Tape.mk₁ xs)
    rw [entryExact, tapeExact]
  have encodedWord :
      ((xs.map (fun a => (symbol a).val)) ++ [0]).map (Fin.ofNat (symbols.length + 1)) =
        xs.map symbol ++ [default] := by
    have he : (fun a : A => Fin.ofNat (symbols.length + 1) (symbol a).val) = symbol :=
      funext fun a => idx_of_val (symbol a)
    rw [List.map_append, List.map_map]
    change List.map (fun a => Fin.ofNat (symbols.length + 1) (symbol a).val) xs ++
      [Fin.ofNat (symbols.length + 1) 0] = _
    rw [he]
    rfl
  have hview :
      b.view (init entry.val (xs.map (fun a => (symbol a).val) ++ [0])) = (c.state, c.tape) :=
    (view_init b _ _).trans (Prod.ext (idx_of_val entry)
      ((congrArg Tape.mk₁ encodedWord).trans (mk₁_trailing_blank _)))
  have hr (n : Nat) :
      b.runFrom (init entry.val (xs.map (fun a => (symbol a).val) ++ [0])) n = none ↔
        raw.runFrom n (boundary (TM0.init xs) 0) = none := by
    have h1 := runFrom_none b _ c hview n
    have h2 := Composition.Compiler.Proofs.indexed_runFrom raw states symbols closed symMem n c
    rw [hcfg] at h2
    have hm : b.machine = indexedMachine raw states symbols := encode_machine program
    rw [hm] at h1
    refine h1.trans ?_
    rw [← h2]
    exact Option.map_eq_none_iff.symm
  refine (exists_congr hr).trans ?_
  rw [← Composition.Proofs.haltTimeFrom_dom_iff_runFrom_none]
  exact Composition.Compiler.Proofs.boundary_dom m default xs

end Silmaril.Computability.BusyBeaver.TableCode.Proofs
