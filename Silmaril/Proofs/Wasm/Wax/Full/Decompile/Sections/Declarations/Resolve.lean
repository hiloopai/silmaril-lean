module

public import Silmaril.Wasm.Wax.Full.Decompile.Sections.Declarations.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.Loops
import Silmaril.Wasm.Wax.Full.Decompile.Literal.Thms

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Sections.Declarations
open Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobal (Row memory)

variable (ms : List Row) (gs : List (Option String × Cell))

private theorem okBind {α β : Type} (x : α) (f : α → Except String β) :
    (Except.ok x >>= f) = f x := rfl

private theorem expand : SugarExpand.expandChecked (text ms gs) = .ok (text ms gs) := by
  have h : SugarExpand.check.checkFields (text ms gs).fields = .ok () := by
    induction ms with
    | nil => induction gs with
      | nil => with_unfolding_all rfl
      | cons g gs ih => exact ih
    | cons m ms ih => exact ih
  simp only [SugarExpand.expandChecked, SugarExpand.check, h, okBind]
  simp [SugarExpand.expand, text, SugarExpand.field, memory, symbolic, Function.comp_def]
  rfl

private theorem prepared : Resolve.prepared {} (text ms gs) = text ms gs := by
  unfold Resolve.prepared Resolve.declareRefs
  simp [text, memory, symbolic, Resolve.fieldImports]
  rw [skip] <;> try { intros; rfl }
  have href (s : String) : Resolve.refFuncs [.const (.i32 s)] = [] := by with_unfolding_all rfl
  intros; simp [href]

private theorem spaces : Resolve.spaces (text ms gs).fields =
    .ok { memories := (ms.map Prod.fst).toArray, globals := (gs.map Prod.fst).toArray } := by
  let mem (s : Resolve.Env) (r : Row) := {s with memories := s.memories.push r.1}
  let glob (s : Resolve.Env) (r : Option String × Cell) := {s with globals := s.globals.push r.1}
  have am (s : Resolve.Env) : ms.foldl mem s =
      {s with memories := s.memories ++ (ms.map Prod.fst).toArray} := by
    induction ms generalizing s with
    | nil => simp
    | cons r ms ih => rw [List.foldl_cons, ih]; simp [mem]
  have ag (s : Resolve.Env) : gs.foldl glob s =
      {s with globals := s.globals ++ (gs.map Prod.fst).toArray} := by
    induction gs generalizing s with
    | nil => simp
    | cons r gs ih => rw [List.foldl_cons, ih]; simp [glob]
  simp only [Resolve.spaces, text]
  rw [loops mem glob] <;> try { intros; rfl }
  rw [am, ag]; simp; rfl

private theorem explicit (e : Resolve.Env) :
    Resolve.explicitTypes e (text ms gs).fields = .ok ([], [], []) := by
  simp only [Resolve.explicitTypes, text]
  rw [skip] <;> intros <;> rfl

private theorem noStart :
    (text ms gs).fields.findSome? (fun | .start f => some f | _ => none) = none := by
  induction ms with
  | nil => induction gs with
    | nil => rfl
    | cons g gs ih => exact ih
  | cons r ms ih => exact ih

private theorem foldFirst {α β γ : Type} (xs : List α) (f : γ → γ) (z : β × γ) :
    (xs.foldl (fun s _ => (s.1, f s.2)) z).1 = z.1 := by
  induction xs generalizing z with
  | nil => rfl
  | cons r xs ih => exact ih (z.1, f z.2)

private theorem initializer (env : Resolve.Env) (b : BitVec 32) :
    Resolve.constExpr env [.const (.i32 (Literal.intSpelling b))] = pure [.const (.i32 ⟨b⟩)] := by
  have bits : b.toNat.toUInt32 = (⟨b⟩ : UInt32) := by
    apply UInt32.toNat_inj.mp
    simp [Nat.toUInt32]
  have hc : Resolve.const (.i32 (Literal.intSpelling b)) = .ok (.i32 b.toNat.toUInt32) := by
    simp [Resolve.const, Literal.intBits_intSpelling (by decide) b, bind, Except.bind, pure, Except.pure]
  simp only [Resolve.constExpr, Resolve.instrs, Resolve.instr, Resolve.plain, hc, bits]
  rfl

private def target (g : Cell) : Target.Global :=
  ⟨⟨g.isMut, .i32⟩, [.const (.i32 ⟨g.bits⟩)]⟩

private def decl (x : Option String × Cell) : Target.Text.GlobalType × List Target.TInstr :=
  (⟨x.2.isMut, .i32⟩, [.const (.i32 (Literal.intSpelling x.2.bits))])

private theorem globalPass (env : Resolve.Env) :
    (gs.map decl).mapM (m := Resolve.MM) (fun (g, i) => do
      pure ({ type := ⟨g.mutable, ← Resolve.lift (Resolve.valType env g.typ)⟩,
              init := ← Resolve.constExpr env i } : Target.Global)) =
    pure (gs.map fun x => target x.2) := by
  induction gs with
  | nil => rfl
  | cons x gs ih =>
    have hv : Resolve.lift (Resolve.valType env .i32) = pure .i32 := rfl
    simp only [List.map_cons, List.mapM_cons, ih, decl, hv, initializer, pure_bind, target]

private abbrev Counts := List (Target.ExternKind × Nat)

private theorem resolved :
    (Resolve.module_ {} (text ms gs)).map (·.payload) =
      .ok { memories := ms.map fun r => Bridge.toTargetMem r.2
            globals := gs.map fun r => target r.2 } := by
  have hn {α β : Type} (xs : List α) : xs.filterMap (fun _ => (none : Option β)) = [] := by simp
  have hm : ms.filterMap (fun r => some (Bridge.toTargetMem r.2)) =
      ms.map (fun r => Bridge.toTargetMem r.2) := by simp
  have hg : gs.filterMap (fun r => some (decl r)) = gs.map decl := by simp
  unfold Resolve.module_
  simp only [expand, okBind, prepared, spaces, explicit]
  erw [noStart ms gs]
  simp only [text, Resolve.funcDecls, List.flatMap_append, List.flatMap_map, List.filterMap_append,
    List.filterMap_map, Function.comp_def, memory, symbolic, emptyMap, List.nil_append, hn, hm,
    List.append_nil, List.zipIdx_nil, List.forIn_nil, List.mapM_nil, pure_bind]
  unfold decl at hg
  rw [hg]
  erw [globalPass gs]
  -- Exports, elements, then data. The counts may change even when the emitted lists stay empty.
  conv =>
    pattern forIn (ms.map memory ++ _) _ _
    tactic =>
      rw [loops (fun (s : List Target.Export × Counts) _ => (s.1, Resolve.bump s.2 .memory))
        (fun s _ => (s.1, Resolve.bump s.2 .global))] <;> intros <;> rfl
  conv =>
    pattern forIn (ms.map memory ++ _) _ _
    tactic => rw [skip] <;> intros <;> rfl
  conv =>
    pattern forIn (ms.map memory ++ _) _ _
    tactic =>
      rw [loops (fun (s : List Target.Data × Nat) _ => (s.1, s.2 + 1)) (fun s _ => s)] <;> intros <;> rfl
  have still (z : List Target.Data × Nat) : gs.foldl (fun s _ => s) z = z := by simp
  simp only [pure_bind, still, foldFirst gs (fun cs => Resolve.bump cs .global),
    foldFirst ms (fun cs => Resolve.bump cs .memory), foldFirst ms (fun i : Nat => i + 1)]
  with_unfolding_all rfl

private theorem embed :
    Bridge.mapRes Bridge.toTargetGlobal ((gs.map Prod.snd).map Cell.global) =
      .ok (gs.map fun r => target r.2) := by
  induction gs with
  | nil => rfl
  | cons r gs ih =>
    have h : Bridge.toTargetGlobal r.2.global = .ok (target r.2) := by
      obtain ⟨n, m, b⟩ := r; cases m <;> with_unfolding_all rfl
    rw [List.map_cons, List.map_cons, Bridge.mapRes, h, ih]; rfl

public theorem resolve : ∃ o, Resolve.module_ {} (text ms gs) = .ok o ∧
    Bridge.toTarget (core (ms.map Prod.snd) (gs.map Prod.snd)) = .ok o.payload := by
  have h := resolved ms gs
  cases ho : Resolve.module_ {} (text ms gs) with
  | error e => rw [ho] at h; contradiction
  | ok o =>
    rw [ho] at h
    refine ⟨o, rfl, ?_⟩
    have he := Except.ok.inj h
    dsimp only at he
    rw [he]
    simp only [Bridge.toTarget, Bridge.toTargetModule, core, embed]
    simp only [List.map_map, Function.comp_def]
    with_unfolding_all rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations
