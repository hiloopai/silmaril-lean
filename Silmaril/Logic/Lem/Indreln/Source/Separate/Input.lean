module

public import Silmaril.Logic.Lem.Indreln.Source.Separate.Layout

/-! # Connecting an earlier witness and checker to their actual symbols -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Separate

open Core Generation
open Elaboration (Scope Frame World Key)
open Adapter (Results bundleTy bundle)

variable {T : TypeModel}

def unpack : {n : Nat} → (ts : Ctx 0 n) →
    @Val 0 T Fin.elim0 (bundleTy ts) → @Env 0 n T Fin.elim0 ts
  | 0, _, _ => fun i => i.elim0
  | _+1, ts, v => (Datatype.Payload.equiv Fin.elim0 ts).symm v

theorem unpack_bundle (R : Results T) {n} (ts : Ctx 0 n) (xs : @Env 0 n T Fin.elim0 ts) :
    unpack ts (bundle R Fin.elim0 ts xs) = xs := by
  cases n with
  | zero => exact funext fun i => i.elim0
  | succ _ => exact Equiv.symm_apply_apply _ xs

abbrev SymbolAt (w : Frame) (k : Key) (a : Ty 0) :=
  {c : w.frag.Const ⟨0, a⟩ // w.lookup k = some ⟨_, c⟩}

def symbol? (w : Frame) (k : Key) (a : Ty 0) : Option (SymbolAt w k a) :=
  match eq : w.lookup k with
  | none => none
  | some ⟨t, c⟩ => if h : t = ⟨0, a⟩ then some ⟨h ▸ c, by cases h; exact eq⟩ else none

variable (f : Family) (i : f.Id)

structure Pair (w : Frame) where
  pred : SymbolAt w (f.path ++ [(f.member i).name]) (predicateTypes f.sig i)
  check : SymbolAt w (f.path ++ [(f.member i).checker]) (f.chk i)

/-- Both unqualified resolutions and the nominal type must still refer
to this path. All three entries must carry the earlier request. -/
def Member.requested (u : Member) (s : Scope) (x : String) : Bool :=
  match s.visible.symbols.sources.lookup (s.key x) with
  | some (.relations _ rs _) => rs.any fun r => decide (u.matches r)
  | _ => false

def Visible (s : Scope) : Prop :=
  let u := f.member i
  f.path = s.path ∧ s.visible.values.lookup u.name = some (s.key u.name) ∧
    s.visible.values.lookup u.checker = some (s.key u.checker) ∧
    s.visible.typeAt [u.witness] = some (Adapter.nullary s.path u.witness) ∧
    u.requested s u.name ∧ u.requested s u.checker ∧ u.requested s u.witness

instance (s) : Decidable (Visible f i s) := by unfold Visible; infer_instance

def prior? (w : Frame) (s : Scope) : Option { _p : Pair f i w // Visible f i s } := do
  if h : Visible f i s then
    let p ← symbol? w _ (predicateTypes f.sig i)
    let c ← symbol? w _ (f.chk i)
    return ⟨⟨p, c⟩, h⟩
  else none

variable {f i}

def decode (C : f.Codec T) (i : f.Id) (p : @Val 0 T Fin.elim0 (predicateTypes f.sig i))
    (c : @Val 0 T Fin.elim0 (f.chk i)) : Input T f.sig f.shape i where
  pred := Curried.uncurry Fin.elim0 (f.sig i).types .bool p
  read v := ((C.results.maybeAt Fin.elim0 _).symm (c (C.value i v))).map (unpack (f.sig i).types)

def Pair.input {w : Frame} (p : Pair f i w) (ht : w.types = T) (C : f.Codec T) : Input T f.sig f.shape i :=
  decode C i (w.runtimeAt ht _ p.pred.val Fin.elim0) (w.runtimeAt ht _ p.check.val Fin.elim0)

/-- Canonical keys and interpretations survive *any* later extension,
including an intervening value, claim, module, inline replacement or file. -/
def Pair.after {w v : World} (p : Pair f i w.frame) (e : Elaboration.Extension w v) : Pair f i v.frame :=
  ⟨⟨_, e.lookup p.pred.property⟩, ⟨_, e.lookup p.check.property⟩⟩

end Silmaril.Logic.Lem.Indreln.Source.Separate
