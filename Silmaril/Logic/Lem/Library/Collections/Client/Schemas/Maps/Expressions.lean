module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Finite

/-! # Source universal tests and the ordinary left fold -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps
open Core Elaboration Literals
variable {w : World} (i : Input w)
abbrev Full := @Sugar.Full (types i.base) _ i.model

def fullAt {D : TypeModel} (e : w.types = D) (s : @Sugar.Full w.types _ w.runtime) :
    @Sugar.Full D _ (w.runtimeAt e) :=
  ⟨(letI := w.types; s.hom), by cases e; let _ := w.types; exact s.agrees⟩

def full? {n} (r : Ref w.frag n) : Option (Full i) :=
  (Recursion.Ranked.full w ⟨_, r.sym, fun _ => .bool⟩).map (fullAt i.same)

abbrev baseCtx : Ctx 0 0 := Fin.elim0
abbrev tests := (baseCtx.push .nat).push .bool

def every {n d} {Γ : Ctx n d} {a : Ty n} (Q : Full i) (u : Term w.frag (Γ.push a) .bool) :
    Term w.frag Γ .bool :=
  letI := types i.base
  .app (Q.all a) (.lam (Pattern.branch i.L.data (.bool true) u (.bool true)))

theorem every_eval {n d} {Γ : Ctx n d} {a : Ty n} (δ : TyEnv n)
    (ρ : @Env _ _ (types i.base) δ Γ) (Q : Full i) (u : Term w.frag (Γ.push a) .bool) :
    letI := types i.base
    (every i Q u).eval i.model δ ρ = true ↔ ∀ x, u.eval i.model δ (ρ.push x) = true := by
  let _ := types i.base
  simp only [every, Term.eval, Sugar.eval_branch, ↓reduceIte]
  exact Sugar.eval_all δ ρ Q _

def polar (b : Bool) (x : Term w.frag tests .bool) : Term w.frag tests .bool :=
  letI := types i.base
  if b then i.L.neg x else x

/-- All claims use either polarity of the value, with a further
negation in the definition of any. The second conjunct is arbitrary. -/
def universalTest (Q : Full i) (a b : Bool) (rest : Term w.frag tests .bool) : Closed w .bool :=
  letI := types i.base
  every i Q (a := .nat) (every i Q (a := .bool)
    (Pattern.branch i.L.data (polar i a (polar i b (.var 0))) rest (.bool false)))

abbrev pairTy := Ty.prod (n := 0) .nat .bool
abbrev tab := mapTy (n := 0) .nat .bool
abbrev foldCtx := (baseCtx.push tab).push pairTy
abbrev Fold (w : World) := Library.Lists.Fold.Resolved w .left

/-- Retain both arms of the irrefutable parameter pattern. The test
and dictionary need no evaluation because both arms insert the pair. -/
def step (s : Slot i .mapInsert) (condition dict : Term w.frag foldCtx .bool) :
    Closed w (.arr tab (.arr pairTy tab)) :=
  letI := types i.base
  let p : Term w.frag foldCtx (.prod tab pairTy) := lem_app% ((Data.pair _ _).map i.L.data.hom) [.var 1, .var 0]
  let kv := Term.app ((Data.snd _ _).map i.L.data.hom) p
  let next := lem_app% (insert s.val .nat .bool) [dict,
    .app ((Data.fst _ _).map i.L.data.hom) kv, .app ((Data.snd _ _).map i.L.data.hom) kv,
    .app ((Data.fst _ _).map i.L.data.hom) p]
  .lam (.lam (Pattern.branch i.L.data condition next next))

def folded (f : Fold w) (s : Slot i .mapInsert) (condition dict : Term w.frag foldCtx .bool)
    (z : Table i .bool) (xs : List (Atom i pairTy)) : Closed w tab :=
  letI := types i.base
  let g : Ref w.frag 0 := ⟨_, f.val.sym, args₂ tab pairTy⟩
  lem_app% (g.term rfl) [step i s condition dict, z.term, i.L.literal pairTy (xs.map Read.term)]

def updates (xs : List (Nat × Bool)) (m : Finite Bool) : Finite Bool :=
  xs.foldl (fun acc p => acc.insert p.1 p.2) m

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps
