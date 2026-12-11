module

public import Silmaril.Logic.Lem.Recursion.Spine.Mutual.Check
public import Silmaril.Logic.Lem.Recursion.Spine.Mutual.Equations

/-! # A composable installer for curried list clauses -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Mutual
open Core Elaboration
open Recursion.Clauses.Written (Lexicon designated)
variable {t : Surface.Target} {w : World} {s : Scope} {bs : List Source.Binding}

def Origin.frame (o : Origin w s t bs) (Y : @Model w.types o.S.fragment) : Elaboration.Frame :=
  (w.install (o.slots.batch o.S Y (fun [_] => o.code.model w.model))).frame

/-- The policy specifies the simultaneous table by the original equations. -/
def rules (t : Surface.Target) : Elaboration.Rules where
  target := t
  declaration u s d pub v := match d.val with
    | .value (.recursive ts bs) =>
      selected t ts ∧ pub = {values := names bs} ∧ ∃ (w : World) (o : Origin w s t bs),
      letI := w.types
      ∃ Y, u = w.frame ∧ v = o.frame Y ∧ o.Equations w.runtime (o.lex.meaning s _) Y
    | _ => False

def Origin.install {r ts d pub} (o : Origin w s t bs) (inc : (rules t).Included r) (hr : w.rules = some r)
    (src : d.val = .value (.recursive ts bs)) (sel : selected t ts) (eq : pub = {values := names bs}) :
    Installation w s d pub :=
  letI := w.types
  ⟨_, .install w o.batch (by simp [hr]), r, hr, inc.2.2.1 _ _ _ _ _ (by
    unfold rules; simp only [src]
    exact ⟨sel, eq, w, o, o.code.model w.runtime, rfl, rfl, o.installed.1⟩)⟩

variable (p : Standard.Prepared t) {host : Elaboration.Rules}

/-- Use the joint pattern problem with one arrow per primary. Prior
ground signatures constrain that problem. Every proposal
is rechecked with rigid parameters in the original lexical scope. -/
def propose (std : Component p.rules host p.types) (hr : w.rules = some host) (hd : w.types = p.types)
    (s : Scope) (bs : List Source.Binding) : Option Proposals := do
  let xs := names bs
  if xs.all (fun x => (s.pending.lookup x).isSome) then return []
  unless xs.all (fun x => (s.pending.lookup x).all fun a => a.params.isEmpty) do none
  let (lib, ev) := p.patternImports std w hr hd
  let st ← Recursion.Clauses.problem (w := w) (p.patterns.resolver ev lib s.visible []) s.visible bs
  let anchors := xs.zipIdx.filterMap fun (x, i) =>
    (s.pending.lookup x).map fun sig => (.var i, Inference.instantiate sig.scheme st.next)
  let μ ← Inference.solve (anchors ++ st.equations)
  -- Quantify once, even when different peers permute the parameters.
  let vars := Inference.Pattern.parameters (μ 0)
  unless (List.range st.next).all (fun i => (μ i).vars.all (vars.contains ·)) do none
  let ps := inferredNames vars.length
  if eq : vars.length = ps.length then
    xs.zipIdx.mapM fun (x, i) => do
      let ty := Inference.Pattern.decode Fin.elim0 (Inference.Pattern.quantify vars) (μ i)
      let sig := (asSignature ps ⟨vars.length, ty⟩ eq).val
      if (s.pending.lookup x).all (· == sig) then return (x, sig) else none
  else none

def hooks (std : Component p.rules host p.types) (inc : Component (rules t) host p.types)
    (base : Hooks (some host) p.types) : Hooks (some host) p.types where
  installStep w hr hd s d pub go := match src : d.val with
    | .value (.recursive ts bs) => do
      unless multiple bs && bs.all (fun b => (column? b).isSome) &&
        (names bs).all (fun x => (clauses bs x).length == 2) do none
      -- Prefer a saved fold whenever the original single-name installer succeeds.
      if (Spine.Clauses.join? d.span bs).isSome then
        if let some (.ok saved) := base.runInstall w hr hd s d pub go then return .ok saved
      if ok : selected t ts ∧ pub = {values := names bs} then
        let l : Lexicon w t := ⟨p, host, std, hr, hd, d.span.start.file⟩
        let fuel := 4 * (d.span.stop.offset - d.span.start.offset) + 1
        let read := fun ps => l.read s ps base (fun _ => none) fuel
        let some hints := propose p std hr hd s bs | none
        return (check d.span l go read fuel bs hints).map
          fun o => (o.install inc.rules hr src ok.1 ok.2).checked
      else none
    | _ => none

def extend (std : Component p.rules host p.types) (base : Adapter host p.types) :
    Adapter ((rules t).union host std.rules.1) p.types := fun _ i =>
  let own := (Component.left (a := rules t) std.rules.1).trans i
  let rest := (Component.right (a := rules t) std.rules.1).trans i
  let h := base _ rest
  (hooks p (std.trans rest) own h).orElse h

def adapter : Adapter ((rules t).union p.rules rfl) p.types :=
  extend p (.refl _) p.adapter

end Silmaril.Logic.Lem.Recursion.Spine.Mutual
