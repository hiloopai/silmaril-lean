module

import Silmaril.Logic.Lem.Elaboration.Defs
meta import Silmaril.Logic.Lem.Elaboration.Defs

/-! # Grouping in composed hooks and lexical scopes -/

namespace Silmaril.Logic.Lem.Elaboration.Shape
open Core (Ty)

private def rhs : Surface.DeclNode → Option (Surface.Name × Surface.Expr)
  | .value (.plain _ b) => bindingRhs b
  | _ => none

-- This test installer makes precisely the same definition as the
-- ordinary rule. Its premise must lower the original signed RHS.
private inductive Step : (w : Frame) → Scope → Surface.Decl → Publication → Frame →
    List (DeclPremise w.frag) → Prop where
  | defn (w : World) {s : Scope} {d : Surface.Decl} {x : Surface.Name} {e : Surface.Expr} {sig : Signature} (b : Body w.frag sig.scheme) :
      rhs d.val = some (x, e) → s.pending.lookup x.val = some sig →
      Step w.frame s d {values := [x.val]} (w.extend (s.key x.val) sig.scheme b).frame
        [⟨s.visible, sig.params, [], Fin.elim0, e.val, sig.result, b⟩]

private def rules : Rules where
  target := .hol
  declarationStep := Step
  reserved _ e := match e with
    | .ident p => p.root.val == "watched"
    | _ => false

private abbrev H := Hooks (some rules) .unit

-- A block re-enters the common checker through a legacy callback.
private def block : H where
  expression _ _ _ _ _ go ls Γ e hint :=
    match e with
    | ⟨_, .block u⟩ => some do
      let ⟨a, t, h⟩ ← go ls Γ u hint
      return ⟨a, t, .block h⟩
    | _ => none

-- The consumer needs the key of the actual checked occurrence.
private def watch (width : Nat) : H where
  expressionKeys w _ _ ns ps _ ls Γ δ e hint :=
    match e with
    | ⟨s, .ident p⟩ =>
      if p.root.val != "watched" then none else some do
        let c ← identifier w ns ps ls Γ p hint
        let some k := c.2.shape (read 32) δ | reject s "missing grouping"
        unless (parts k.val.val).any (·.length == width) do reject s "wrong width"
        return c
    | _ => none

private def blocked : H where
  expression _ _ _ _ _ _ _ _ e _ :=
    if e.val matches .ident _ then some (reject e.span "blocked") else none

private def run (h : H) (body : String) : String :=
  match linkSourcesWith rules .unit h [("client.lem", "open import A " ++ body),
      ("a.lem", "val source [`watched`] : bool * bool * bool let source = (true,false,true)")] with
  | .error d => d.message
  | .ok _ => "ok"

private def outer := "val f : bool * bool * bool -> bool -> bool * bool * bool
  let f watched b = if b then begin watched end else source"
private def inner := "val f : bool * bool * bool -> bool * (bool * bool)
  let f watched = let watched = (true,(false,true)) in begin watched end"

#guard run (block.orElse (watch 3)) outer == "ok"
#guard run (block.orElse (watch 2)) outer == "wrong width"
#guard run (block.orElse (watch 2)) inner == "ok"
#guard run (block.orElse (watch 3)) inner == "wrong width"
#guard run (watch 3) "let f (watched : 'a * bool * 'a) = watched" == "ok"
#guard run ((watch 3).orElse blocked) "let w = watched" == "ok"
#guard run (blocked.orElse (watch 3)) "let w = watched" == "blocked"
#guard run (watch 3) "let inferred = (true,(false,true)) let w = let watched = inferred in watched" ==
  "missing grouping"

private def installer : H where
  plan _ _ d := do
    let (x, _) ← rhs d.val
    guard (x.val == "f")
    return .ok {values := [x.val]}
  installKeys w hr _ s d p go :=
    match h : rhs d.val with
    | none => none
    | some (x, e) =>
      if hp : p = {values := [x.val]} then some do
        match hs : s.pending.lookup x.val with
        | none => reject d.span "need signed RHS"
        | some sig =>
          let k := s.key x.val
          let some key := s.visible.schemeKey k sig.scheme | reject d.span "no signature grouping"
          let result := (go sig.params [] Fin.elim0 (.empty _) e (some sig.result) (some key.val)).bind
            (requireType e.span sig.result)
          return ← result.bind fun t => do
            if fresh : w.lookup k = none then
              return Installation.step (.add w k sig.scheme t.term fresh) hr [t.declPremise]
                (hp.symm ▸ Step.defn w t.term h hs) (by simpa [Checked.declPremise, DeclPremise.Lowered] using t.lowers)
            else reject d.span "already defined"
      else none

-- Bind a parameter in the hook and transmit its key into the body.
private def lambdas : H where
  expressionGroup w _ _ ns ps go ls Γ δ e hint group :=
    if e.val matches .lambda .. then some (synthNodeKeys w ns ps 32 go ls Γ δ e hint group) else none

private def observed := "val f : bool * bool * bool -> bool
  let f watched = let seen = watched in true
  assert used : f (true,false,true)"

#guard run (installer.orElse (lambdas.orElse (watch 3))) observed == "ok"
#guard run (installer.orElse (lambdas.orElse (watch 2))) observed == "wrong width"
#guard run (installer.orElse (watch 3)) outer == "ok"

-- A callback may reject a written empty list. The implicit suffix of
-- a nonempty literal never passes through that callback.
private def noEmpty : H where
  expression _ _ _ _ _ _ _ _ e _ :=
    if e.val matches .list [] then some (reject e.span "written nil") else none

#guard run noEmpty "let z = [watched]" == "ok"
#guard run noEmpty "let z = ([] : list bool)" == "written nil"
#guard run {} "let xs = [source; (true,false,true)]" == "ok"
#guard run {} "let xs = [source; (true,(false,true))]" != "ok"
#guard run {} "let xs = [(true,false,true); (true,(false,true))]" != "ok"
#guard run {} "let f x = let xs = [(x,x,x); (x,(x,x))] in true" != "ok"
#guard run {} "let f x = [(x,x,x); (x,x,x)]" == "ok"
#guard run {} "let xs = [[];[source]]" == "ok"
#guard run {} "let xs = [[source];[]]" == "ok"
#guard run {} "let xs = [[];[source];[(true,(false,true))]]" != "ok"

private def lists : H where
  expressionKeys _ _ _ _ _ go ls Γ δ e hint :=
    match e with
    | ⟨s, .block u⟩ => some do
      let ⟨a, c⟩ ← go ls Γ u hint
      let some k := c.shape (read 32) δ | reject s "list has no evidence"
      let .list item := k.val.val | reject s "expected list"
      unless (parts item).any (·.length == 3) do reject s "wrong list grouping"
      return ⟨a, c.term, .block c.lowers⟩
    | _ => none

#guard run lists "let z = begin [watched; (true,false,true)] end" == "ok"
#guard run lists "let z = begin [watched; (true,(false,true))] end" != "ok"
#guard run lists "let unknown = source let z = begin [unknown; watched] end" == "unknown or conflicting list element grouping"

private abbrev unary : Datatype.Source.Profile := ⟨[.ty], ["a"], []⟩
private def mixed : Datatype.Source.Profile := ⟨[.ty,.length,.ty], ["a","b"], ["n"]⟩
private def heads (t : Surface.Target) : Rules where
  target := t
  builtins := [⟨[], "map", 2, 0⟩, unary.head [] "maybe", mixed.head [] "sized"]
  typeBindings := [("maybe", unary.nominal [] "maybe"), ("sized", mixed.nominal [] "sized"),
    ("copies", ⟨unary, .prod (.param (0 : Fin 1)) (.param (0 : Fin 1))⟩),
    ("lost", ⟨unary, .prod (.param (0 : Fin 1)) (.prod .bool .bool)⟩)]

-- Both the target of the alias and the client's signed reference use
-- the same erased carrier, even for the deliberately conflicting case.
private def importsAt (t : Surface.Target) (written want : String) : String :=
  match linkSourcesWith (heads t) .unit {} [
    ("a.lem", s!"module N = struct let id x = x let keep = (id : {written} -> {written}) end"),
    ("b.lem", s!"import A module M = A.N val run : {want} -> {want} let run = M.keep")] with
  | .ok _ => "ok"
  | .error d => d.message

private def nominalCases := [
  ("maybe (nat * nat * nat)", "maybe (nat * (nat * nat))"),
  ("map bool (bool * bool * bool)", "map bool (bool * (bool * bool))"),
  ("sized (bool * bool * bool) (1 + 2) nat", "sized (bool * (bool * bool)) 3 nat"),
  ("copies (bool * bool * bool)", "copies (bool * (bool * bool))")]

#guard [Surface.Target.hol, .isabelle].all fun t =>
  nominalCases.all fun (x,y) => importsAt t x x == "ok" && importsAt t y y == "ok" &&
    importsAt t x y == "conflicting source tuple grouping" && importsAt t y x == "conflicting source tuple grouping"

#guard importsAt .hol "maybe ('a * 'a * 'a)" "maybe (nat * nat * nat)" == "ok"
#guard importsAt .hol "maybe ('a * 'a * 'a)" "maybe (nat * (nat * nat))" != "ok"
#guard importsAt .hol "lost bool" "lost bool" == "unknown tuple grouping in annotation"
#guard importsAt .hol "sized bool nat 3" "sized bool 3 nat" != "ok"

end Silmaril.Logic.Lem.Elaboration.Shape
