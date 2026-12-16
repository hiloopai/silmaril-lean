module

meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Thms
meta import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Smt.InstalledOrder.Thms
meta import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Bounded.Observed.Projection.Model.Thms
meta import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Bounded.Observed.Projection.Thms
meta import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Bounded.Calls.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Defs

open Silmaril.Cerberus Bmc Bmc.GlobalScalarInit TypedBranch TypedBranch.Prefixed
open Chain Chain.Bounded CoreAdapter Observed
open Observed.Projection (Row decodeRow Cut Layout)
open Silmaril.TaggedCodec (node)
open Silmaril.TaggedCodec.Codec (nat str list)
open Silmaril.Formats.SExpEncoding (parseTagged? printTagged)
open TypedProfile (Wire fields)

meta section

private def read (name : String) : IO String := do
  let r ← IO.Process.output {cmd := "gzip", args := #["-dc",
    s!"tests/cerberus/fixtures/prefix-v1/{name}.sexp.gz"]}
  unless r.exitCode == 0 do throw (IO.userError name)
  return r.stdout

private def tag : Wire → String
  | .tag t .. => t
  | _ => ""

private def args (w : Wire) := (fields (tag w) w).getD []
private def rows (xs : List Wire) (t : String) := xs.filterMap (fields t)
private def same (x y : Wire) := printTagged x == printTagged y

-- Keep rich positions for the input comparison. Project locations when
-- reading the observed library through the existing erased Core codec.
private def eraseTypes (project : Bool) : Nat → Wire → Option Wire
  | 0, _ => none
  | _+1, .atom a => some (.atom a)
  | n+1, w@(.tag t _ cs) => do
    if project && t.startsWith "$typed_loc_" then return Codec.encodeLoc (← TypedProfile.wireLocation w)
    if t == "Pexpr" then
      let [ann,ty,e] := List.ofFn cs | none
      let _ ← Codec.baseType.dec ty
      return node t [← eraseTypes project n ann,node "$unit" [],← eraseTypes project n e]
    return node t (← (List.ofFn cs).mapM (eraseTypes project n))

private def library (p : TypedProfile.FileProjection) (xs : List Wire) : Option (Calls.Library p) := do
  let [_,_,_,_,_,_,converter,_] ← fields "$bmc_typed_branch" p.wire | none
  let mut seen := []
  let mut std := []
  let mut impl := []
  for row in rows xs "call" do
    let [_,.atom "0",.atom "10",site,body,_] := row | none
    let [name,_] ← fields "PEcall" site | none
    let k := key (← Codec.name.dec name)
    if let some old := seen.lookup k then
      guard (same old (node "lookup" [name,body]))
    else
      seen := (k,node "lookup" [name,body]) :: seen
      let d ← eraseTypes true 128 body
      match ← Codec.name.dec name with
      | .sym s =>
        if s.key == p.converter.key then
          guard (same converter (node "$tuple" [Codec.sym.enc s,body]))
        std := (s,← Codec.funDecl.dec d) :: std
      | .impl i => impl := (i,← Codec.implDecl.dec d) :: impl
  guard (std.length == 4 && impl.length == 1)
  let b : Codec.FileBindings := ⟨none,.normal,[],std,impl,[],[],[],[],[],[]⟩
  return ⟨⟨TypedProfile.commit,"observed lookup slice",b,b.toFile,rfl,none⟩,⟨[99]⟩,64,rfl⟩

private def packet : IO (List Wire) := do
  let input ← read "prefix"
  let mut xs := []
  for line in input.splitOn "\n" do
    unless line.isEmpty do
      let some w := parseTagged? line | throw (IO.userError s!"packet syntax {line.take 40}")
      unless printTagged w == line do throw (IO.userError "packet spelling")
      xs := w :: xs
  let packet := xs.reverse
  let phases := ["prefix_v1","prepared","Inline","SSA","before_mk_preexec"]
  unless (packet.map tag).filter phases.contains == phases do throw (IO.userError "phase order")
  return packet

private def table (xs : List Wire) (t : String) : Option (List (Nat × Wire)) := do
  let rs ← (rows xs t).mapM fun r => do
    let [i,w] := r | none
    return (← nat.dec i,w)
  guard (rs.map Prod.fst).Nodup
  return rs

private def uid (w : Wire) : Option Nat := do
  let ann :: _ := args w | none
  let first :: _ ← fields "$list" ann | none
  let [i] ← fields "Uid" first | none
  nat.dec i

-- Strip occurrence annotations only when comparing a registered tree to
-- its input. Substitution replaces the node, retaining the formal site's type.
private def rewriteTree (subst : List (String × Wire)) : Nat → Wire → Option Wire
  | 0, _ => none
  | _+1, .atom a => some (.atom a)
  | n+1, w@(.tag t _ cs) => do
    if let some [s] := fields "PEsym" w then
      if let some v := subst.lookup (printTagged s) then return v
    return node t (← ((List.ofFn cs).filter (tag · != "Uid")).mapM (rewriteTree subst n))

private def subnodes : Nat → Wire → List Wire
  | 0, _ => []
  | n+1, w =>
    if ["Expr","Pexpr"].contains (tag w) then [w] else (args w).flatMap (subnodes n)

private structure CallSite where
  reader : Bool
  effect : Path
  purePath : Path
  name : Key
  deriving DecidableEq

private structure Index where
  pe : List (Nat × Wire)
  ex : List (Nat × Wire)
  calls : List (Nat × List Wire)

private structure Walk where
  entered : List (String × Nat) := []
  registered : List Nat := []
  calls : List CallSite := []
  effects : List (Bool × Path × Wire) := []

-- An atomic symbol actual may not be captured by any pattern in this
-- callee. checkSSA also rejects two descriptions of the same input key.
private def binders : Nat → Wire → List String
  | 0, _ => []
  | n+1, w =>
    if let some [s] := fields "$some" w then [printTagged s]
    else (args w).flatMap (binders n)

private def substitution (body actuals : Wire) : Option Wire := do
  let [_,params,original] := args body | none
  let ps ← fields "$list" params
  let vs ← fields "$list" actuals
  guard (ps.length == vs.length)
  let bound := binders 128 original
  let env ← (ps.zip vs).mapM fun (p,v) => do
    let [s,t] ← fields "$tuple" p | none
    let [_,t',x] ← fields "Pexpr" v | none
    guard (same t t' && ["PEval","PEsym"].contains (tag x))
    guard (!bound.contains (printTagged s))
    if let some [ref] := fields "PEsym" x then guard (!bound.contains (printTagged ref))
    return (printTagged s,x)
  guard (env.map Prod.fst).Nodup
  rewriteTree env 128 original

-- Inlining order is independent of action-cache postorder. Retained atomic
-- actuals are allocated before entering a call's virtual child at pure path 0.
private def walk (idx : Index) (reader : Bool) :
    Nat → Path → Path → Wire → Walk → Option Walk
  | 0, _, _, _, _ => none
  | n+1, path, occ, w, acc => do
    let i ← uid w
    let op ← (args w).getLast?
    let effect := tag w == "Expr"
    let mut a := {acc with entered := ((if effect then "effect" else "pure"),i) :: acc.entered}
    if ["Esave","Erun"].contains (tag op) then
      a ← walk idx reader n (path ++ [0]) [] (← idx.ex.lookup i) a
      a := {a with registered := i :: a.registered}
    else
      let mut j := 0
      for child in subnodes 10 op do
        if tag child == "Expr" then
          a ← walk idx reader n (path ++ [j]) [] child a
          j := j+1
        else
          a ← walk idx reader n path (if effect then [] else occ ++ [j]) child a
          if !effect then j := j+1
      if let some [name,actuals] := fields "PEcall" op then
        let [site,decl,sub] ← idx.calls.lookup i | none
        let expansion ← idx.pe.lookup i
        guard (same site op && same (← substitution decl actuals) sub &&
          same (← rewriteTree [] 128 expansion) sub)
        a ← walk idx reader n path (occ ++ [0]) expansion a
        let k := key (← Codec.name.dec name)
        a := {a with registered := i :: a.registered, calls := ⟨reader,path,occ,k⟩ :: a.calls}
    if effect then a := {a with effects := (reader,path,w) :: a.effects}
    return a

private def roots (p : TypedProfile.FileProjection) (xs : List Wire) (phase : String) :
    Option (Wire × Wire) := do
  let [[fn,g,r]] := rows xs phase | none
  let [gg] ← fields "$list" g | none
  let [rr] ← fields "$list" r | none
  let [gs,gd] ← fields "$tuple" gg | none
  let [rs,rd] ← fields "$tuple" rr | none
  guard (same gs (Codec.sym.enc p.global.name) && same rs (Codec.sym.enc p.reader) && same fn rs)
  let [_,_,_,pg,pr,_,_,_] := args p.wire | none
  if phase != "SSA" then
    guard (same (← rewriteTree [] 128 gg) pg && same (← rewriteTree [] 128 rr) pr)
  let [_,init] ← fields "GlobalDef" gd | none
  let [_,_,_,_,body] ← fields "Proc" rd | none
  return (init,body)

private def collect (p : TypedProfile.FileProjection) (xs : List Wire) : Option Walk := do
  let _ ← roots p xs "prepared"
  let (g,r) ← roots p xs "Inline"
  let cs ← (rows xs "call").mapM fun row => do
    let i :: _ :: _ :: rest := row | none
    return (← nat.dec i,rest)
  let idx : Index := ⟨← table xs "inline_pe",← table xs "inline_expr",cs⟩
  let a ← walk idx false 128 [] [] g {}
  let b ← walk idx true 128 [] [] r a
  let trace ← (xs.filter fun x => ["effect","pure"].contains (tag x)).mapM fun x => do
    let [i] := args x | none
    return (tag x,← nat.dec i)
  let ids (tags : List String) := (xs.filter fun x => tags.contains (tag x)).mapM fun x => do
    nat.dec (← (args x).head?)
  guard (trace == b.entered.reverse && trace.map Prod.snd == List.range trace.length)
  guard (b.registered.reverse == (← ids ["inline_pe","inline_expr"]) &&
    b.registered.reverse == (← ids ["ssa_pe","ssa_expr"]) &&
    (cs.map Prod.fst) == (← ids ["inline_pe"]).mergeSort)
  return b

private def localSites {p : TypedProfile.FileProjection} {lib : Calls.Library p}
    (reader : Bool) (rs : List (Calls.Entry lib)) : List CallSite :=
  rs.map fun r => ⟨reader,r.call.effect,r.call.occurrence,key r.call.name⟩

-- Reconstruct lexical resolution independently. A sequence or let binds
-- only in its right child. Each case alternative gets its own environment.
private abbrev Env := List (String × Wire)

private def patterns : Nat → Wire → Wire → Option Env
  | 0, _, _ => none
  | n+1, x, y => do
    if let some [s] := fields "$some" x then
      let [t] ← fields "$some" y | none
      let _ ← Codec.sym.dec s
      let _ ← Codec.sym.dec t
      return [(printTagged s,t)]
    if let .atom _ := x then guard (same x y); return []
    guard (tag x == tag y && (args x).length == (args y).length)
    return (← ((args x).zip (args y)).mapM fun (a,b) => patterns n a b).flatten

private def alpha (idx : Index) (ssa : Index) :
    Nat → Env → Wire → Wire → Option (List Wire)
  | 0, _, _, _ => none
  | n+1, env, x, y => do
    if let .atom _ := x then guard (same x y); return []
    guard (tag x == tag y && (args x).length == (args y).length)
    if let some [s] := fields "PEsym" x then
      let t ← env.lookup (printTagged s)
      guard (same y (node "PEsym" [t]))
      return [node "use" [s,t]]
    if ["Esseq","Ewseq","PElet"].contains (tag x) then
      let [p,l,r] := args x | none
      let [p',l',r'] := args y | none
      let bs ← patterns 16 p p'
      let binds ← bs.mapM fun (s,t) => do return node "bind" [← parseTagged? s,t]
      return (← alpha idx ssa n env l l') ++ binds ++ (← alpha idx ssa n (bs ++ env) r r')
    if tag x == "$tuple" then
      if let [p,b] := args x then
        if tag p == "Pattern" then
          let [p',b'] := args y | none
          let bs ← patterns 16 p p'
          let binds ← bs.mapM fun (s,t) => do return node "bind" [← parseTagged? s,t]
          return binds ++ (← alpha idx ssa n (bs ++ env) b b')
    let mut before := []
    if ["Expr","Pexpr"].contains (tag x) then
      let op ← (args x).getLast?
      if ["Esave","Erun","PEcall"].contains (tag op) then
        let i ← uid x
        let pureCall := tag op == "PEcall"
        let l ← (if pureCall then idx.pe else idx.ex).lookup i
        let r ← (if pureCall then ssa.pe else ssa.ex).lookup i
        before ← alpha idx ssa n env l r
        if !pureCall then guard (same x y); return before
    let logs ← ((args x).zip (args y)).mapM fun (l,r) => alpha idx ssa n env l r
    return before ++ logs.flatten

private def symbols : Nat → Wire → List Wire
  | 0, _ => []
  | n+1, w => if tag w == "Symbol" then [w] else (args w).flatMap (symbols n)

private def checkSSA (p : TypedProfile.FileProjection) (xs : List Wire) : Option Unit := do
  let (g,r) ← roots p xs "Inline"
  let (g',r') ← roots p xs "SSA"
  let idx : Index := ⟨← table xs "inline_pe",← table xs "inline_expr",[]⟩
  let ssa : Index := ⟨← table xs "ssa_pe",← table xs "ssa_expr",[]⟩
  let global := Codec.sym.enc p.global.name
  let env := [(printTagged global,global)]
  let events := (← alpha idx ssa 256 env g g') ++ (← alpha idx ssa 256 env r r')
  let recorded := xs.filter fun w => ["bind","use"].contains (tag w)
  guard (events.map printTagged == recorded.map printTagged)
  let targets ← (rows xs "bind").mapM fun pair => do
    let [_,s] := pair | none
    return (← Codec.sym.dec s).key
  guard targets.Nodup
  let mut names := []
  for w in (xs.takeWhile (tag · != "bind")).flatMap (symbols 256) do
    let sym ← Codec.sym.dec w
    guard (!targets.contains sym.key && sym.digest.bytes != [99])
    if let some old := names.lookup sym.key then guard (same old w)
    else names := (sym.key,w) :: names

private def construction (p : TypedProfile.FileProjection) (xs : List Wire) : Option Unit := do
  let [[pin,gs,init,rs,original,wrapped]] := rows xs "prefix_v1" | none
  guard (str.dec pin == some TypedProfile.commit && same gs (Codec.sym.enc p.global.name) &&
    same rs (Codec.sym.enc p.reader))
  let [_,seq] ← fields "Expr" wrapped | none
  let [_,_,tail] ← fields "Esseq" seq | none
  let (g,r) ← roots p xs "prepared"
  guard (same original tail && same init (← eraseTypes false 256 g) && same wrapped (← eraseTypes false 256 r))

private def virtualChildren (xs : List Wire) (idx : Walk) : Option Unit := do
  let [[i,.atom "0",.atom "3",label,formals,actuals,body,sub]] := rows xs "run" | none
  let [[j,defaultBody]] := rows xs "save" | none
  let [formal] ← fields "$list" formals | none
  let [actual] ← fields "$list" actuals | none
  let opAt := fun k => do
    let (_,_,w) ← idx.effects.find? fun (r,_,w) => r && uid w == nat.dec k
    (args w).getLast?
  let [_,called,vs] ← fields "Erun" (← opAt i) | none
  let [name,params,saved] ← fields "Esave" (← opAt j) | none
  let [target,_] ← fields "$tuple" name | none
  let [param] ← fields "$list" params | none
  let [arg,info] ← fields "$tuple" param | none
  let [_,fallback] ← fields "$tuple" info | none
  guard (same called label && same target label && same arg formal && same body saved && same vs actuals)
  let ex ← table xs "inline_expr"
  for (k,v,out) in [(i,actual,sub),(j,fallback,defaultBody)] do
    let [_,_,e] ← fields "Pexpr" v | none
    guard (same (← rewriteTree [(printTagged formal,e)] 128 body) out &&
      same (← rewriteTree [] 128 (← ex.lookup (← nat.dec k))) out)

private structure Ast where
  id : Nat
  sort : String
  op : String
  decl : String
  children : List Nat

private def dag (xs : List Wire) : Option (List Ast) := do
  let mut seen : List Ast := []
  for row in rows xs "ast" do
    let [i,s,op,cs] := row | none
    let id ← nat.dec i
    let children ← (list nat).dec cs
    guard (!seen.any (·.id == id) && children.all fun j => seen.any (·.id == j))
    let decl ← str.dec (← (args op).getLast?)
    seen := ⟨id,← str.dec s,tag op,decl,children⟩ :: seen
  return seen

private def boolRef (d : List Ast) (op : String) (cs : List Nat) : Option Nat := do
  let [a] := d.filter fun x => x.sort == "Bool" && x.op == op && x.children == cs | none
  return a.id

private def refs (xs : List Wire) (t : String) : Option (List (Nat × List Nat)) := do
  (← table xs t).mapM fun (i,w) => do return (i,← (list nat).dec w)

private def effectNodes : Nat → Wire → List Wire
  | 0, _ => []
  | n+1, w => if tag w == "Expr" && (uid w).isSome then
      w :: (args w).flatMap (effectNodes n)
    else (args w).flatMap (effectNodes n)

private def emissions (p : TypedProfile.FileProjection) (xs : List Wire) (d : List Ast)
    (es : List Skeleton.Emission) : Option (List Row) := do
  let (g,r) ← roots p xs "SSA"
  let extra ← table xs "ssa_expr"
  let nodes := (g :: r :: extra.map Prod.snd).flatMap (effectNodes 128)
  let inter ← table xs "intermediate"
  let terms ← refs xs "term"
  let emitted := rows xs "emit"
  guard (emitted.length == es.length && inter.map Prod.fst == es.map (·.uid))
  (emitted.zip es).mapM fun (row,e) => do
    let [i,w,m,rs] := row | none
    let [raw] ← fields "$list" rs | none
    let a ← decodeRow raw
    let [src] := nodes.filter fun x => uid x == some e.uid | none
    guard (nat.dec i == some e.uid && same src w && same m (← inter.lookup e.uid) &&
      a.aid == e.aid && a.predicate == (← boolRef d "true" []))
    let [_,op] ← fields "Expr" src | none
    let [act] ← fields "Eaction" op | none
    let [pol,action] ← fields "Paction" act | none
    let [loc,_,leaf] ← fields "Action" action | none
    guard (TypedProfile.wireLocation loc == some e.identity.loc && (tag pol == "Pos") == a.positive)
    let payload ← d.find? (·.id == a.payload)
    guard (payload.sort == "Loaded_Int" && (← d.find? (·.id == a.ptr)).sort == "Ptr_PNVI")
    if tag m == "create" then
      let [ids,ty,_] := args m | none
      guard (tag leaf == "Create" && e.identity.origin == .create && !a.load && a.tid == -1 &&
        (list nat).dec ids == some [a.aid] && a.ty == printTagged ty &&
        payload.decl == "(declare-fun unspecified_Int (Ctype) Loaded_Int)")
    else
      let [aid,ty,ptr,val] := args m | none
      guard (tag m == tag raw && a.tid == 0 && a.ty == printTagged ty &&
        nat.dec aid == some a.aid && nat.dec ptr == some a.ptr && nat.dec val == some a.payload)
      if a.load then
        guard (tag leaf == "Load" && e.identity.origin == .load && terms.lookup e.uid == some [a.payload])
      else
        let [_,_,_,v,_] ← fields "Store" leaf | none
        guard (e.identity.origin == .store && terms.lookup (← uid v) == some [a.payload])
    return a

private structure Cache where
  id : Nat
  drop : Nat
  actions : List Row

private def mask (d : List Ast) (g : Nat) (c : Cache) : Option (List Row) :=
  c.actions.mapM fun a => do return {a with predicate := ← boolRef d "and" [g,a.predicate]}

-- Rebuild the unsimplified drop equations and outer-first guards by
-- looking up immediate children in the owner-scoped postorder cache.
private def replay (p : TypedProfile.FileProjection) (xs : List Wire) (d : List Ast)
    (idx : Walk) (es : List Skeleton.Emission) (leaves : List Row) :
    Option (List WriteRow × List Row) := do
  let visits := rows xs "visit"
  let drops ← refs xs "drop"
  let guards ← refs xs "guards"
  let terms ← refs xs "term"
  let op := boolRef d
  let f ← op "false" []
  let t ← op "true" []
  let mut cache : List ((Bool × Path) × Cache) := []
  let mut writes := []
  let mut emitted := []
  let mut readDrops := []
  let mut readGuards := []
  let mut branches := []
  guard (visits.length == idx.effects.length && visits.length == drops.length)
  for ((reader,path,w),visit) in idx.effects.reverse.zip visits do
    let [scope,root,site,i,k,ids] := visit | none
    let owner := if reader then p.reader else p.global.name
    let id ← uid w
    let [_,e] ← fields "Expr" w | none
    guard (tag scope == (if reader then "reader" else "global") && same root (Codec.sym.enc owner) &&
      (list nat).dec site == some path && nat.dec i == some id &&
      (tag e).toLower == "e" ++ tag k && (cache.lookup (reader,path)).isNone)
    let aids ← (list nat).dec ids
    let childAt := fun j => cache.lookup (reader,path ++ [j])
    let mut dr := f
    let mut actions := []
    match tag e with
    | "Epure" => pure ()
    | "Eaction" =>
      let [(src,a)] := (es.zip leaves).filter fun (u,_) => u.uid == id | none
      guard (src.identity.path == path && src.identity.key == owner.key &&
        src.identity.root == (if reader then .reader else .initializer))
      emitted := id :: emitted
      actions := [a]
    | "Ebound" | "Esave" | "Erun" =>
      let c ← childAt 0
      dr := if tag e == "Erun" then t else c.drop
      actions := c.actions
    | "Esseq" | "Ewseq" =>
      let l ← childAt 0
      let r ← childAt 1
      readDrops := (l.id,[l.drop]) :: readDrops
      dr ← op "or" [l.drop,r.drop]
      actions := l.actions
      if !r.actions.isEmpty then actions := actions ++ (← mask d (← op "not" [l.drop]) r)
    | "Eunseq" | "Ecase" | "End" | "Eif" =>
      let cs ← (List.range 2).mapM childAt
      if tag e == "Eunseq" then
        dr ← op "or" (cs.map Cache.drop)
        actions := cs.flatMap Cache.actions
      else
        let gs ← guards.lookup id
        let [yes,no] := gs | none
        readGuards := (id,gs) :: readGuards
        if tag e == "Eif" then
          let pureId ← uid (← (args e).head?)
          guard (terms.lookup pureId == some [yes] && no == (← op "not" [yes]))
          branches := [id,pureId,yes,no] :: branches
        dr ← op "or" (← (gs.zip cs).mapM fun (g,c) => op "and" [g,c.drop])
        actions := (← (gs.zip cs).mapM fun (g,c) => mask d g c).flatten
    | _ => none
    guard (actions.map Row.aid == aids)
    cache := ((reader,path),⟨id,dr,actions⟩) :: cache
    if reader then writes := (⟨path,id,aids⟩ : WriteRow) :: writes
  guard (drops == cache.reverse.map (fun (_,c) => (c.id,[c.drop])) &&
    emitted.reverse == es.map (·.uid) && branches == (← (rows xs "branch").mapM (List.mapM nat.dec)) &&
    readDrops.reverse == (← refs xs "read_drop") && readGuards.reverse == (← refs xs "read_guards"))
  return (writes.reverse,(← cache.lookup (false,[])).actions ++ (← cache.lookup (true,[])).actions)

-- Post-stage comparison only. The skeleton exports supplied rows, not
-- full resolved endpoint actions, and omits projected addr/data.
private def agrees (fn : Nat) (x : Cut) (o : Preexec.ActionMap.Projected)
    (u : Skeleton.Upstream) : Bool :=
  u.functionKey == fn && u.initialThread == -1 &&
  u.rows.map (fun r => (r.id,r.thread,r.positive,r.kind)) ==
    x.supplied.map (fun r => (r.aid,r.tid,r.positive,if r.load then .load else .store)) &&
  u.rawPo == x.raw && u.rawCtrl == x.deps.ctrl &&
  u.initial == o.initial.map (·.id) && u.ordinary == o.ordinary.map (·.id) &&
  u.po == o.po && u.asw == o.asw && u.ctrl == o.deps.ctrl

-- Cross-check the separate v1 guard observer by occurrence, term name
-- and load aid. This does not evaluate a BindLet or an SMT interpretation.
private def named (d : List Ast) (i : Nat) (sort : String) (term : Silmaril.Logic.Smt.SE) :
    Option Unit := do
  let .list [.atom "const",.atom name,_] := term | none
  let text ← String.fromUTF8? (ByteArray.mk (← GuardBinding.hex name).toArray)
  let a ← d.find? (·.id == i)
  guard (a.sort == sort && a.op == "app" && a.children.isEmpty &&
    a.decl == s!"(declare-fun {text} () {sort})")

private def sidecar (p : TypedProfile.FileProjection) (xs : List Wire) (d : List Ast)
    (g : GuardBinding.Capture) (ws : List WriteRow) (leaves : List Row) : Option Unit := do
  let [[eff,cond,pos,_]] := rows xs "branch" | none
  guard (g.functionKey == p.reader.key && nat.dec eff == some g.branchUid &&
    nat.dec cond == some g.conditionUid && g.negative == GuardBinding.neg g.positive &&
    ws.any (fun w => w.path == g.branchPath && w.uid == g.branchUid))
  named d (← nat.dec pos) "Bool" g.positive
  let loads := leaves.filter Row.load
  guard (g.loads.map Prod.fst == loads.map Row.aid)
  for ((_,term),a) in g.loads.zip loads do named d a.payload "Loaded_Int" term

-- A mutation of the same input. Only aids (including map keys) move.
-- Keep UIDs, paths, AST references and the ordered lists independent.
private def fresh (i : Nat) := if i % 2 == 0 then 500 + i else 100 + i

private def move (x : Cut) : Cut :=
  let row := fun (a : Row) => {a with aid := fresh a.aid}
  let change := fun (bs : Projection.Bindings) => bs.map fun (i,a) => (fresh i,row a)
  let edges := fun (es : Preexec.Edges) => es.map fun (i,j) => (fresh i,fresh j)
  ⟨x.supplied.map row,edges x.raw,⟨edges x.deps.addr,edges x.deps.data,edges x.deps.ctrl⟩,
    change x.updates,(change x.snapshot).reverse⟩

private def projectionTests (s : Layout) (x : Cut) (leaves : List Row) : IO Unit := do
  let some first := leaves.find? (·.aid == s.yes) | throw (IO.userError "yes leaf")
  let some promoted := x.snapshot.lookup s.yes | throw (IO.userError "missing promotion")
  let some masked := x.supplied.find? (·.aid == s.yes) | throw (IO.userError "yes input")
  unless !first.positive && promoted.positive && !masked.positive &&
      promoted.predicate != masked.predicate && first.predicate == promoted.predicate do
    throw (IO.userError "collapsed action phases")
  let stale := x.snapshot.map fun (i,a) => (i,if i == s.yes then first else a)
  let missing := {x with updates := x.updates.filter (·.1 != s.create)}
  unless missing.run.isNone do throw (IO.userError "ignored missing filtered endpoint")
  for bad in [missing, {x with snapshot := stale}, {x with snapshot := x.snapshot ++ x.snapshot.take 1},
      {x with updates := x.updates ++ [(s.yes,{promoted with tid := -1})]},
      {x with updates := (s.yes,{promoted with aid := s.no}) :: x.updates},
      {x with raw := x.raw.reverse}, {x with deps := {x.deps with ctrl := x.deps.ctrl.reverse}}] do
    unless (Projection.assemble s bad).isNone do throw (IO.userError "damaged assembly")
  -- Even a consistent last write and snapshot can have the wrong payload.
  let changed := {promoted with payload := masked.payload + 1}
  let forged := {x with
    updates := x.updates ++ [(s.yes,changed)]
    snapshot := x.snapshot.map fun (i,a) => (i,if i == s.yes then changed else a)}
  unless (Projection.assemble s forged).isSome && !(forged.installed leaves) &&
      !(x.installed x.supplied) do throw (IO.userError "stale payload or phase confusion")
  -- Multiplicity is a property of the ordered filter. The typed replay
  -- remains stricter and will reject this extra internal edge.
  let extra := s.reader.po.take 1
  let twice := {x with raw := x.raw ++ extra}
  let dup := {s with reader := {s.reader with po := s.reader.po ++ extra}}
  let some ok := Projection.assemble dup twice | throw (IO.userError "repeated raw edge")
  have _ := Projection.ordered dup twice ok.down
  unless !extra.isEmpty && twice.run == some {s.prediction with po := s.prediction.po ++ extra} do
    throw (IO.userError "lost multiplicity")

open Observed.Projection.Model in
private def allocationRoot (d : List Ast) (s : Layout) (x : Cut) (b : Allocation) : Option Unit := do
  let create ← x.supplied.find? (·.aid == s.create)
  let ptr ← d.find? (·.id == create.ptr)
  let [pr,addr] := ptr.children | none
  let prov ← d.find? (·.id == pr)
  let base ← d.find? (·.id == addr)
  guard (ptr.sort == "Ptr_PNVI" && ptr.decl == "(declare-fun ptr_pnvi (Int Addr_PNVI) Ptr_PNVI)" &&
    prov.sort == "Int" && prov.op == "number" && prov.decl == toString b.id &&
    addr == b.term && base.sort == "Addr_PNVI" && base.children.isEmpty)
  for r in x.supplied do
    let [_,ty] ← fields "Ctype" (← parseTagged? r.ty) | none
    guard (printTagged ty == "(Basic (Integer (Signed (Int_))))")

open Silmaril.Logic.Smt (SE) in
private def printerForms (name : String) : IO (List SE) := do
  let f ← IO.Process.output {cmd := "gzip", args := #["-dc",
    s!"tests/cerberus/fixtures/prefix-model-v1/{name}.txt.gz"]}
  unless f.exitCode == 0 do throw (IO.userError name)
  let some xs := Skeleton.Installed.read f.stdout | throw (IO.userError s!"printer grammar: {name}")
  return xs

open Skeleton.Installed Skeleton.Installed.Queue Skeleton.Installed.Queue.Packet in
private def queueSample (fs : Table) (m : Observed.Projection.Model.Sample) : IO Unit := do
  -- The observer's scoped Event result is resolved in its own carrier.
  -- Compare via evaluated aids, independently of constructor order.
  let sample ← m.rows.mapM fun r => do
    let cell ← match r.cell with
      | none => pure none
      | some c => do
        let writer ← match c.selector with
          | none => pure none
          | some s => do
            let some w := m.rows.find? (·.event == s.result) | throw (IO.userError "unknown Event")
            pure (some (Int.ofNat w.aid))
        pure (some (⟨c.prov,c.index,c.offset,c.base,c.last,writer⟩ : Cell))
    return (⟨r.aid,r.tid,r.read,r.clock,cell⟩ : Packet.Row)
  let some view := readout fs chosen | throw (IO.userError "printed readout")
  unless sample.Perm view && view == observed && readout fs counter == some view do
    throw (IO.userError "Event readout or inactive selector")
  let mut matrix := []
  let live := (events.zip view).filter (·.2.cell.isSome)
  for (i,a) in live do
    for (j,b) in live do
      let some sameLoc := value fs chosen .bool (loc (ev i) (ev j)) |
        throw (IO.userError "location application")
      let rf := (b.cell.bind Cell.writer) == some a.aid
      matrix := ((a.aid,b.aid),sameLoc,rf) :: matrix
  let sampled := m.pairs.map fun p => ((Int.ofNat p.ends.1,Int.ofNat p.ends.2),p.loc,p.rf)
  unless matrix.length == 36 && matrix.Perm sampled do throw (IO.userError "active matrix")

open Skeleton.Installed Skeleton.Installed.Queue Skeleton.Installed.Queue.Packet in
private def queueTests (ins gen defs : List Silmaril.Logic.Smt.SE) : IO Unit := do
  unless display.length == 28 && table.length == 29 && check table chosen roots &&
      (roots.filter fun r => !checkRoot table counter r.2).map Prod.fst == [490,497] &&
      check table {chosen with sc := fun _ => 9} sc do
    throw (IO.userError "shared completion")
  let some x := ins[179]? | throw (IO.userError "first dependency")
  let some y := ins[180]? | throw (IO.userError "second dependency")
  let taut := eqn (ev .e6) (ev .e6)
  unless x != y && checkRoot table chosen taut do throw (IO.userError "substitution preconditions")
  -- Synchronize both streams. The swap and duplicate are still true.
  for (a,b) in [(y,x),(x,x),(taut,y)] do
    if (attach ((ins.set 179 a).set 180 b) ((gen.set 0 a).set 1 b) defs).isSome then
      throw (IO.userError "wrong ordered occurrence")
  unless ins[101]? == some (bit true) && ins[114]? == ins[101]? &&
      (attach (ins.eraseIdx 101) gen defs).isNone &&
      (attach (ins.set 112 taut) gen defs).isNone &&
      (attach (ins.set 114 taut) gen defs).isNone do
    throw (IO.userError "omitted duplicate")
  for text in ["(= a!1 true)", "(= x!0 |#E_0|)", "(= 0 false)", "(aid!164 |#E_0|)",
      "(guard!162 1)", "(guard!162 |#E_0| |#E_1|)", "(same_loc!154 |#E_0|)",
      "(let ((a!1 true) (a!2 a!1)) a!2)", "(let ((a!1 true) (a!1 false)) a!1)",
      "(let ((a!1 (get_addr 1))) true)", "(ite true true 1)"] do
    let some r := one text | throw (IO.userError "malformed regression")
    if (formula table r).isSome then throw (IO.userError s!"scope, arity or sort: {text}")
  let some shadow := one "(let ((a!1 true)) (let ((a!1 false) (a!2 a!1)) (and (not a!1) a!2)))" |
    throw (IO.userError "shadowing syntax")
  unless checkRoot table chosen shadow do throw (IO.userError "captured outer binding")
  let bad := eqn (ev .e0) (ev .e1)
  unless (formula table bad).isSome && !checkRoot table chosen bad do
    throw (IO.userError "well-typed false assertion")
  for text in ["(define-fun asw!151 ((x!0 Event)) Bool true)",
      "(define-fun aid!164 ((x!0 Event)) Bool false)",
      "(define-fun aid!164 ((x!0 Event)) Int (ite true 0 x!1))",
      "(define-fun aid!164 ((x!0 Event)) Int (sc!185 x!0))"] do
    let some r := one text | throw (IO.userError "definition syntax")
    if (definition r).isSome then throw (IO.userError "bad declaration or body")
  -- Same inverse on both Loads, different on E0. Compare the entire body.
  let inverse := onEvent "rf_inv!155" "Event" (cases1 [(.e6,ev .e5),(.e0,ev .e0)] (ev .e2))
  let some other := interpret (display.map fun (i,d) => (i,if i == 112 then inverse else d)) |
    throw (IO.userError "changed inverse syntax")
  unless readout other chosen == some observed && (attach ins gen (defs.set 112 inverse)).isNone do
    throw (IO.userError "missed unobserved case")
  let psc := relation "psc!167" (bit true)
  let some altered := interpret (display.map fun (i,d) => (i,if i == 114 then psc else d)) |
    throw (IO.userError "typed alternative")
  if check altered chosen sc || (attach ins gen (defs.set 114 psc)).isSome ||
      (interpret (display ++ display)).isSome then throw (IO.userError "changed or shadowed display")
  for name in ["sc!185","|sc!185|","|NA|","RMW"] do
    if (attach ins gen (defs.set 0 (onEvent name "Int" (.atom "0")))).isSome then
      throw (IO.userError "missing declaration or constructor collision")

open Skeleton.Installed Skeleton.Installed.Queue Skeleton.Installed.Queue.Packet
  Skeleton.Installed.Queue.Relations in
open Silmaril.Logic.Smt (SE) in
private def relationTests (ins gen defs : List SE) : IO Unit := do
  unless extended.length == 47 && check extended chosen combined &&
      (combined.filter fun r => !checkRoot extended counter r.2).map Prod.fst == [490,497] do
    throw (IO.userError "extended completion")
  -- Keep the streams synchronized across both candidate/complement cuts.
  for i in [1234,1294] do
    let some x := ins[i]? | throw (IO.userError "candidate")
    let some y := ins[i+1]? | throw (IO.userError "complement")
    let j := i - 179
    for (a,b) in [(y,x),(x,x)] do
      if (link ((ins.set i a).set (i+1) b) ((gen.set j a).set (j+1) b) defs).isSome then
        throw (IO.userError "swapped or duplicated relation")
  if (link (ins.eraseIdx 1710) (gen.dropLast) defs).isSome ||
      (link ins (gen.set 531 (bit true)) defs).isSome then
    throw (IO.userError "truncated or stale Generic block")
  let replace := fun (i : Nat) (r : SE) => link (ins.set i r) (gen.set (i-179) r) defs
  -- Dropping the initial edge to inactive E4 still yields a true equation.
  let x := ev .e0
  let y := ev .e4
  let lost := eqn (sb x y) (guarded x y (disj [bin "po!152" x y,bit false]))
  unless checkRoot extended chosen lost && (replace 1657 lost).isNone do
    throw (IO.userError "lost inactive operand")
  let some (SE.list [op,SE.list (rhs :: rest),body]) := ins[927]? | throw (IO.userError "psc form")
  let .list [n,_] := rhs | throw (IO.userError "first let binding")
  let change := fun (v : SE) => SE.list [op,.list (.list [n,v] :: rest),body]
  let captured := change a2
  let masked := change (bit false)
  if (formula extended captured).isSome || (replace 927 captured).isSome ||
      !checkRoot extended chosen masked || (replace 927 masked).isSome then
    throw (IO.userError "captured peer or changed inner disjunction")
  -- The two hb bodies agree at all pairs but list their cases differently.
  let some (SE.list [_,_,_,_,other]) := defs[122]? | throw (IO.userError "builtin hb")
  let reordered := relation "hb!177" other
  let alter := fun i d => interpret (bodies.map fun (j,r) => (j,if i == j then d else r))
  let some permuted := alter 116 reordered | throw (IO.userError "reordered hb body")
  unless grid.all (fun (i,j) =>
      let app := hb (ev i) (ev j)
      (value extended chosen .bool app).any fun v => value permuted chosen .bool app == some v) &&
      (link ins gen (defs.set 116 reordered)).isNone do
    throw (IO.userError "hb case order")
  let falseMo := relation "mo!176" (bit false)
  let some wrong := alter 128 falseMo | throw (IO.userError "typed alternative mo")
  if check wrong chosen modification || (link ins gen (defs.set 128 falseMo)).isSome ||
      (alter 122 reordered).isSome || (alter 128 (onEvent "mo!176" "Bool" (bit false))).isSome then
    throw (IO.userError "false mo, aliased hb or wrong arity")

open Skeleton.Installed Skeleton.Installed.Queue Skeleton.Installed.Queue.Packet in
open Silmaril.Logic.Smt (SE) in
private def overloadTests : IO Unit := do
  let parse := fun (s : String) => (one s).bind (Complete.resolve Complete.model)
  for text in ["(= (get_Int (specified_Int 8)) true)",
      "(= (get_Int 0) 0)",
      "(= (get_Int (specified_Int 1)) (get_Int (specified_Int 1)))",
      "(let ((a!1 (get_Int (specified_Int 1)))) true)",
      "(let ((a!1 (get_Int (specified_Int 1)))) (and (= a!1 1) (= a!1 (basic_ty (integer_bty (signed_ity int_ibty))))))",
      "(let ((a!1 (get_Int (specified_Int 1))) (a!2 (= a!1 1))) a!2)",
      "(let ((a!1 (get_Int (specified_Int 1))) (a!1 0)) (= a!1 1))",
      "((_ is specified_Ptr_PNVI) (specified_Int 8))",
      "((_ is unspecified_Int) 1)",
      "(ite true true (= (select 0 0) (base_loaded_int (specified_Int 1))))",
      "(= (__alloc_max!2 (addr_pnvi 4)) 67492)", "(= (is_atomic!3 1) false)",
      "(= (mod0 1) 0)", "(= (mod 1 2 3) 0)", "(= (+ 1 2 3 4) 10)"] do
    unless (one text).isSome && (parse text).isNone do
      throw (IO.userError s!"overload, sort or scope: {text}")
  for text in ["(= (mod (- 7) (- 3)) 2)", "(= (mod 19 0) 0)", "(= (mod0 123 (- 9)) 0)",
      "(= (__bmc_builtin_bin_exp!0 33) 1)",
      "(= (get_Int (specified_Int 9)) 9)",
      "(= (get_Int (unspecified_Int (basic_ty (integer_bty (signed_ity int_ibty))))) 0)",
      "(= (get_Int (specified_Int 7)) (basic_ty (integer_bty (signed_ity int_ibty))))",
      "(let ((a!1 7)) (let ((a!1 (get_Int (specified_Int 8))) (a!2 a!1)) (and (= a!1 8) (= a!2 7))))"] do
    unless (parse text).any (fun e => e.eval chosen .e0 .e0) do
      throw (IO.userError s!"failed typed expression: {text}")
  -- Project the array getter off a base value. Force the array sort with
  -- select/store. An update far outside the sample must affect equality.
  let arr := un "|get_(Array Int _base_Loaded_ty)|" (Complete.arrPart (un "rval!157" (ev .e6)))
  let k := neg "99999999999999999999"
  let elem := fun n => un "base_loaded_int" (Complete.spec n)
  let store := fun a n => app "store" [a,k,elem n]
  let atKey := fun a => bin "select" a k
  let changed := store arr "7"
  for (r,want) in [(eqn (atKey arr) (elem "0"),true),(eqn (atKey arr) (elem "1"),false),
      (eqn (atKey changed) (elem "7"),true),(eqn (bin "select" changed (.atom "0")) (elem "0"),true),
      (eqn arr changed,false),(eqn arr (store changed "0"),true)] do
    unless (Complete.resolve Complete.model r).any (fun t => t.eval chosen .e0 .e0 == want) do
      throw (IO.userError "array projection, representation or off-constructor value")
  let a := Cells.const (.integer (.specified 0))
  let b := Cells.const (.integer (.specified 1))
  if (a.store 0 b.fallback).equal b then throw (IO.userError "lost array default")

open Silmaril.Logic.Smt (SE) in
private def exchange (a b : SE) : Nat → SE → SE
  | 0,x => x
  | k+1,x => if x = a then b else match x with
    | .list xs => .list (xs.map (exchange a b k))
    | _ => x

open Skeleton.Installed Skeleton.Installed.Queue Skeleton.Installed.Queue.Packet
  Skeleton.Installed.Queue.Complete.Order in
open Silmaril.Logic.Smt (SE) in
private def extractionTests (ins ds : List SE) : IO Unit := do
  let rows := ins.zipIdx.map Prod.swap
  let selected := Extract.select rows
  let fs := Complete.model
  unless Extract.attachedOrder rows && selected.length == 300 &&
      selected.map Prod.fst == Extract.slots && Complete.verify fs chosen selected do
    throw (IO.userError "ordered equation support")
  let replace := fun i v => rows.set i (i,v)
  let some x := ins[424]? | throw (IO.userError "RF occurrence")
  let some y := ins[425]? | throw (IO.userError "RF occurrence")
  let some z := ins[1234]? | throw (IO.userError "fr candidate")
  let some hb := ins[1319]? | throw (IO.userError "ordinary hb")
  let some eco := ins[1172]? | throw (IO.userError "eco pivot")
  let r := ev .e3
  let w := un "rf_inv!155" r
  let backwards := exchange (loc r w) (loc w r) 32 x
  -- Both directions happen to hold here. Duplicate one pivot on
  -- the eco diagonal at E6 and substitute the other hb binding.
  for (i,t) in [(424,backwards),(424,Complete.wellFormed .e3 (pointer .e6)),
      (1172,exchange (ev .e1) (ev .e2) 32 eco),
      (1319,exchange (.atom "hb!177") (.atom "hb!145") 32 hb),(1235,z)] do
    unless (Complete.resolve fs t).any (fun e => e.eval chosen .e0 .e0) &&
        !Extract.attachedOrder (replace i t) do
      throw (IO.userError s!"same-truth substitution at {i}")
  let swapped := (replace 424 y).set 425 (425,x)
  for bad in [swapped,replace 425 x,rows.eraseIdx 1235,rows.eraseIdx 465,
      rows.set 424 (425,x),replace 479 (bit true)] do
    if Extract.attachedOrder bad then throw (IO.userError "moved or lost ordered root")
  -- Remove the two integer uses of a!20, retaining the overloaded
  -- getter. Two complete typings now survive in the actual RF tree.
  let ambiguous := exchange (bin ">=" (Complete.varAt 20) Complete.lo) (bit true) 32
    (exchange (bin "<=" (Complete.varAt 20) Complete.hi) (bit true) 32 x)
  unless ((Complete.alternatives fs [] 24 ambiguous).filterMap (expect .bool)).length == 2 &&
      (Complete.resolve fs ambiguous).isNone && !Extract.attachedOrder (replace 424 ambiguous) do
    throw (IO.userError "RF getter ambiguity")
  let altered := fun i t => (interpret ((ds.set i t).zipIdx.map Prod.swap)).map (· ++ Complete.defaults)
  let some asym := altered 134 (relation "same_loc!154" (cases2 [(.e3,.e2)] false)) |
    throw (IO.userError "alternate location table")
  unless (Complete.resolve asym x).any (fun e => !e.eval chosen .e0 .e0) &&
      (Complete.resolve asym backwards).any (fun e => e.eval chosen .e0 .e0) do
    throw (IO.userError "read-to-writer orientation")
  -- Even an inactive writer must have the installed static role.
  let some role := altered 132 (onEvent "etype!161" "EventType"
    (cases1 [(.e3,.atom "Load"),(.e4,.atom "Load"),(.e6,.atom "Load")] (.atom "Store"))) |
    throw (IO.userError "alternate role")
  unless (project role chosen).isSome &&
      (selected.filter fun row => !Complete.verify role chosen [row]).map Prod.fst == [483] do
    throw (IO.userError "inactive role partition")
  -- A genuinely different definition can still satisfy the same roots.
  let clocks := onEvent "co_clk!153" "Int"
    (cases1 [(.e5,.atom "6"),(.e2,.atom "4"),(.e0,.atom "0")] (.atom "2"))
  let some alt := altered 94 clocks | throw (IO.userError "alternate clocks")
  let some u := project alt chosen | throw (IO.userError "alternate projection")
  unless Complete.verify alt chosen selected && u.choices.clock 2 == 4 &&
      u.choices.clock 4 == 2 && u.choices.clock 5 == 6 &&
      decide (WitnessSmt.InstalledOrder.Equations u.fixed u.choices u.layers) do
    throw (IO.userError "lost clock interpretation")

open Skeleton.Installed Skeleton.Installed.Queue Skeleton.Installed.Queue.Packet
  Skeleton.Installed.Queue.Complete.Order in
open Silmaril.Logic.Smt (SE) in
private def selectedValueTests (ins ds : List SE) : IO Unit := do
  let rows := ins.zipIdx.map Prod.swap
  let roots := Extract.selectValues rows
  unless Extract.attachedValues rows && roots.length == 302 &&
      roots.map Prod.fst == 2 :: 18 :: Extract.slots && Complete.verify Complete.model chosen roots do
    throw (IO.userError "selected value support")
  let some low := ins[2]? | throw (IO.userError "lower limit")
  let some high := ins[18]? | throw (IO.userError "upper limit")
  let some unsigned := ins[24]? | throw (IO.userError "unsigned limit")
  let rev := eqn (.atom "2147483647") Complete.hi
  for changed in [(rows.set 2 (2,high)).set 18 (18,low),rows.set 18 (18,rev),
      rows.set 18 (18,unsigned),rows.set 18 (18,low)] do
    unless !Extract.attachedValues changed && Extract.attachedOrder changed &&
        Complete.verify Complete.model chosen (Extract.selectLimits changed) do
      throw (IO.userError "same-truth bound replacement")
  let bad := eqn Complete.lo (bit false)
  unless (Complete.resolve Complete.model bad).isNone &&
      !Extract.attachedValues (rows.set 2 (2,bad)) && !Extract.attachedValues (rows.eraseIdx 2) &&
      !Extract.attachedValues (rows.set 2 (18,low)) do
    throw (IO.userError "ill-typed or missing signed limit")
  let table := fun xs : List SE => (interpret (xs.zipIdx.map Prod.swap)).map (· ++ Complete.defaults)
  let fields := fun r w =>
    let reads := cases1 [(.e6,Complete.wrap (Complete.spec "31"))] (Complete.wrap r)
    let writes := cases1 [(.e5,Complete.wrap (Complete.spec "31")),(.e2,Complete.wrap w)]
      (Complete.wrap (Complete.spec "18"))
    (ds.set 99 (onEvent "rval!157" "Loaded_ty" reads)).set 117 (onEvent "wval!156" "Loaded_ty" writes)
  let rf := Extract.select rows |>.take 2
  let noneVal := Complete.unspec
  let int := un "specified_Int"
  for (pos,displayPos,old,n) in [(2,75,neg "2147483648",neg "2147483649"),
      (18,10,SE.atom "2147483647",SE.atom "2147483648")] do
    let xs := fields (int n) noneVal
    let some orig := xs[displayPos]? | throw (IO.userError "display limit")
    let some fs := table (xs.set displayPos (exchange old n 8 orig)) |
      throw (IO.userError "wider limits")
    let some u := project fs chosen | throw (IO.userError "wider projection")
    -- The 300 order roots permit a wider range. Exactly the added
    -- endpoint fails, and the fixed signed value obligation fails too.
    unless Complete.inventoryOK fs && u.choices.rf 3 == 2 &&
        !u.fixed.value.check 3 2 &&
        (roots.filter fun row => !Complete.verify fs chosen [row]).map Prod.fst == [pos] do
      throw (IO.userError s!"missing range obligation at {pos}")
    for (r,w,ok) in [(int n,noneVal,false),(int old,noneVal,true),(noneVal,noneVal,false),
        (int n,int n,true),(int old,int n,false)] do
      let some fixed := table (fields r w) | throw (IO.userError "scalar fields")
      let some v := project fixed chosen | throw (IO.userError "scalar projection")
      unless Complete.verify fixed chosen rf == ok && v.fixed.value.check 3 2 == ok do
        throw (IO.userError s!"specified and unspecified scalar cases at {pos}")
  -- Store E1 has the same integer as E2 here. Its stale selection
  -- passes the RF payload test but fails the order constraints.
  let inv := onEvent "rf_inv!155" "Event" (cases1 [(.e6,ev .e5)] (ev .e1))
  let some stale := table ((fields (Complete.spec "18") (Complete.spec "18")).set 112 inv) |
    throw (IO.userError "stale inverse")
  let some v := project stale chosen | throw (IO.userError "stale projection")
  unless v.choices.rf 3 == 1 && v.fixed.value.check 3 1 && Complete.verify stale chosen rf &&
      !Complete.verify stale chosen (Extract.select rows) do
    throw (IO.userError "equal scalar from stale writer")
  let mismatch := ds.set 99 (onEvent "rval!157" "Loaded_ty" (Complete.wrap (Complete.spec "18")))
  let some last := table mismatch |
    throw (IO.userError "reload mismatch")
  unless (rf.filter fun row => !Complete.verify last chosen [row]).map Prod.fst == [425] do
    throw (IO.userError "second RF payload")
  -- Disable just the reload in this RF-only check. Its value still
  -- disagrees, but the implication no longer constrains the read.
  let guards := onEvent "guard!162" "Bool" (cases1 [(.e4,bit false),(.e6,bit false)] (bit true))
  let some off := table (mismatch.set 103 guards) | throw (IO.userError "reload guard")
  let some inactive := project off chosen | throw (IO.userError "inactive reload projection")
  unless !inactive.fixed.active 6 && !inactive.fixed.value.check 6 (inactive.choices.rf 6) &&
      Complete.verify off chosen rf do
    throw (IO.userError "inactive RF payload")

open Skeleton.Installed Skeleton.Installed.Queue Skeleton.Installed.Queue.Packet
  Skeleton.Installed.Queue.Complete.Order in
open Silmaril.Logic.Smt (SE) in
private def profileTests (ins ds : List SE) : IO Unit := do
  let rows := ins.zipIdx.map Prod.swap
  let sites := Extract.selectSites rows
  let roots := Extract.selectProfile rows
  unless Extract.attachedProfile rows && sites.length == 188 && roots.length == 476 &&
      roots.map Prod.fst == Extract.profileSlots && Complete.verify Complete.model chosen roots do
    throw (IO.userError "combined structural support")
  -- None of these roots checks the Event-to-aid assignment.
  let wrong := ds.set 104 (onEvent "aid!164" "Int" (.atom "0"))
  let some wrongIds := interpret (wrong.zipIdx.map Prod.swap) |
    throw (IO.userError "alternate aids")
  let wrongIds := wrongIds ++ Complete.defaults
  unless Complete.inventoryOK wrongIds && Complete.verify wrongIds chosen roots &&
      Complete.verify wrongIds chosen (Extract.selectOperands rows) && (project wrongIds chosen).isNone do
    throw (IO.userError "missing projection premise")
  let some a := ins[375]? | throw (IO.userError "ASW")
  let some b := ins[376]? | throw (IO.userError "ASW")
  let some mixed := ins[548]? | throw (IO.userError "mixed location")
  let renamed := exchange a1 a2 16 mixed
  -- All replacements stay true, including the opposite mixed cell.
  for bad in [(rows.set 375 (375,b)).set 376 (376,a),rows.set 375 (375,b),
      rows.set 548 (548,renamed),rows.set 560 (560,mixed),rows.set 130 (130,bit true)] do
    unless !Extract.attachedProfile bad && Extract.attachedValues bad &&
        Complete.verify Complete.model chosen (Extract.selectSites bad) do
      throw (IO.userError "same-truth structural substitution")
  for i in [99,115,326,420,476,497,562] do
    if Extract.attachedProfile (rows.eraseIdx i) then throw (IO.userError s!"lost slot {i}")
  let check := fun (xs : List SE) (bad : List Nat) (profile : Bool) => do
    let some fs := (interpret (xs.zipIdx.map Prod.swap)).map (· ++ Complete.defaults) |
      throw (IO.userError "site definitions")
    let some u := project fs chosen | throw (IO.userError "site projection")
    let actual := (sites.filter fun row => !Complete.verify fs chosen [row]).map Prod.fst
    unless Complete.inventoryOK fs && actual == bad &&
        decide (WitnessSmt.InstalledOrder.Profile u.fixed 0) == profile do
      throw (IO.userError s!"expected site failures {bad}, got {actual}")
    if bad == [420] && !Complete.verify fs chosen (Extract.selectValues rows) then
      throw (IO.userError "ASW change affected earlier support")
  let unaryField := fun i name sort xs z => ds.set i (onEvent name sort (cases1 xs z))
  for (v,k) in [(Event.e0,472),(.e1,473)] do
    check (unaryField 103 "guard!162" "Bool" [(.e4,bit false),(v,bit false)] (bit true)) [k] false
  check (ds.set 103 (onEvent "guard!162" "Bool" (bit true))) [476] false
  check (unaryField 131 "tid!163" "Int" [(.e0,neg "1"),(.e1,neg "1")] (.atom "0")) [466] false
  check (unaryField 132 "etype!161" "EventType"
    [(.e1,.atom "Load"),(.e3,.atom "Load"),(.e6,.atom "Load")] (.atom "Store")) [480] false
  -- Override a single ordered cell, keeping all other cases intact.
  for (i,x,y,v,k) in [(137,Event.e2,Event.e3,false,334),(137,.e3,.e2,true,360),
      (137,.e0,.e1,true,373),(93,.e0,.e3,true,420),
      (134,.e2,.e3,false,548),(134,.e3,.e2,false,560)] do
    let some (SE.list [op,n,args,ty,old]) := ds[(i : Nat)]? | throw (IO.userError "relation body")
    let atPair := bin "and" (eqn (.atom "x!0") (ev x)) (eqn (.atom "x!1") (ev y))
    check (ds.set i (.list [op,n,args,ty,Complete.choose atPair (bit v) old])) [k] false
  let addr := fun n => un "addr_pnvi" (.atom n)
  -- A short inclusive maximum still contains every active base.
  check (unaryField 133 "addr_max!158" "Addr_PNVI"
    [(.e4,addr "67487"),(.e2,addr "67490")] (addr "67491")) [495] true
  -- Move E6 to the inactive null span and recompute both directed
  -- location cells for every pair. Only the pointer link blocks it.
  let out := [Event.e4,.e6]
  let different := grid.filter fun (i,j) => out.contains i != out.contains j
  let moved := (ds.set 81 (decl "_506_570!131" [] "Ptr_PNVI" (.atom "null_pnvi"))).set 134
    (relation "same_loc!154" (cases2 different false))
  let moved := moved.set 96 (onEvent "addr!159" "Addr_PNVI"
    (cases1 (out.map (·,addr "67484")) (addr "67488")))
  check (moved.set 133 (onEvent "addr_max!158" "Addr_PNVI"
    (cases1 (out.map (·,addr "67487")) (addr "67491")))) [99] false
  -- The structural subset also permits the other arm on a shifted
  -- allocation. No assertion here solves the SSA comparison.
  let alt := (ds.set 40 (decl "_488_545!106" [] "Bool" (bit true))).set 34 (allocated "_502_546!107")
  let alt := (alt.set 62 (decl "_503_547!108" [] "Loaded_Int" (Complete.spec "23"))).set 103
    (onEvent "guard!162" "Bool" (cases1 [(.e5,bit false)] (bit true)))
  let alt := (alt.set 96 (onEvent "addr!159" "Addr_PNVI" (addr "67488"))).set 133
    (onEvent "addr_max!158" "Addr_PNVI" (addr "67491"))
  let alt := alt.set 134 (relation "same_loc!154" (bit true))
  check (alt.map fun t => exchange (.atom "67488") (.atom "80000") 16
    (exchange (.atom "67491") (.atom "80003") 16 t)) [] true

open Skeleton.Installed Skeleton.Installed.Queue Skeleton.Installed.Queue.Packet
  Skeleton.Installed.Queue.Complete.Order in
open Silmaril.Logic.Smt (SE) in
private def checkedSupport (xs : List SE) (defaults : Table) (support : Rows) (bad : List Nat) :
    IO (Table × View) := do
  -- Require resolution even for the failing rows. An absent or
  -- ill-typed interpretation cannot count as a counterexample.
  let signature := fun (fs : Table) => fs.map fun (n,b) => (n,b.arity,b.body.1)
  let some fs := (interpret (xs.zipIdx.map Prod.swap)).map (· ++ defaults) |
    throw (IO.userError "support definitions")
  let some u := project fs chosen | throw (IO.userError "support projection")
  let some bits := support.mapM (fun r => (Complete.resolve fs r.2).map
      fun e => (r.1,e.eval chosen .e0 .e0)) | throw (IO.userError "support typing")
  let actual := (bits.filter fun r => !r.2).map Prod.fst
  unless Complete.inventoryOK fs && signature fs == signature Complete.model && actual == bad do
    throw (IO.userError s!"expected support failures {bad}, got {actual}")
  pure (fs,u)

open Skeleton.Installed Skeleton.Installed.Queue Skeleton.Installed.Queue.Packet
  Skeleton.Installed.Queue.Complete.Order in
open Silmaril.Logic.Smt (SE) in
private def returnTests (ins ds : List SE) : IO Unit := do
  let rows := ins.zipIdx.map Prod.swap
  let roots := Extract.selectReturn rows
  unless Extract.attachedReturn rows && roots.length == 497 &&
      roots.map Prod.fst == Extract.returnSlots && Complete.verify Complete.model chosen roots do
    throw (IO.userError "named return support")
  let some fetch := ins[98]? | throw (IO.userError "return fetch")
  let some copy := ins[100]? | throw (IO.userError "return copy")
  let some result := ins[176]? | throw (IO.userError "return binding")
  let name := SE.atom Complete.resultName
  -- All replacements remain true, even the one losing the exact name.
  for (i,t) in [(98,exchange Complete.finalArg Complete.lastLoad 16 fetch),
      (100,eqn Complete.lastLoad Complete.finalArg),
      (176,exchange name Complete.lastLoad 32 result)] do
    let changed := rows.set i (i,t)
    unless !Extract.attachedReturn (rows.eraseIdx i) && Extract.attachedDecision changed &&
        !Extract.attachedReturn changed && Complete.verify Complete.model chosen (Extract.returnCuts changed) do
      throw (IO.userError s!"missing or substituted return {i}")
  let swapped := (rows.set 98 (98,copy)).set 100 (100,fetch)
  if Extract.attachedReturn swapped then throw (IO.userError "swapped return rows")
  -- Reject a getter with neither legal result sort and ill-scoped or
  -- ill-typed unused alternatives of the nested conversion.
  for t in [exchange (Complete.nVar 572) Complete.lastLoad 16 fetch,
      exchange (Complete.remVar 574) (bit true) 32 result,
      exchange (Complete.remVar 576) a1 32 result] do
    if (Complete.resolve Complete.model t).isSome then throw (IO.userError "return typing")
  -- The outer a!1 RHS cannot see its own binder. An extra global
  -- would make that bad term type-check, so we preserve lookup failures.
  let shadow : Table := ("a!1",⟨.zero,⟨.int,.lit 7⟩⟩) :: Complete.model
  let selfRef := exchange (Complete.remVar 576) a1 32 result
  unless Complete.inventoryOK shadow && (Complete.resolve shadow selfRef).isSome &&
      !(Extract.returnNames.all fun n =>
        (Complete.model.lookup n).isSome || (shadow.lookup n).isNone) do
    throw (IO.userError "negative return lookup")
  let check := fun xs defaults bad expected => do
    let (fs,u) ← checkedSupport xs defaults roots bad
    unless u.choices.rf 6 == 5 && (u.row 6).payload == .specified 31 &&
        value fs chosen .lint name == some expected do
      throw (IO.userError "changed reload or unexpected named result")
  -- Keep the same specified load, and isolate each missing implication.
  let answer := fun x => ds.set 76 (decl Complete.resultName [] "Loaded_Int" x)
  let wrong := answer (Complete.spec "32")
  let number := wrong.set 0 (decl "n_457_572!133" [] "Int" (.atom "32"))
  let arg := fun xs x => List.set xs 33 (decl "_507_571!132" [] "Loaded_Int" x)
  check wrong Complete.defaults [176] (.specified 32)
  check number Complete.defaults [98] (.specified 32)
  check (arg number (Complete.spec "32")) Complete.defaults [100] (.specified 32)
  check (arg (answer Complete.unspec) Complete.unspec) Complete.defaults [100] (.unspecified signedInt)
  check (answer Complete.unspec) Complete.defaults [176] (.unspecified signedInt)
  -- The four unprinted adjustments still type-check with different
  -- values. The same return follows since the fetched value fits.
  let adjust : List (String × Int) := [("dlt_395_573!134",-8),("r_396_574!135",2147483649),
    ("dlt_395_575!136",4),("r_396_576!137",-1)]
  let changed := Complete.defaults.map fun (n,b) =>
    match adjust.lookup n with
    | some z => (n,⟨.zero,⟨.int,.lit z⟩⟩)
    | none => (n,b)
  unless adjust.all (fun (n,z) => value changed chosen .int (.atom n) == some z) do
    throw (IO.userError "missing adjustment mutation")
  check ds changed [] (.specified 31)
  -- A stale selector preserves all three new roots, yet breaks E6 RF.
  let inv := onEvent "rf_inv!155" "Event" (ev .e2)
  let some stale := interpret ((ds.set 112 inv).zipIdx.map Prod.swap) |
    throw (IO.userError "stale return table")
  let fs := stale ++ Complete.defaults
  let some u := project fs chosen | throw (IO.userError "stale return projection")
  let some rf := ins[425]? | throw (IO.userError "reload RF")
  unless u.choices.rf 6 == 2 && Complete.verify fs chosen (Extract.returnCuts rows) &&
      (Complete.resolve fs rf).any (fun t => !t.eval chosen .e0 .e0) &&
      !Complete.verify fs chosen roots do
    throw (IO.userError "return from stale writer")

open Skeleton.Installed Skeleton.Installed.Queue Skeleton.Installed.Queue.Packet
  Skeleton.Installed.Queue.Complete.Order in
open Silmaril.Logic.Smt (SE) in
private def decisionTests (ins ds alt disabled : List SE) : IO Unit := do
  let rows := ins.zipIdx.map Prod.swap
  let roots := Extract.selectDecision rows
  unless Extract.attachedDecision rows && roots.length == 494 &&
      roots.map Prod.fst == Extract.decisionSlots && Complete.verify Complete.model chosen roots do
    throw (IO.userError "decision support")
  for i in Extract.decisionRows.map Prod.fst do
    if Extract.attachedDecision (rows.eraseIdx i) then throw (IO.userError s!"lost decision {i}")
  let some a := ins[145]? | throw (IO.userError "outer fetch")
  let some b := ins[155]? | throw (IO.userError "inner fetch")
  let some x := ins[158]? | throw (IO.userError "inner result")
  for bad in [rows.set 145 (145,b),(rows.set 145 (145,b)).set 155 (155,a),
      rows.set 158 (158,exchange a1 (Complete.varAt 7) 32 x)] do
    unless Extract.attachedOperands bad && !Extract.attachedDecision bad &&
        Complete.verify Complete.model chosen (Extract.decisionCuts bad) do
      throw (IO.userError "true decision substitution")
  -- Even the unselected seq_1 path needs a well-typed Boolean.
  let some flag := ins[135]? | throw (IO.userError "branch")
  for (i,t) in [(135,exchange (.atom "seq_1!141") (.atom "0") 16 flag),
      (155,exchange Complete.inner.a (bit false) 16 b)] do
    unless !Extract.attachedDecision (rows.set i (i,t)) && (Complete.resolve Complete.model t).isNone do
      throw (IO.userError "ill-typed decision alternative")
  let check := fun xs defaults support bad =>
    Prod.snd <$> checkedSupport xs defaults support bad
  let defaults := Complete.defaults
  let flipped := defaults.map fun (n,b) =>
    if n == "seq_1!141" then (n,⟨.zero,⟨.bool,.lit true⟩⟩) else (n,b)
  let changed := flipped.map fun (n,b) =>
    if n == "dlt_395_523!84" then (n,⟨.zero,⟨.int,.lit 99⟩⟩) else (n,b)
  let _ ← check ds changed roots []
  let _ ← check disabled defaults roots []
  -- Use the existing true-mask interpretation. Mutate only comparison
  -- bindings and check a single false position among all 494 each time.
  let loaded := fun n z => decl n [] "Loaded_Int" (Complete.spec z)
  let int := fun n z => decl n [] "Int" (.atom z)
  let z0 := alt.set 48 (int "_490_544!105" "0")
  let test0 := z0.set 14 (loaded "_489_543!104" "0")
  let fetch1 := test0.set 88 (int "_493_533!94" "1")
  let outer1 := fetch1.set 27 (loaded "_491_531!92" "1")
  let fetch17 := outer1.set 85 (int "_498_521!82" "17")
  let inner17 := fetch17.set 36 (loaded "_496_519!80" "17")
  for (i,xs) in [(135,alt),(134,z0),(159,test0),(145,fetch1),(158,outer1),(155,fetch17),(157,inner17)] do
    let u ← check xs defaults roots [i]
    unless u.fixed.active 4 && !u.fixed.active 5 && u.choices.rf 6 == 4 &&
        (u.row 3).payload == .specified 18 && (u.row 6).payload == .specified 23 do
      throw (IO.userError s!"changed omitted-root projection at {i}")
  -- A comparison against 18 would make the true arm consistent.
  let some args := ins[157]? | throw (IO.userError "comparison literal")
  let wrong := exchange (Complete.spec "17") (Complete.spec "18") 16 args
  let equal := (outer1.set 61 (loaded "_497_520!81" "18")).set 26 (int "_499_522!83" "18")
  let moved := rows.set 157 (157,wrong)
  if Extract.attachedDecision moved then throw (IO.userError "changed comparison literal")
  let _ ← check equal defaults roots [157]
  let _ ← check equal defaults (Extract.selectDecision moved) []
  -- Without 157, an unspecified left argument propagates through both
  -- comparisons and disables the fetches. Now the sequence bit matters.
  let undef := fun n => decl n [] "Loaded_Int" Complete.unspec
  let xs := ((alt.set 36 (undef "_496_519!80")).set 27 (undef "_491_531!92")).set 14
    (undef "_489_543!104")
  let _ ← check xs defaults roots [157]
  let _ ← check xs flipped roots [135,157]

open Skeleton.Installed Skeleton.Installed.Queue Skeleton.Installed.Queue.Packet
  Skeleton.Installed.Queue.Complete.Order in
open Silmaril.Logic.Smt (SE) in
private def operandTests (ins ds : List SE) : IO Unit := do
  let rows := ins.zipIdx.map Prod.swap
  let roots := Extract.selectOperands rows
  unless Extract.attachedOperands rows && roots.length == 487 &&
      roots.map Prod.fst == Extract.operandSlots && Complete.verify Complete.model chosen roots do
    throw (IO.userError "reader operand support")
  for i in Extract.operandRows.map Prod.fst do
    if Extract.attachedOperands (rows.eraseIdx i) then throw (IO.userError s!"lost operand {i}")
  -- Even the adjacent conversions with different SSA numbers are true.
  for (i,j) in [(113,107),(128,122),(168,170),(507,508),(512,513)] do
    let some x := ins[i]? | throw (IO.userError "original operand")
    let some y := ins[j]? | throw (IO.userError "substitute operand")
    for bad in [rows.set i (i,y),(rows.set i (i,y)).set j (j,x)] do
      unless !Extract.attachedOperands bad && Extract.attachedProfile bad &&
          Complete.verify Complete.model chosen (Extract.operandCuts bad) do
        throw (IO.userError s!"true operand substitution {i}/{j}")
  let some get := ins[113]? | throw (IO.userError "guarded fetch")
  let wrong := exchange Complete.noArg (bit true) 16 get
  unless (Complete.resolve Complete.model wrong).isNone &&
      !Extract.attachedOperands (rows.set 113 (113,wrong)) do
    throw (IO.userError "ill-typed fetch")
  let check := fun (xs : List SE) (support : Rows) (bad : List Nat) => do
    let some fs := (interpret (xs.zipIdx.map Prod.swap)).map (· ++ Complete.defaults) |
      throw (IO.userError "operand definitions")
    let some u := project fs chosen | throw (IO.userError "operand projection")
    let actual := (support.filter fun r => !Complete.verify fs chosen [r]).map Prod.fst
    unless Complete.inventoryOK fs && actual == bad do
      throw (IO.userError s!"expected operand failures {bad}, got {actual}")
    pure u
  let spec := Complete.spec
  let put := fun (xs : List SE) (yes no : SE) =>
    xs.set 117 (onEvent "wval!156" "Loaded_ty" (cases1
      [(.e1,Complete.wrap (spec "17")),(.e2,Complete.wrap (spec "18")),
       (.e4,Complete.wrap yes),(.e5,Complete.wrap no)] (Complete.wrap Complete.unspec)))
  let last := fun (xs : List SE) z =>
    (xs.set 9 (decl "load__506_570!142" [] "Loaded_Int" (spec z))).set 99
      (onEvent "rval!157" "Loaded_ty" (cases1 [(.e6,Complete.wrap (spec z))] (Complete.wrap (spec "18"))))
  let some original := project Complete.model chosen | throw (IO.userError "original reader")
  let val := value Complete.model chosen
  unless !original.fixed.active 4 && (original.row 4).payload == .specified (-2147483650) &&
      val .lint Complete.yesArg == some (.specified 71) && val .bool Complete.unsigned == some false &&
      val .int (Complete.nVar 548) == some (-2147483651) &&
      val .int (Complete.remVar 552) == some (-2147483650) do
    throw (IO.userError "disabled signed adjustment")
  -- Change only E4's result. Its unguarded equation is still necessary.
  let some orig := ds[117]? | throw (IO.userError "wval")
  let changed := ds.set 117 (exchange (neg "2147483650") (.atom "23") 32 orig)
  let u ← check changed rows [512]
  unless !u.fixed.active 4 && (u.row 4).payload == .specified 23 do
    throw (IO.userError "inactive payload equation")
  -- Disabled n need not equal the argument 71. Even specifiedness can
  -- vary if the unconditional equation follows the changed argument.
  let n23 := decl "n_457_548!109" [] "Int" (.atom "23")
  let _ ← check (changed.set 92 n23) roots []
  let off := ds.set 62 (decl "_503_547!108" [] "Loaded_Int" Complete.unspec)
  let disabled := put off Complete.unspec (spec "31")
  let u ← check disabled roots []
  unless (u.row 4).payload == .unspecified signedInt do throw (IO.userError "undefined arm")
  -- The initializer needs both its literal and the numeric fetch.
  let init := ds.set 58 (decl "_510_512!73" [] "Loaded_Int" (spec "16"))
  let _ ← check init roots [168,170]
  let some w := ds[117]? | throw (IO.userError "initializer wval")
  let init16 := (ds.set 57 (decl "n_457_513!74" [] "Int" (.atom "16"))).set 117
    (exchange (spec "17") (spec "16") 32 w)
  let _ ← check init16 roots [168]
  let _ ← check (init16.set 58 (decl "_510_512!73" [] "Loaded_Int" (spec "16"))) roots [170]
  let altered := ds.set 74 (decl "n_457_560!121" [] "Int" (.atom "32"))
  let u ← check (last (put altered (un "specified_Int" (neg "2147483650")) (spec "32")) "32") roots [113]
  unless u.choices.rf 6 == 5 && (u.row 6).payload == .specified 32 do
    throw (IO.userError "missing enabled fetch")
  -- Exchange arm dependencies, clocks, locations and selector results,
  -- keeping the original aid assignment. Only the 487 roots are tested.
  let tmp := SE.atom "exchange_event"
  let swap := fun t => exchange tmp (ev .e5) 64
    (exchange (ev .e5) (ev .e4) 64 (exchange (ev .e4) tmp 64 t))
  let alt := ds.zipIdx.map fun (t,i) =>
    if [94,96,103,108,111,112,116,128,129,133,134].contains i then swap t else t
  let alt := (alt.set 40 (decl "_488_545!106" [] "Bool" (bit true))).set 34 (allocated "_502_546!107")
  let alt := (alt.set 37 (decl "_504_558!119" [] "Ptr_PNVI" (.atom "null_pnvi"))).set 62
    (decl "_503_547!108" [] "Loaded_Int" (spec "23"))
  let alt := last (put (alt.set 92 n23) (spec "23") (spec "31")) "23"
  decisionTests ins ds alt disabled
  let u ← check alt roots []
  unless u.fixed.active 4 && !u.fixed.active 5 && u.choices.rf 3 == 2 && u.choices.rf 6 == 4 &&
      (u.row 3).payload == .specified 18 && (u.row 6).payload == .specified 23 do
    throw (IO.userError "alternate enabled store")
  let alt24 := alt.set 92 (decl "n_457_548!109" [] "Int" (.atom "24"))
  let _ ← check alt24 roots [128,512]
  let _ ← check (last (put alt24 (spec "24") (spec "31")) "24") roots [128]

open Skeleton.Installed Skeleton.Installed.Queue Skeleton.Installed.Queue.Packet in
open Silmaril.Logic.Smt (SE) in
private def completeTests (ins gen ds : List SE) (m : Observed.Projection.Model.Sample) : IO Unit := do
  let fs := Complete.model
  if h : Complete.attached ins gen ds = true then
    have _ := Complete.linked h
  else throw (IO.userError "complete queue attachment")
  unless fs.length == 180 && Complete.inventoryOK fs && Complete.verify fs chosen Complete.allRows &&
      (Complete.allRows.filter fun r => !(Complete.resolve fs r.2).any
        (fun e => e.eval counter .e0 .e0)).map Prod.fst == [490,497] do
    throw (IO.userError "full queue truth or counter-completion")
  extractionTests ins ds
  selectedValueTests ins ds
  profileTests ins ds
  operandTests ins ds
  returnTests ins ds
  queueSample fs m
  let some view := Complete.sample fs chosen | throw (IO.userError "loaded projection")
  let values := m.rows.filterMap fun r => r.cell.map fun c => (Int.ofNat r.aid,c.value)
  let projected := view.values.map fun (i,v) => (i,match v with
    | .specified x => some x
    | .unspecified _ => none)
  let matrix := m.pairs.map fun p => ((Int.ofNat p.ends.1,Int.ofNat p.ends.2),p.loc,p.rf)
  let edges := view.pairs.filterMap fun (ij,_,rf) => if rf then some ij else none
  unless view == Complete.expected && Complete.sample fs counter == some view &&
      values.Perm projected && matrix.Perm view.pairs && view.result == .specified m.returned &&
      edges.Perm (m.reported.map fun (i,j) => (Int.ofNat i,Int.ofNat j)) do
    throw (IO.userError "scoped values, matrix, RF report or result")
  let same := Complete.wellFormed .e3 (pointer .e6)
  let some x := ins[424]? | throw (IO.userError "first RF")
  let some y := ins[425]? | throw (IO.userError "second RF")
  let replace := fun a b => Complete.attached ((ins.set 424 a).set 425 b)
    ((gen.set 245 a).set 246 b) ds
  unless (Complete.resolve fs same).any (fun t => t.eval chosen .e0 .e0) &&
      !replace same y && !replace y x && !replace x x &&
      !Complete.attached (ins.eraseIdx 112) gen ds &&
      !Complete.attached (ins.set 159 (bit true)) gen ds &&
      !Complete.attached (ins.set 512 (bit true)) (gen.set 333 (bit true)) ds do
    throw (IO.userError "same-valued pointer, synchronized order or missing occurrence")
  let modBody := fun ty v => decl "mod0" [un "x!0" (.atom "Int"),un "x!1" (.atom ty)] "Int" (.atom v)
  let changed := modBody "Int" "1"
  let some alt := interpret ((ds.set 100 changed).zipIdx.map Prod.swap) |
    throw (IO.userError "well-typed alternate mod0")
  unless (definition (modBody "Event" "0")).isNone &&
      Complete.verify (alt ++ Complete.defaults) chosen Complete.allRows &&
      !Complete.attached ins gen (ds.set 100 changed) &&
      !Complete.inventoryOK (("|seq_0!140|",scDecl.2) :: fs) do
    throw (IO.userError "unused definition, formal or quoted alias")
  overloadTests

open Skeleton.Installed Observed.Projection.Model in
private def installedTests (m : Sample) : IO Unit := do
  let ins ← printerForms "installed"
  let gen ← printerForms "generic"
  let defs ← printerForms "interpretation"
  unless m.session == "0114c17a-09a0-40c5-954c-c77d76dd4ea2" && m.count == ins.length do
    throw (IO.userError "installed scope")
  let t ← match ok : Queue.Relations.link ins gen defs with
    | none => throw (IO.userError "ordered installed packet")
    | some t =>
      have h := (connected (Queue.Relations.linked ok).earlier.earlier).1
      have _ := base_iff h
      have _ := max_iff h
      pure t
  queueTests ins gen defs
  relationTests ins gen defs
  completeTests ins gen defs m
  queueSample Queue.Packet.table m
  queueSample Queue.Relations.extended m
  let some r490 := ins[490]? | throw (IO.userError "short installed")
  let some r497 := ins[497]? | throw (IO.userError "short installed")
  let some f96 := defs[96]? | throw (IO.userError "short display")
  let some d := t.model | throw (IO.userError "selected model definitions")
  let obs := m.rows.map fun r =>
    (⟨r.aid,if r.read then .load else .store,r.clock,r.cell.map fun c => (c.base,c.last)⟩ : Observation)
  unless obs.Perm (events.map d.observe) && d.observe .e4 == ⟨4,.store,1,none⟩ do
    throw (IO.userError "printed Event interpretations disagree with sampled rows")
  -- Keep Generic and installed synchronized. Truth alone must not pass.
  let some taut := one "(= (addr!159 |#E_4|) (addr!159 |#E_4|))" | throw (IO.userError "syntax")
  unless (Skeleton.Installed.decode taut).isSome do throw (IO.userError "typed substitute")
  let some off := one (maxText.replace " 3)" " 4)") | throw (IO.userError "offset syntax")
  for (i,j,r) in [(490,311,taut),(497,318,taut),(490,311,r497),(497,318,r490),(497,318,off)] do
    if (connect (ins.set i r) (gen.set j r) defs).isSome then
      throw (IO.userError "accepted changed occurrence")
  if (connect ins (gen.set 311 taut) defs).isSome ||
      (connect (ins.eraseIdx 490) gen defs).isSome ||
      (connect ins gen (defs.set 0 f96)).isSome then
    throw (IO.userError "stage, count or duplicate name")
  for text in [maxText.replace "get_index_pnvi" "get_addr",
      maxText.replace "(get_addr _502_546!107)" "a!1",baseText.replace "|#E_4|" "|#E_7|",
      baseText.replace "_502_546!107" "a!1"] do
    let some x := one text | throw (IO.userError "bad term syntax")
    if (Skeleton.Installed.decode x).isSome then throw (IO.userError "sort or scope")
  for name in ["|addr!159|","get_addr","|#E_4|"] do
    let some x := one s!"(define-fun {name} () Int 0)" | throw (IO.userError "alias syntax")
    if (connect ins gen (defs.set 0 x)).isSome then throw (IO.userError "name collision")
  let some base := definitions.lookup 96 | throw (IO.userError "base definition")
  for text in [base.replace "67484" "67488",base.replace "67488" "67484",
      base.replace "Event" "Int",base.replace "= x!0" "= x!1"] do
    let some x := one text | throw (IO.userError "mutated definition syntax")
    if (connect ins gen (defs.set 96 x)).isSome then throw (IO.userError "changed display")

-- Rebuild all named relations for each mutation. In particular, stale
-- and future sources still pass the base test with equal payloads.
open WitnessSmt InstalledOrder in
private def orderTests : IO Unit := do
  let check := fun (live : Bool) (writer : Fin 5) (clock : Fin 5 → Int)
      (baseOk good : Bool) => do
    let x : Fixed 5 := {
      event := fun i => ⟨if i == 0 then .initial else .ordinary 0,
        if i == 3 then .load .na else .store .na⟩
      active := fun i => i != 2 || live
      sameLoc := fun _ _ => true
      value := ⟨(· == 0),fun _ _ => false,fun _ => true,fun _ => some true,fun _ _ => true⟩
      structural := fun r i j => r == .po && i != 0 && decide (i < j) }
    let z : Choices 5 := ⟨fun _ => writer,clock⟩
    let badLoc := {x with sameLoc := fun r w => !(r == 3 && w == writer)}
    let .ok b := Cat.Cached.evalBindings (x.env z) Cat.RC11.program | throw (IO.userError "RC11 bindings")
    let get := fun n => b.lookup (.ordinary n)
    let some layers := (show Option (Layers 5) from do
      return ⟨← get "sb",← get "sw",← get "hb",← get "mo",← get "fr",← get "eco"⟩) |
      throw (IO.userError "missing order layer")
    unless decide (Profile x 0) && (x.witness z).check x.active x.initial == baseOk &&
        decide (Equations x z layers) == good && !decide (Equations badLoc z layers) do
      throw (IO.userError s!"order mutation {live} {writer.val} {List.ofFn clock}")
  let ticks := fun i : Fin 5 => Int.ofNat i.val
  check true 2 ticks true true
  check true 1 ticks true false   -- stale ordinary store
  check true 0 ticks true false   -- stale unspecified Create
  check true 4 ticks true false   -- future store
  check false 2 ticks false false -- disabled source
  check false 1 ticks true true   -- initializer is latest
  let tie := fun i => if i == 2 then 1 else ticks i
  check true 2 (fun i => if i == 1 then 5 else ticks i) true false -- co runs backward
  check true 2 tie false false
  check false 1 tie true true
  check false 1 (fun i => if i == 2 then 0 else ticks i) false false
  check true 2 (fun i => if i == 0 then 1 else ticks i + 1) false false

open Skeleton.Installed.Queue WitnessSmt InstalledOrder Silmaril.Compile.Core.Verified.ConvInt
  Silmaril.Compiler.Core.Verified.GlobalReader in
private def orderReplay {p : TypedProfile.FileProjection} {fuel : Nat} {q : Chain.Selected p fuel}
    {file : Core.Dynamics.Program} {seed : Mem.Concrete.State} {base : Core.Dynamics.Env}
    {slot : Initializer.SlotRun p.global file seed base} {a : Ranked.Projection q slot}
    {l : Generic.LocationInput p} {u : Skeleton.Upstream} {es : List Skeleton.Emission}
    (g : Generic.Checked a l 0) (k : Generic.Receipt.Static g u es) : IO Unit := do
  let some v := Complete.Order.project Complete.model chosen | throw (IO.userError "order projection")
  let n := (Preexec.ids (Generic.preexec a l 0)).length
  if width : n = 7 then
    let cast := fun i : Fin n => i.cast width
    let x := g.metadata.fixed (Generic.valuation a)
    for i in List.finRange n do
      let t := cast i
      unless k.upstreamId i == some t.val && x.event i == v.fixed.event t &&
          x.active i == v.fixed.active t do throw (IO.userError "ordered site")
      if x.active i then
        let payload := (v.row t).payload
        if i.val == 0 then
          unless decide (payload = .unspecified signedInt) do throw (IO.userError "Create payload")
        else
          let expected := if (x.kind i).isRead then g.values.readResult i else g.values.storePayload i
          unless payload.spec && expected == some (payload.payload 0) do
            throw (IO.userError "active payload")
      for j in List.finRange n do
        unless x.structural .po i j == v.fixed.structural .po t (cast j) &&
            x.structural .asw i j == v.fixed.structural .asw t (cast j) &&
            (!(x.active i && x.active j) || x.sameLoc i j == v.fixed.sameLoc t (cast j)) do
          throw (IO.userError "ordered primitives")
    let z : Choices n := ⟨fun i => (v.choices.rf (cast i)).cast width.symm,fun i => v.choices.clock (cast i)⟩
    let tab := fun f : Cat.Matrix 7 => (Cat.Cached.freeze (fun i j => f (cast i) (cast j))).1
    let d : Layers n := ⟨tab v.layers.sb,tab v.layers.sw,tab v.layers.hb,
      tab v.layers.mo,tab v.layers.fr,tab v.layers.eco⟩
    if eqs : Equations x z d then
      have _ := g.installedSources eqs
      if bounds : Generic.ReadBounds a l then
        have _ := g.installedHolds eqs bounds
        if ci : isConvInt file q.body.spine.reader.integerConverter = true then
          if cl : isConvLoadedIntUsing file p.converter q.body.spine.reader.integerConverter = true then
            have _ := g.installedReplay eqs bounds ∅ ci cl
            pure ()
          else throw (IO.userError "loaded conversion runtime")
        else throw (IO.userError "integer conversion runtime")
      else throw (IO.userError "read bounds")
    else throw (IO.userError "order equations")
  else throw (IO.userError "order width")

open Silmaril.Compiler.Core.Verified.GlobalReader Observed.Projection.Model in
private def modelTests {p : TypedProfile.FileProjection} {fuel : Nat} (lib : Calls.Library p)
    (q : Chain.Selected p fuel) (x : Cut) (es : List Skeleton.Emission)
    (u : Skeleton.Upstream) (s : Layout) (d : List Ast) : IO Unit := do
  let folder := "tests/cerberus/fixtures/prefix-model-v1/"
  let raw ← IO.FS.readFile (folder ++ "model.sexp")
  let nonce := (← IO.FS.readFile (folder ++ "stage.id")).trimAscii.toString
  unless (← IO.FS.readFile (folder ++ "sample.id")) == nonce ++ "\n" do
    throw (IO.userError "pre-stage session")
  let some m := parse raw | throw (IO.userError "model format or scope")
  let b := m.allocation
  unless m.count == 1714 && (allocationRoot d s x b).isSome &&
      (allocationRoot d s x {b with term := b.term+1}).isNone do
    throw (IO.userError "allocation AST join")
  -- Local memory is independently allocated, using the checked lookup slice.
  let seed : Mem.Concrete.State := {nextId := 6, lastAddress := 109}
  let some slot := Initializer.executeSlot p.global lib.runtime.file seed ∅ 256 |
    throw (IO.userError "initializer execution")
  let a := Ranked.project q slot
  let some l := location p s m | throw (IO.userError "model location input")
  let some g := Generic.check a l 0 | throw (IO.userError "ranked inventory")
  let some k := Generic.Receipt.checkStatic g u es | throw (IO.userError "typed site bijection")
  orderTests
  orderReplay g k
  let verify := Observed.Projection.Model.decode k x nonce
  let some h := verify m | throw (IO.userError "model association or witness check")
  installedTests m
  have _ := endpoints h
  have _ := witness h
  let z := choices h.rows
  let guard := g.rankVertex a.guardRank
  let reload := g.rankVertex a.resultRank
  let r := h.rows guard
  let t := h.rows reload
  let some c := r.cell | throw (IO.userError "inactive guard")
  let some sel := c.selector | throw (IO.userError "no selector")
  let w := h.rows (z.rf guard)
  let y := h.rows (z.rf reload)
  unless (w.aid,r.aid,y.aid,t.aid) == (2,3,5,6) && m.returned == 31 &&
      m.reported.isPerm [(2,3),(5,6)] && m.pairs.length == 36 &&
      (h.rows (g.rankVertex a.yesRank)).cell.isNone &&
      (List.ofFn z.clock) == [0,1,2,1,1,3,1] &&
      (WitnessSmt.encode z (WitnessSmt.name guard.val)) == .int (z.rf guard).val &&
      (WitnessSmt.encode z (WitnessSmt.name reload.val)) == .int (z.rf reload).val do
    throw (IO.userError "unexpected projected choices")
  let foreignId := String.ofList nonce.toList.reverse
  let scope := "(select (scope ($str \"" ++ nonce
  for bad in [raw.replace scope ("(select (scope ($str \"" ++ foreignId),
      raw.replace " 0 2) 1714" " 1 2) 1714",raw.replace " 0 2) 1714" " 0 1) 1714",
      raw.replace "generic_sat_before_block_no_completion" "after_block"] do
    if (parse bad).isSome then throw (IO.userError "mixed extraction scope")
  let change (i : Nat) (f : Source → Source) : Sample :=
    {m with rows := m.rows.map fun a => if a.aid == i then f a else a}
  let replace (c' : Cell) := change r.aid fun a => {a with cell := some c'}
  let pick (s' : Selector) := replace {c with selector := some s'}
  let some inactive := m.row s.yes | throw (IO.userError "inactive position")
  let some first := m.row s.create | throw (IO.userError "initial position")
  let some init := m.row s.init | throw (IO.userError "initializer position")
  let pair :: rest := m.pairs | throw (IO.userError "pair inventory")
  for bad in [{m with session := foreignId}, {m with owner := printTagged (Codec.sym.enc p.global.name)},
      {m with constructors := m.inverse :: m.constructors}, {m with rows := m.rows.erase inactive},
      {m with pairs := rest}, {m with pairs := {pair with loc := !pair.loc} :: rest},
      {m with reported := []}, {m with returned := 17},
      change inactive.aid (fun a => {a with clock := 0}),
      change inactive.aid (fun a => {a with event := w.event}),
      change inactive.aid (fun a => {a with event := {a.event with ast := a.ptr}}),
      change w.aid (fun a => {a with clock := init.clock}),
      change r.aid (fun a => {a with ptr := t.ptr}),
      replace {c with offset := 1}, replace {c with prov := c.prov+1},
      replace {c with base := c.base+1,index := c.index+1,offset := 1,last := c.last+1},
      replace {c with last := c.last-1}, replace {c with value := some 17},
      replace {c with selector := none}, pick {sel with decl := sel.decl+1},
      pick {sel with argument := t.event}, pick {sel with result := t.event},
      pick {sel with result := inactive.event}, pick {sel with result := ⟨w.event.ast,y.event.ctor⟩}] do
    if (verify bad).isSome then throw (IO.userError "accepted damaged model")
  -- Redirect the actual selector and BOTH RF tables together. Create
  -- is unspecified, so excluding it requires more than comparing payloads.
  for other in [first,init,y] do
    let altered := pick {sel with result := other.event}
    let pairs := m.pairs.map fun p => if p.ends.2 == r.aid then
      {p with rf := p.ends.1 == other.aid} else p
    let visible := if other.tid == -1 then [] else [(other.aid,r.aid)]
    let bad := {altered with pairs,reported := (y.aid,t.aid) :: visible}
    let redirected := {c with selector := some {sel with result := other.event}}
    let redirect := fun i => if i == guard then {r with cell := some redirected} else h.rows i
    let out := predicted g redirect
    unless out.1.Perm bad.pairs && out.2.Perm bad.reported && resolves redirect m.inverse guard do
      throw (IO.userError "mutation did not isolate witness acceptance")
    if other.aid == first.aid then
      let fixed := g.metadata.fixed (Generic.valuation a)
      let stale := choices redirect
      unless (fixed.witness stale).check fixed.active fixed.initial && !passes fixed stale do
        throw (IO.userError "expected the initial alternative to fail only at ordinary CAT")
    if (verify bad).isSome then throw (IO.userError "accepted consistent but invalid RF")
  unless (verify {m with
      rows := m.rows.reverse, pairs := m.pairs.reverse,
      constructors := m.constructors.reverse, reported := m.reported.reverse}).isSome do
    throw (IO.userError "relied on constructor or report position")

#eval show IO Unit from do
  let some p := TypedProfile.decodeFile .branch (← read "typed") | throw (IO.userError "typed file")
  let some q := Chain.check p 1 | throw (IO.userError "prefix selection")
  let some a := inspect q.body.spine.reader.source 116 | throw (IO.userError "terminal")
  let xs ← packet
  unless (construction p xs).isSome do throw (IO.userError "Core construction")
  let some lib := library p xs | throw (IO.userError "lookup library")
  let some ready := Calls.admit lib q a | throw (IO.userError "bounded admission")
  let some idx := collect p xs | throw (IO.userError "inline registrations")
  unless (virtualChildren xs idx).isSome do throw (IO.userError "label substitution")
  unless (checkSSA p xs).isSome do throw (IO.userError "SSA scope")
  let calls := localSites false ready.initializer ++ localSites true ready.reader
  unless calls.Nodup && idx.calls.Perm calls do throw (IO.userError "scoped call positions")
  unless ready.initializer.length == 6 && ready.reader.length == 50 &&
      q.body.spine.stores == [([0,0],18)] && !Replay.decision q do
    throw (IO.userError "prefix or call inventory")

  let some es := Skeleton.decode (← read "provenance") | throw (IO.userError "provenance")
  let some d := dag xs | throw (IO.userError "AST domain")
  let some leaves := emissions p xs d es | throw (IO.userError "leaf join")
  let some (writes,supplied) := replay p xs d idx es leaves | throw (IO.userError "guard/drop or visits")
  let [_,_,store,_,yes,no,_] := supplied | throw (IO.userError "supplied shape")
  let some payload := d.find? (·.id == store.payload) | throw (IO.userError "prefix term")
  let [value] := payload.children | throw (IO.userError "prefix constructor")
  unless payload.decl == "(declare-fun specified_Int (Int) Loaded_Int)" &&
      d.any (fun x => x.id == value && x.op == "number" && x.sort == "Int" && x.decl == "18") &&
      !yes.positive && !no.positive && yes.predicate != no.predicate && yes.payload != no.payload do
    throw (IO.userError "prefix payload or collapsed arms")
  let some g := GuardBinding.decode (← read "guard") | throw (IO.userError "guard sidecar")
  unless (sidecar p xs d g writes leaves).isSome do
    throw (IO.userError "guard or owner join")
  let some x := Projection.decodeCut xs | throw (IO.userError "pre-filter cut")
  unless x.supplied == supplied do throw (IO.userError "action masks")
  let some c := Projection.check q a (Replay.decision q) x es writes leaves | throw (IO.userError "typed assembly")
  have _ := Projection.aligned x q a (Replay.decision q) es writes leaves c
  let r := c.names.reader
  let some predicted := x.run | throw (IO.userError "missing endpoint")
  unless predicted == c.names.prediction do throw (IO.userError "ordered projection")

  let post ← read "skeleton"
  let .ok after := Branch.SkeletonV1.parse post | throw (IO.userError "sidecar syntax")
  let compare := agrees p.reader.number x predicted
  unless compare after do throw (IO.userError "independent sidecar mismatch")
  unless after.validate.isOk do throw (IO.userError "legacy skeleton validation")
  modelTests lib q x es after c.names d
  let wrongStage := post.replace "conc-actions-after-mk-preexec-before-memory" "before_mk_preexec"
  if (Branch.SkeletonV1.parse wrongStage).isOk then throw (IO.userError "wrong stage marker")
  for bad in [{after with po := after.rawPo}, {after with rawPo := after.po},
      {after with ordinary := after.ordinary.reverse}, {after with po := after.po.reverse},
      {after with ctrl := after.ctrl.reverse}, {after with ordinary := after.ordinary.erase yes.aid},
      {after with po := after.po ++ after.po.take 1}] do
    if compare bad then throw (IO.userError "damaged post-stage evidence")

  projectionTests c.names x leaves
  let some m := xs.find? (tag · == "map") | throw (IO.userError "no updates")
  unless (Projection.decodeCut (m :: xs)).isNone && (Projection.decodeCut (xs ++ [m])).isNone do
    throw (IO.userError "misplaced map phase")
  let first :: second :: rest := es | throw (IO.userError "missing global pair")
  for bad in [es.reverse, es.filter (·.aid != yes.aid),
      first :: {second with uid := first.uid} :: rest,
      first :: {second with aid := first.aid} :: rest,
      first :: {second with identity := first.identity} :: rest,
      {first with identity := {first.identity with key := p.reader.key}} :: second :: rest] do
    unless (Projection.check q a false x bad writes leaves).isNone do throw (IO.userError "identity collision")
  let renamed := move x
  let moved := es.map fun e => {e with aid := fresh e.aid}
  let cache := writes.map fun w => {w with aids := w.aids.map fresh}
  let orig := leaves.map fun l => {l with aid := fresh l.aid}
  let some other := Projection.check q a false renamed moved cache orig |
    throw (IO.userError "consistent renaming with reversed snapshot")
  unless renamed.run == some other.names.prediction &&
      other.names.prediction.po == predicted.po.map (fun (i,j) => (fresh i,fresh j)) do
    throw (IO.userError "renaming changed projected order")
  let duplicate := {x with raw := x.raw ++ r.po.take 1}
  unless (Projection.check q a false duplicate es writes leaves).isNone do
    throw (IO.userError "repeated edge in source order")
  let dropped := xs.filter fun w => tag w != "inline_expr"
  unless (collect p dropped).isNone do throw (IO.userError "lost virtual registration")
  let swapped := xs.map fun w =>
    match fields "guards" w with
    | some [i,gs] => node "guards" [i,node "$list" (args gs).reverse]
    | _ => w
  unless (replay p swapped d idx es leaves).isNone do throw (IO.userError "reversed guards")
  let virtual := q.body.spine.readerPath ++ [0,1,0,1,0]
  let wrong := r.writes.map fun w => if w.path == virtual then {w with path := [1,1,0]} else w
  let lost := r.writes.filter (·.path != virtual)
  let misScoped := xs.map fun w =>
    match fields "visit" w with
    | some [_,_,path,i,k,ids] =>
      if (list nat).dec path == some virtual then
        node "visit" [node "global" [],Codec.sym.enc p.global.name,path,i,k,ids] else w
    | _ => w
  unless (replay p misScoped d idx es leaves).isNone do throw (IO.userError "wrong owner")
  for b in [true,false] do
    let some checked := Projection.check q a b x es writes leaves | throw (IO.userError "typed association")
    have _ := Projection.aligned x q a b es writes leaves checked
    have _ := Calls.covered lib q a ready.reader ready.calls b
    let inactive := if b then 3 else 2
    let truncated := xs.map fun w =>
      match fields "before_mk_preexec" w with
      | some (rs :: rest) =>
        node "before_mk_preexec" (node "$list" ((args rs).eraseIdx (inactive+2)) :: rest)
      | _ => w
    let some short := Projection.decodeCut truncated | throw (IO.userError "malformed mutation")
    unless (Projection.check q a b short es writes leaves).isNone do throw (IO.userError "missing row")
    for bad in [{r with writes := lost}, {r with writes := wrong},
        {r with supplied := r.supplied.eraseIdx inactive, emissions := r.emissions.eraseIdx inactive},
        {r with po := r.po.reverse}, {r with writes := r.writes ++ r.writes.take 1}] do
      unless (Observed.check q a b bad).isNone do throw (IO.userError "accepted damaged reader")

end
