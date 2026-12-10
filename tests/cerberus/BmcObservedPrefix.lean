module

meta import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Bounded.Observed.Thms
meta import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Bounded.Calls.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Defs

open Silmaril.Cerberus Bmc Bmc.GlobalScalarInit TypedBranch TypedBranch.Prefixed
open Chain Chain.Bounded CoreAdapter Observed
open Silmaril.TaggedCodec (node)
open Silmaril.TaggedCodec.Codec (nat int str list)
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

private structure Row where
  aid : Nat
  tid : Int
  positive : Bool
  load : Bool
  predicate : Nat
  ptr : Nat
  payload : Nat
  ty : String
  deriving DecidableEq

private def decodeRow (w : Wire) : Option Row := do
  let [i,t,p,g,x,v,ty,mo] := args w | none
  guard (["load","store"].contains (tag w) && ["pos","neg"].contains (tag p) && tag mo == "NA")
  return ⟨← nat.dec i,← int.dec t,tag p == "pos",tag w == "load",← nat.dec g,
    ← nat.dec x,← nat.dec v,printTagged ty⟩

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

private def edges (w : Wire) : Option Preexec.Edges := do
  (← fields "$list" w).mapM fun x => do
    let [i,j] ← fields "$tuple" x | none
    return (← nat.dec i,← nat.dec j)

private def cut (xs : List Wire) (after : Skeleton.Upstream) (es : List Skeleton.Emission)
    (leaves supplied : List Row) (writes : List WriteRow) : Option ReaderLog := do
  let [[rs,raw,addr,data,ctrl,map,parents]] := rows xs "before_mk_preexec" | none
  guard (tag (← xs.getLast?) == "before_mk_preexec" &&
    (← (← fields "$list" rs).mapM decodeRow) == supplied &&
    (← edges addr).isEmpty && (← edges data).isEmpty && (← edges parents).isEmpty)
  let ids := supplied.map Row.aid
  let [c,s,z,g,y,n,l] := ids | none
  let front := [c,s]
  let body := [z,g,y,n,l]
  let po ← edges raw
  let left := cartesian front body ++ [(c,s)]
  guard (ids.Nodup && (es.map (·.uid)).Nodup && es.map (·.aid) == ids &&
    po.take left.length == left && po == after.rawPo && (← edges ctrl) == [(g,n),(g,y)] &&
    after.rawCtrl == (← edges ctrl) && after.po.length == 14 && after.rows.map (·.id) == ids)
  for (row,a) in after.rows.zip supplied do
    guard (row.thread == a.tid && row.positive == a.positive &&
      row.kind == (if a.load then .load else .store))
  let mut updates := []
  for pair in rows xs "map" do
    let [i,w] := pair | none
    let a ← decodeRow w
    let some original := leaves.find? (·.aid == a.aid) | none
    guard (nat.dec i == some a.aid &&
      a == (if (updates.lookup a.aid).isSome then {original with positive := true} else original))
    updates := (a.aid,a) :: updates
  let final ← (← fields "$list" map).mapM fun entry => do
    let [i,w] ← fields "$tuple" entry | none
    let a ← decodeRow w
    guard (nat.dec i == some a.aid && updates.lookup a.aid == some a && a.positive)
    return a.aid
  guard (final == ids.mergeSort)
  return ⟨writes,(es.drop 2).map (fun e => (e.identity.path,e.aid)),body,po.drop left.length⟩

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
  let .ok after := Branch.SkeletonV1.decode (← read "skeleton") | throw (IO.userError "skeleton")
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
  unless (sidecar p xs d g writes leaves).isSome && after.functionKey == p.reader.number do
    throw (IO.userError "guard or owner join")
  let some r := cut xs after es leaves supplied writes | throw (IO.userError "pre-filter cut")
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
    let some ok := Observed.check q a b r | throw (IO.userError "reader association")
    have _ := Observed.association q a b r ok.down
    have _ := Calls.covered lib q a ready.reader ready.calls b
    let inactive := if b then 3 else 2
    let truncated := xs.map fun w =>
      match fields "before_mk_preexec" w with
      | some (rs :: rest) =>
        node "before_mk_preexec" (node "$list" ((args rs).eraseIdx (inactive+2)) :: rest)
      | _ => w
    unless (cut truncated after es leaves supplied writes).isNone do throw (IO.userError "missing row")
    for bad in [{r with writes := lost}, {r with writes := wrong},
        {r with supplied := r.supplied.eraseIdx inactive, emissions := r.emissions.eraseIdx inactive},
        {r with po := r.po.reverse}, {r with writes := r.writes ++ r.writes.take 1}] do
      unless (Observed.check q a b bad).isNone do throw (IO.userError "accepted damaged reader")

end
