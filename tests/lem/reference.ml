(* Test adapter for the pinned Lem Ast. Drop positions and separators, retaining
   constructor structure, names, literal spellings, arguments and source order. *)
open Ast

let obj xs : Yojson.Safe.t = `Assoc xs
let node tag xs = obj [tag, obj xs]
let one tag key value = node tag [key, value]
let str s = `String s
let bool b = `Bool b
let num n = `Intlit (Z.to_string n)
let pair a b = `List [a; b]
let list f xs = `List (List.map f xs)
let separated f xs = list (fun (x, _) -> f x) xs
let text (_, x) = str (Ulib.Text.to_string x)
let name = function X_l (x, _) | PreX_l (_, x, _, _) -> text x
let path (Id (xs, last, _)) = list name (List.map fst xs @ [last])
let param = function
  | Avl (A_l (x, _)) -> one "ty" "name" (text x)
  | Nvl (N_l (x, _)) -> one "length" "name" (text x)

let rec length (Length_l (n, _)) =
  let binary tag a b = node tag ["left", length a; "right", length b] in
  match n with
  | Nexp_var x -> one "var" "name" (text x)
  | Nexp_constant (_, n) -> one "const" "n" (num n)
  | Nexp_paren (_, n, _) -> one "paren" "arg" (length n)
  | Nexp_times (a, _, b) -> binary "times" a b
  | Nexp_sum (a, _, b) -> binary "plus" a b

let rec ty (Typ_l (t, _)) = match t with
  | Typ_wild _ -> str "wild"
  | Typ_var (A_l (x, _)) -> one "var" "name" (text x)
  | Typ_Nexps n -> one "length" "n" (length n)
  | Typ_fn (t, _, u) -> node "arrow" ["domain", ty t; "codomain", ty u]
  | Typ_tup ts -> one "tuple" "items" (separated ty ts)
  | Typ_app (id, ts) -> node "app" ["ctor", path id; "args", list ty ts]
  | Typ_backend (_, id, ts) -> node "backend" ["ctor", str id; "args", list ty ts]
  | Typ_paren (_, t, _) -> one "paren" "ty" (ty t)

let quant = function
  | C_pre_empty -> `Null
  | C_pre_forall (_, xs, _, cs) ->
    let classes, ranges = match cs with
      | Cs_empty -> [], []
      | Cs_classes (cs, _) -> cs, []
      | Cs_lengths (rs, _) -> [], rs
      | Cs_both (cs, _, rs, _) -> cs, rs in
    let cls (C (id, x)) = pair (path id) (param x) in
    let range (Range_l (r, _)) = match r with
      | Fixed (a, _, b) -> node "fixed" ["left", length a; "right", length b]
      | Bounded (a, _, b) -> node "bounded" ["left", length a; "right", length b] in
    obj ["params", list param xs; "classes", separated cls classes; "ranges", separated range ranges]

let scheme (Ts (q, t)) = obj ["quant", quant q; "body", ty t]

let literal (Lit_l (lit, _)) = match lit with
  | L_true _ -> one "bool" "b" (bool true)
  | L_false _ -> one "bool" "b" (bool false)
  | L_one _ -> one "bit" "b" (bool true)
  | L_zero _ -> one "bit" "b" (bool false)
  | L_unit _ -> str "unit"
  | L_num (_, s) -> node "num" ["spelling", str s; "value", num (Z.of_string s)]
  | L_string (_, s) -> node "str" ["spelling", str s; "decoded", str (Util.unescaped s)]
  | L_char (_, s) ->
    let code = if String.length s = 4 && s.[1] <> 'x'
      then int_of_string (String.sub s 1 3) else Char.code (Util.unescaped s).[0] in
    node "char" ["spelling", str s; "code", `Int code]
  | L_hex _ | L_bin _ -> failwith "no lexer production"

let rec pat (Pat_l (p, _)) = match p with
  | P_wild _ -> str "wild"
  | P_app (id, ps) -> node "app" ["head", path id; "args", list pat ps]
  | P_typ (_, p, _, t, _) -> node "typed" ["pat", pat p; "ty", ty t]
  | P_as (_, p, _, x, _) -> node "alias" ["pat", pat p; "name", name x]
  | P_num_add (x, _, _, n) -> node "add" ["name", name x; "n", num n]
  | P_record (_, fs, _, _, _) ->
    let field (Fpat (id, _, p, _)) = pair (path id) (pat p) in
    one "record" "fields" (separated field fs)
  | P_vector (_, ps, _, _, _) -> one "vector" "items" (separated pat ps)
  | P_vectorC (_, ps, _) -> one "vectorConcat" "items" (list pat ps)
  | P_tup (_, ps, _) -> one "tuple" "items" (separated pat ps)
  | P_list (_, ps, _, _, _) -> one "list" "items" (separated pat ps)
  | P_paren (_, p, _) -> one "paren" "pat" (pat p)
  | P_cons (p, _, q) -> node "cons" ["head", pat p; "tail", pat q]
  | P_lit l -> one "lit" "value" (literal l)

let rec expr (Expr_l (e, _)) =
  let arm (Patexp (p, _, e, _)) = pair (pat p) (expr e) in
  let field (Fexp (id, _, e, _)) = pair (path id) (expr e) in
  let record base (Fexps (fs, _, _, _)) =
    node "record" ["base", base; "fields", separated field fs] in
  let binder = function
    | Qb_var x -> one "name" "x" (name x)
    | Qb_restr (_, p, _, e, _) -> node "set" ["pat", pat p; "domain", expr e]
    | Qb_list_restr (_, p, _, e, _) -> node "list" ["pat", pat p; "domain", expr e] in
  let comp is_list e bs p =
    node "comprehension" ["isList", bool is_list; "elem", expr e;
                          "binders", list binder bs; "pred", expr p] in
  match e with
  | Ident id -> one "ident" "id" (path id)
  | Backend (_, s) -> one "backend" "text" (str s)
  | Nvar x -> one "lengthVar" "name" (text x)
  | Lit l -> one "lit" "value" (literal l)
  | Fun (_, Patsexp (ps, _, e, _)) -> node "lambda" ["params", list pat ps; "body", expr e]
  | Function (_, _, _, arms, _) -> node "cases" ["scrutinee", `Null; "arms", separated arm arms]
  | Case (_, e, _, _, _, arms, _, _) -> node "cases" ["scrutinee", expr e; "arms", separated arm arms]
  | App (f, x) -> node "app" ["fn", expr f; "arg", expr x]
  | Infix (a, SymX_l (op, _), b) -> node "binop" ["left", expr a; "op", text op; "right", expr b]
  | Cons (h, _, t) -> node "cons" ["head", expr h; "tail", expr t]
  | Record (_, fs, _) -> record `Null fs
  | Recup (_, e, _, fs, _) -> record (expr e) fs
  | Field (e, _, id) -> node "field" ["expr", expr e; "field", path id]
  | Vector (_, es, _, _, _) -> one "vector" "items" (separated expr es)
  | VAccess (e, _, n, _) -> node "access" ["vector", expr e; "first", length n; "last", `Null]
  | VAccessR (e, _, n, _, m, _) -> node "access" ["vector", expr e; "first", length n; "last", length m]
  | Typed (_, e, _, t, _) -> node "typed" ["expr", expr e; "ty", ty t]
  | Let (_, b, _, e) -> node "letIn" ["binding", binding b; "body", expr e]
  | Tup (_, es, _) -> one "tuple" "items" (separated expr es)
  | Elist (_, es, _, _, _) -> one "list" "items" (separated expr es)
  | Set (_, es, _, _, _) -> one "set" "items" (separated expr es)
  | Paren (_, e, _) -> one "paren" "expr" (expr e)
  | Begin (_, e, _) -> one "block" "expr" (expr e)
  | If (_, c, _, t, _, f) -> node "ite" ["cond", expr c; "yes", expr t; "no", expr f]
  | Setcomp (_, e, _, p, _) -> comp false e [] p
  | Setcomp_binding (_, e, _, _, bs, _, p, _) -> comp false e bs p
  | Listcomp (_, e, _, _, bs, _, p, _) -> comp true e bs p
  | Quant (q, bs, _, e) ->
    let all = match q with Q_forall _ -> true | Q_exists _ -> false in
    node "quant" ["universal", bool all; "binders", list binder bs; "body", expr e]
  | Do (_, id, bs, _, e, _) ->
    let step (p, _, e, _) = pair (pat p) (expr e) in
    node "doBlock" ["monad", path id; "binds", list step bs; "result", expr e]
and binding (Letbind (b, _)) =
  let head, ann, e = match b with
    | Let_val (p, ann, _, e) -> one "value" "pat" (pat p), ann, e
    | Let_fun (Funcl (f, ps, ann, _, e)) ->
      node "function" ["name", name f; "params", list pat ps], ann, e in
  let ann = match ann with Typ_annot_none -> `Null | Typ_annot_some (_, t) -> ty t in
  obj ["head", head; "annotation", ann; "body", expr e]

let target t = str (match t with
  | Target_hol _ -> "hol" | Target_isa _ -> "isabelle" | Target_ocaml _ -> "ocaml"
  | Target_coq _ -> "coq" | Target_html _ -> "html" | Target_tex _ -> "tex" | Target_lem _ -> "lem")
let targets = function
  | None -> str "all"
  | Some (Targets_non_exec _) -> str "nonExec"
  | Some (Targets_concrete (_, ts, _)) -> one "only" "ts" (separated target ts)
  | Some (Targets_neg_concrete (_, ts, _)) -> one "except" "ts" (separated target ts)

let value = function
  | Let_def (_, ts, b) -> node "plain" ["targets", targets ts; "binding", binding b]
  | Let_inline (_, _, ts, b) -> node "inline" ["targets", targets ts; "binding", binding b]
  | Let_transform (_, _, ts, b) -> node "transform" ["targets", targets ts; "binding", binding b]
  | Let_rec (_, _, ts, fs) ->
    let clause (Rec_l (f, l)) = binding (Letbind (Let_fun f, l)) in
    node "recursive" ["targets", targets ts; "clauses", separated clause fs]

let type_def td =
  let body = function
    | Te_abbrev t -> one "abbrev" "ty" (ty t)
    | Te_record (_, fs, _, _, _) ->
      one "record" "fields" (separated (fun (x, _, t) -> pair (name x) (ty t)) fs)
    | Te_variant (_, _, cs) ->
      let ctor (Cte (x, _, ts)) = pair (name x) (separated ty ts) in
      one "variant" "ctors" (separated ctor cs) in
  let x, ps, ns, t = match td with
    | Td (x, ps, ns, _, t) -> x, ps, ns, body t
    | Td_opaque (x, ps, ns) -> x, ps, ns, str "opaque" in
  let ns = match ns with
    | Name_sect_none -> `Null
    | Name_sect_name (_, key, _, _, s, _) -> pair (name key) (str s) in
  obj ["name", name x; "params", list param ps; "nameSection", ns; "body", t]

let relation (Name_l (Inderln_name_Name (_, x, _, t, w, c, fs, _), _)) =
  let witness = match w with Witness_none -> `Null | Witness_some (_, _, x, _) -> name x in
  let check = match c with Check_none -> `Null | Check_some (_, x, _) -> name x in
  let rec functions = function
    | Functions_none -> []
    | Functions_one (x, _, t) -> [pair (name x) (ty t)]
    | Functions_some (x, _, t, _, rest) -> pair (name x) (ty t) :: functions rest in
  obj ["name", name x; "scheme", scheme t; "witness", witness; "check", check; "functions", `List (functions fs)]

let rule (Rule_l (Rule (x, _, _, bs, _, e, _, r, es), _)) =
  let binder = function
    | Name_t_name x -> pair (name x) `Null
    | Name_t_nt (_, x, _, t, _) -> pair (name x) (ty t) in
  obj ["name", name x; "binders", list binder bs; "premise", expr e; "relation", name r; "args", list expr es]

let action a = str (match a with
  | OI_open _ -> "openOnly" | OI_include _ -> "includeOnly" | OI_import _ -> "importOnly"
  | OI_open_import _ -> "openImport" | OI_include_import _ -> "includeImport")
let component c = str (match c with
  | Component_module _ -> "mod" | Component_function _ -> "function"
  | Component_type _ -> "ty" | Component_field _ -> "field")
let fixity = function
  | Fixity_default_assoc -> str "default"
  | Fixity_left_assoc (_, n) -> one "left" "prec" (`Int n)
  | Fixity_right_assoc (_, n) -> one "right" "prec" (`Int n)
  | Fixity_non_assoc (_, n) -> one "nonAssoc" "prec" (`Int n)
let rhs = function
  | Target_rep_rhs_undefined -> str "undefined"
  | Target_rep_rhs_infix (_, f, _, s) -> node "operator" ["fixity", fixity f; "text", str s]
  | Target_rep_rhs_term_replacement e -> one "replacement" "expr" (expr e)
  | Target_rep_rhs_type_replacement t -> ty t
  | Target_rep_rhs_special (_, _, s, es) -> node "special" ["format", str s; "args", list expr es]

let directive = function
  | Decl_compile_message_decl (_, ts, _, id, _, _, msg) ->
    node "compileMessage" ["targets", targets ts; "id", path id; "message", str msg]
  | Decl_rename_current_module_decl (_, ts, _, _, _, x) ->
    node "renameModule" ["targets", targets ts; "name", name x]
  | Decl_rename_decl (_, ts, _, k, id, _, x) ->
    node "rename" ["targets", targets ts; "kind", component k; "id", path id; "name", name x]
  | Decl_ascii_rep_decl (_, ts, _, k, id, _, _, s) ->
    node "asciiRep" ["targets", targets ts; "kind", component k; "id", path id; "text", str s]
  | Decl_target_rep_decl (_, t, _, Target_rep_lhs_term (_, k, id, ps), _, r) ->
    node "termRep" ["target", target t; "kind", component k; "id", path id; "params", list name ps; "rhs", rhs r]
  | Decl_target_rep_decl (_, t, _, Target_rep_lhs_type (_, _, id, ps), _, r) ->
    node "typeRep" ["target", target t; "id", path id; "params", list param ps; "rhs", rhs r]
  | Decl_target_sorts_decl (_, t, _, id, _, Target_sortssorts ss) ->
    let sort = function Target_sortwild _ -> `Null | Target_sortsort (_, s) -> str s in
    node "sorts" ["target", target t; "id", path id; "sorts", list sort ss]
  | Decl_set_flag_decl (_, _, x, _, y) -> node "flag" ["flag", name x; "value", name y]
  | Decl_termination_argument_decl (_, ts, _, id, _, arg) ->
    let auto = match arg with Termination_setting_automatic _ -> true | Termination_setting_manual _ -> false in
    node "termination" ["targets", targets ts; "id", path id; "automatic", bool auto]
  | Decl_pattern_match_decl (_, ts, _, e, id, ps, _, _, cs, _, _, _, elim) ->
    let ex = match e with Exhaustivity_setting_exhaustive _ -> true | Exhaustivity_setting_inexhaustive _ -> false in
    let elim = match elim with Elim_opt_none -> `Null | Elim_opt_some id -> path id in
    node "patternMatch" ["targets", targets ts; "exhaustive", bool ex; "id", path id;
                         "params", list param ps; "ctors", separated path cs; "eliminator", elim]

let ascii = function Ascii_opt_none -> `Null | Ascii_opt_some (_, _, s, _) -> str s

let rec defs (Defs ds) = list (fun (Def_l (d, _), _, _) -> decl d) ds
and decl = function
  | Type_def (_, ts) -> one "types" "defs" (separated type_def ts)
  | Val_def v -> one "value" "defn" (value v)
  | Spec_def (Val_spec (_, x, a, _, t)) -> node "spec" ["name", name x; "ascii", ascii a; "scheme", scheme t]
  | Lemma (Lemma_named (k, ts, x, _, e)) ->
    let kind = match k with Lemma_assert _ -> "assertion" | Lemma_lemma _ -> "lemma" | Lemma_theorem _ -> "theorem" in
    node "claim" ["kind", str kind; "targets", targets ts; "name", name x; "body", expr e]
  | Declaration d -> one "directive" "decl" (directive d)
  | Module (_, x, _, _, ds, _) -> node "moduleDef" ["name", name x; "defs", defs ds]
  | Rename (_, x, _, id) -> node "moduleAlias" ["name", name x; "path", path id]
  | Open_import (a, ids) -> node "modules" ["action", action a; "paths", list path ids]
  | Open_import_target (a, ts, xs) ->
    node "backendModules" ["action", action a; "targets", targets ts; "names", list (fun (_, s) -> str s) xs]
  | Indreln (_, ts, rs, cs) ->
    node "relations" ["targets", targets ts; "names", separated relation rs; "rules", separated rule cs]
  | Class (flag, _, x, p, _, ms, _) ->
    let inline = match flag with Class_inline_decl _ -> true | Class_decl _ -> false in
    let meth (_, ts, x, a, _, t, _) = obj ["targets", targets ts; "name", name x; "ascii", ascii a; "ty", ty t] in
    node "classDef" ["isInline", bool inline; "name", name x; "param", param p; "methods", list meth ms]
  | Instance (flag, Is (q, _, id, t, _), vs, _) ->
    let default = match flag with Inst_default _ -> true | Inst_decl _ -> false in
    node "instanceDef" ["isDefault", bool default; "quant", quant q; "cls", path id; "arg", ty t; "defs", separated value vs]

(* Focused token comparison. Use the actual lexbuf positions, even when
   a subsidiary rule changes lex_start_p (the closing string quote). *)
let pos p =
  let open Lexing in
  obj ["file", str p.pos_fname; "offset", `Int p.pos_cnum; "line", `Int p.pos_lnum;
       "column", `Int (p.pos_cnum - p.pos_bol + 1)]

let gap = function
  | Some [] -> "adjacent"
  | Some [Ws s] when Ulib.Text.to_string s = " " -> "space"
  | Some _ -> "other"
  | None -> failwith "missing lexical skips"

let scan buf =
  let open Parser in
  let lit l = one "literal" "value" (literal (Lit_l (l, Unknown))) in
  let id tag s = one tag "text" (str (Ulib.Text.to_string s)) in
  let rec next () =
    let t = Lexer.token [] buf in
    let skips, k = match t with
      | Eof g -> g, str "eof"
      | X (g, s) -> g, id "name" s
      | Tyvar (g, s) -> g, id "tyvar" s
      | Nvar (g, s) -> g, id "nvar" s
      | BacktickString (g, s) -> g, one "backend" "text" (str s)
      | Num (g, (n, s)) | HexNum (g, (n, s)) | OctNum (g, (n, s)) | BinNum (g, (n, s)) ->
        g, one "literal" "value" (node "num" ["spelling", str s; "value", num n])
      | String (g, s) -> g, lit (L_string (g, s))
      | Char (g, s) -> g, lit (L_char (g, s))
      | HashZero g -> g, lit (L_zero g)
      | HashOne g -> g, lit (L_one g)
      | True g -> g, lit (L_true g)
      | False g -> g, lit (L_false g)
      | StarstarX (g, s) | StarX (g, s) | PlusX (g, s) | AtX (g, s)
      | GtEqX (g, s) | EqualX (g, s) | Star (g, s) | Plus (g, s) | At (g, s)
      | GtEq (g, s) | Eq (g, s) | IN (g, s) | MEM (g, s) | ColonColon (g, s)
      | MinusMinusGt (g, s) | AmpAmp (g, s) | BarBar (g, s) -> g, id "sym" s
      | Under g | Bar g | Arrow g | EqGt g | EqEqGt g | LtBar g | BarGt g | LeftArrow g
      | Dot g | Lparen g | Rparen g | Comma g | Colon g | NegLcurly g | Lcurly g | Rcurly g
      | Semi g | Lsquare g | Rsquare g | SemiSemi g | BraceBar g | BarBrace g | DotBrace g ->
        g, one "sym" "text" (str (Lexing.lexeme buf))
      | _ -> failwith "unexpected token in lexical probes"
    in
    let range = obj ["start", pos (Lexing.lexeme_start_p buf); "stop", pos (Lexing.lexeme_end_p buf)] in
    let row = obj ["kind", k; "span", range; "gap", str (gap skips)] in
    match t with Eof _ -> [row] | _ -> row :: next ()
  in
  `List (next ())

(* Keep declaration boundaries in a separate projection. Do not normalize
   the separator flag or use a module's extent for its children. *)
let range = function
  | Range (a,b) -> pair (`Int a.Lexing.pos_cnum) (`Int b.Lexing.pos_cnum)
  | _ -> failwith "missing source range"

let rec sites (Defs ds) =
  let named x = range (xl_to_l x) in
  let typed (Typ_l (_,loc)) = range loc in
  let site (Def_l (d,loc),_,sep) =
    let content = match d with
      | Module (_,x,_,_,ds,_) -> [named x; sites ds]
      | Rename (_,x,_,_) -> [named x]
      | Class (_,_,x,_,_,ms,_) ->
        let field (_,_,n,_,_,ty,_) = pair (named n) (typed ty) in
        [named x; list field ms]
      | Spec_def (Val_spec (_,x,_,_,Ts (_,ty))) -> [named x; typed ty]
      | _ -> [] in
    `List (range loc :: bool sep :: content) in
  list site ds

let parse mode file =
  let ic = open_in_bin file in
  let buf = Lexing.from_channel ic in
  let result = try
    if mode = "--lex" then Some (`Scanned (scan buf))
    else Some (`Parsed (fst (Parser.file (Lexer.token []) buf)))
  with
    | Parsing.Parse_error | Parse_error_locn _ | Lexer.LexError _
    | Reporting_basic.Fatal_error _ | Scanf.Scan_failure _ | Z.Overflow -> None
    | Failure msg when msg = "int_of_string" -> None in
  close_in ic;
  match result with None -> `Null | Some (`Scanned ts) -> ts | Some (`Parsed ds) ->
    if mode = "--sites" then sites ds else defs ds

let () =
  let mode = if Array.length Sys.argv > 1 then Sys.argv.(1) else "" in
  let skip = mode = "--lex" || mode = "--sites" in
  for i = (if skip then 2 else 1) to Array.length Sys.argv - 1 do
    print_endline (Yojson.Safe.to_string (parse mode Sys.argv.(i)))
  done
