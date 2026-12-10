(* Test-only adapter to the unmodified pinned type checker. Extract the
   resolved identities and arities at directive sites from its typed AST. *)
open Types
open Typed_ast
open Target

let names (ms, x) = List.map Name.to_string (ms @ [x])
let path p = names (Path.to_name_list p)
let source id = match id.id_path with
  | Id_some p -> names (Ident.to_name_list p)
  | Id_none _ -> failwith "missing source path"
let strings xs = `List (List.map (fun x -> `String x) xs)
let lookup k src dst n =
  `Assoc ["kind", `String k; "src", strings src; "key", strings dst; "arity", `Int n]
let ordinary ts = match ts with
  | Targets_opt_concrete _ -> targets_opt_to_list ts
  | _ -> List.filter ((<>) Target_lem) (targets_opt_to_list ts)

let extract env defs =
  let term kind src c =
    let d = c_env_lookup Ast.Unknown env.c_env c in
    let args, _ = strip_fn_type (Some env.t_env) d.const_type in
    lookup kind src (path d.const_binding) (List.length args)
  in
  let fn id = term "function" (source id) id.descr in
  let ty src p =
    let n = match Pfmap.apply env.t_env p with
      | Some (Tc_type d) -> List.length d.type_tparams
      | Some (Tc_class _) -> 1
      | None -> failwith "missing type"
    in lookup "ty" src (path p) n
  in
  let component id = match id.descr with
    | Nk_const c | Nk_constr c -> term "function" (source id) c
    | Nk_field c -> term "field" (source id) c
    | Nk_module p -> lookup "mod" (source id) (path p) 0
    | Nk_class p | Nk_typeconstr p -> ty (source id) p
  in
  let named n c = term "function" [Name.to_string (Name.strip_lskip n)] c in
  let event tag ts qs =
    `Assoc ["tag", `String tag; "dst", strings (List.map non_ident_target_to_string ts);
            "queries", `List qs]
  in
  let spec (x, _) c = function
    | Ast.Ascii_opt_none -> []
    | Ast.Ascii_opt_some _ -> [event "ascii" all_targets_list [named x c]]
  in
  let directive = function
    | Decl_compile_message (_,ts,_,id,_,_,_) -> event "message" (ordinary ts) [fn id]
    | Decl_termination_argument (_,ts,_,id,_,_) -> event "termination" (ordinary ts) [fn id]
    | Decl_rename_current_module (_,ts,_,_,_,_) -> event "rename" (targets_opt_to_list ts) []
    | Decl_rename (_,ts,_,_,id,_,_) -> event "rename" (targets_opt_to_list ts) [component id]
    | Decl_ascii_rep (_,ts,_,_,id,_,_,_) -> event "ascii" (ordinary ts) [component id]
    | Decl_target_rep_term (_,t,_,k,id,_,_,_) ->
      let kind = match k with Ast.Component_field _ -> "field" | _ -> "function" in
      event "term" [ast_target_to_target t] [term kind (source id) id.descr]
    | Decl_target_rep_type (_,t,_,_,id,_,_,_) ->
      event "type" [ast_target_to_target t] [ty (source id) id.descr]
    | Decl_target_sorts (_,t,_,id,_,_) ->
      event "sorts" [ast_target_to_target t] [ty (source id) id.descr]
    | Decl_pattern_match_decl (_,ts,_,_,id,_,_,_,cs,_,elim) ->
      let args = Seplist.to_list cs @ Option.to_list elim in
      event "family" (ordinary ts) (ty (source id) id.descr :: List.map fn args)
  in
  let method_ = function
    | Fun_def (_,_,_,fs) ->
      List.map (fun (x,c,_,_,_,_) -> event "method" (ordinary Targets_opt_none) [named x.term c])
        (Seplist.to_list fs)
    | _ -> failwith "unexpected instance binding"
  in
  let rec decl ((d,_),_,_) =
    match d with
    | Module (_,_,_,_,_,ds,_) -> [] :: List.concat_map decl ds
    | Declaration d -> [[directive d]]
    | Val_def (Let_inline (_,_,ts,x,c,_,_,_)) ->
      let d = c_env_lookup Ast.Unknown env.c_env c in
      let transform = ts = Targets_opt_none &&
        match Targetmap.apply d.target_rep Target_lem with Some (CR_inline _) -> true | _ -> false in
      let tag, dst = if transform then "transform", all_targets_list else "inline", ordinary ts in
      [[event tag dst [named x.term c]]]
    | OpenImportTarget (_,ts,_) ->
      let dst = List.filter (fun t -> in_targets_opt (Target_no_ident t) ts) all_targets_list in
      [[event "backend" dst []]]
    | Val_spec (_,x,c,a,_,_) -> [spec x c a]
    | Class (_,_,_,_,_,_,ms,_) -> [List.concat_map (fun (_,_,x,c,a,_,_) -> spec x c a) ms]
    | Instance (_,_,_,ms,_) -> [List.concat_map method_ ms]
    | _ -> [[]]
  in
  `List (List.map (fun events -> `List events) (List.concat_map decl defs))

let () =
  let file = Sys.argv.(1) in
  try
    let inputs = Module_dependencies.process_files true ["library"; Filename.dirname file]
      [file, true] in
    let check env (m,f,ast,wanted) =
      let env, (defs, _) =
        Typecheck.check_defs Targetset.empty (Name.from_string m) f None wanted env ast in
      if wanted then print_endline (Yojson.Safe.to_string (extract env defs));
      env
    in
    ignore (List.fold_left check Initial_env.initial_env inputs)
  with Reporting_basic.Fatal_error e -> Reporting_basic.report_error e
