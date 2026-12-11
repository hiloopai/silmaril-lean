(* Exercise the original generated OCaml functions, including Match_failure. *)
open MachineDefValue

let selected mask x = mask land (1 lsl x) <> 0
let subset mask = List.filter (selected mask) [0; 1; 2; 3]
let dict = { Lem_basic_classes.setElemCompare_method = Int.compare }

let filters () =
  for mask = 0 to 15 do
    let input = Pset.from_list Int.compare (subset mask) in
    for keep = 0 to 15 do
      let got = MachineDefUtils.set_filter dict (selected keep) input in
      if Pset.elements got <> subset (mask land keep) then failwith "incorrect filter"
    done
  done

let optional_images () =
  (* All functions from four indices to {None, Some 0, Some 1} and
     all subsets of those indices. Distinct inputs can have equal images. *)
  for code = 0 to 80 do
    let f x =
      match code / [|1; 3; 9; 27|].(x) mod 3 with
      | 0 -> None
      | n -> Some (n - 1)
    in
    for mask = 0 to 15 do
      let xs = subset mask in
      let got = MachineDefUtils.set_option_map dict f (Pset.from_list Int.compare xs) in
      let want = List.sort_uniq Int.compare (List.filter_map f xs) in
      if Pset.elements got <> want then failwith "incorrect guarded image"
    done
  done

let closures () =
  (* All directed graphs on three vertices, including cycles and loops.
     Vertex 3 is always outside the endpoints. Use independent all-pairs
     reachability, then compare columns to check the edge direction. *)
  let eq = { Lem_basic_classes.isEqual_method = Int.equal;
             isInequal_method = (fun x y -> x <> y) } in
  let vertices = [0; 1; 2; 3] in
  for mask = 0 to 511 do
    let edge y x = y < 3 && x < 3 && selected mask (3*y + x) in
    let pairs = List.init 9 (fun i -> (i/3, i mod 3)) in
    let r = Pset.from_list compare (List.filter (fun (y,x) -> edge y x) pairs) in
    let path = Array.init 4 (fun y -> Array.init 4 (fun x -> y = x || edge y x)) in
    for z = 0 to 3 do
      for y = 0 to 3 do
        for x = 0 to 3 do
          path.(y).(x) <- path.(y).(x) || (path.(y).(z) && path.(z).(x))
        done
      done
    done;
    List.iter (fun x ->
      let pred = MachineDefUtils.immediate_predecessors eq eq dict dict r x in
      let got = MachineDefUtils.down_closure eq dict r x in
      if Pset.elements pred <> List.filter (fun y -> edge y x) vertices
         || Pset.elements got <> List.filter (fun y -> path.(y).(x)) vertices
      then failwith (Printf.sprintf "incorrect predecessors or closure on graph %d at %d" mask x)
    ) vertices
  done

let observe thunk = try Some (thunk ()) with Match_failure _ -> None

let operations () =
  let cases = List.map (fun i -> intToV i, Some i)
    [Int32.min_int; -1l; 0l; 1l; Int32.max_int] @
    [Rigid (Symbolic "v"), None; Flexible 0, None] in
  List.iter (fun (x, a) ->
    let want = Option.map (fun i -> intToV (Int32.neg i)) a in
    if observe (fun () -> unop Int32.neg x) <> want then failwith "incorrect unary case";
    List.iter (fun (y, b) ->
      let want = match a, b with
        | Some i, Some j -> Some (intToV (Int32.sub i j))
        | _ -> None
      in
      if observe (fun () -> binop () Int32.sub x y) <> want then failwith "incorrect binary case"
    ) cases
  ) cases

let substitutions () =
  let cases = [Flexible 0; Flexible 1; Rigid (Symbolic "v"); intToV 0l] in
  let entries = None :: List.map Option.some cases in
  let put k v m = match v with None -> m | Some y -> Pmap.add k y m in
  List.iter (fun a -> List.iter (fun b ->
    let m = put 0 a (put 1 b (Pmap.empty Int.compare)) in
    List.iter (fun x ->
      let rigid, want = match x with
        | Rigid _ -> true, x
        | Flexible k -> false, Option.value ~default:x (if k = 0 then a else b)
      in
      if is_determined x <> rigid || subst_var m x <> want then failwith "incorrect substitution"
    ) cases
  ) entries) entries

let () = filters (); optional_images (); closures (); operations (); substitutions ()
