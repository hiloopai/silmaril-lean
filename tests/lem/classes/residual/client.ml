open Probe
let fail = { probe_method = (fun (_: bool) -> failwith "unused") }
let identity = { probe_method = (fun x -> x) }
let () =
  List.iter (fun b -> List.iter (fun x ->
    assert (narrow identity b x = x);
    List.iter (fun y -> assert (wide fail identity b x y = x))
      [true;false]) [true;false]) [true;false];
  print_endline "12 evaluations passed"
