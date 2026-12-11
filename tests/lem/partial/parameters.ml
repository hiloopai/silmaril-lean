let () =
  assert (Exps.test67a = 2);
  assert (Exps.test81 ("first", []) = "first");
  assert (Exps.test81 (false, []) = false);
  assert (try ignore (Exps.test81 (false, [0])); false with Match_failure _ -> true)
