function kind_json(k : access_kind) -> string =
  match k { Load => "\"load\"", Store => "\"store\"" }

function tag_json(tag : region) -> string =
  match tag {
    Buffer => "\"buffer\"", Result => "\"result\"", Scratch => "\"scratch\"",
    Outside => "\"outside\""
  }

function number(n : int) -> unit = { print(","); print(dec_str(n)) }

function show_fault(e : fault) -> unit = {
  print("],\"fault\":[");
  match e {
    Exhausted() => print("\"exhausted\""),
    BadLayout() => print("\"badLayout\""),
    BadPC() => print("\"badPC\""),
    Uninitialized(addr) => { print("\"uninitialized\""); number(addr) },
    Bounds(k, addr, n) => { print("\"bounds\","); print(kind_json(k)); number(addr); number(n) }
  };
  print_endline("]}")
}

// Stored newest first. Replay the caller prefix and all appended events in order.
function show_events(es : list(event)) -> unit =
  match es {
    [||] => (),
    e :: rest => {
      match rest { [||] => (), _ => { show_events(rest); print(",") } };
      print("[");
      print(kind_json(e.kind)); print(","); print(tag_json(e.tag));
      number(e.addr); number(e.width); number(e.value);
      print("]")
    }
  }

function show_result(entry : int, s : regs, m : memory) -> unit = {
  print("],\"value\":");
  if entry == 272 then print(dec_str(unsigned(truncate(s.r_rax, 8))))
  else print(dec_str(unsigned(truncate(s.r_rax, 32))));
  print(",\"base\":"); print(dec_str(m.base));
  print(",\"bytes\":[");
  var i : int = 0;
  while i < m.len do {
    if i != 0 then print(",");
    if get_slice_int(1, m.ready, i) == 0b0 then print("256")
    else print(dec_str(unsigned(get_slice_int(8, m.data, 8 * i))));
    i = i + 1
  };
  print("],\"events\":["); show_events(m.events); print_endline("]}")
}

function run(l : layout, input : memory, entry : int, x : bits(64), budget : int) -> unit = {
  print("{\"trace\":[");
  if valid(l) == false then show_fault(BadLayout())
  else {
    var s = initial(entry, l, x);
    var m = input;
    var pc : int = entry;
    var fuel : int = budget;
    var finished : bool = false;
    while fuel > 0 & finished == false do {
      match step(pc, l, s, m) {
        Next(target, next, mem) => {
          show_row(fuel == budget, pc, next, mem.count);
          pc = target; s = next; m = mem
        },
        Done(final, mem) => {
          show_row(fuel == budget, pc, final, mem.count);
          show_result(entry, final, mem);
          finished = true
        },
        Failed(e) => { show_fault(e); finished = true }
      };
      fuel = fuel - 1
    };
    if finished == false then show_fault(Exhausted())
  }
}
