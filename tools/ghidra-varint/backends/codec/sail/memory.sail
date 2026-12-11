enum region = { Buffer, Result, Scratch, Outside }
enum access_kind = { Load, Store }
struct event = { kind : access_kind, tag : region, addr : int, width : int, value : int }

// One validity bit per little-endian byte. Use arbitrary precision integers
// for span endpoints and for the packed backing array.
struct memory = {
  base : int, len : int, ready : int, data : int,
  count : int, events : list(event)
}
struct layout = { buffer : int, result : int, rsp : int }
union fault = {
  Bounds : (access_kind, int, int), Uninitialized : int,
  BadLayout : unit, BadPC : unit, Exhausted : unit
}
union access = { Success : (bits(8), memory), Failure : fault }
union flow = { Next : (int, regs, memory), Done : (regs, memory), Failed : fault }

function disjoint(a : int, n : int, b : int, m : int) -> bool =
  (a + n <= b) | (b + m <= a)

function valid(l : layout) -> bool = {
  let limit = 18446744073709551616;
  (l.buffer + 9 <= limit) & (l.result + 8 <= limit) &
  (l.rsp >= 10) & (l.rsp + 8 <= limit) &
  disjoint(l.buffer, 9, l.result, 8) &
  disjoint(l.buffer, 9, l.rsp - 10, 18) &
  disjoint(l.result, 8, l.rsp - 10, 18)
}

function locate(l : layout, m : memory, addr : int, n : int) -> region =
  if addr < m.base | addr + n > m.base + m.len then Outside
  else if l.buffer <= addr & addr + n <= l.buffer + 9 then Buffer
  else if l.result <= addr & addr + n <= l.result + 8 then Result
  else if l.rsp - 10 <= addr & addr + n <= l.rsp then Scratch
  else Outside

function record(m : memory, e : event) -> memory =
  { m with count = m.count + 1, events = e :: m.events }

function read_byte(l : layout, m : memory, addr : int) -> access = {
  let i = abs_int(addr - m.base);
  match locate(l, m, addr, 1) {
    Outside => Failure(Bounds(Load, addr, 1)),
    tag => if get_slice_int(1, m.ready, i) == 0b0 then Failure(Uninitialized(addr))
           else {
             let v = get_slice_int(8, m.data, i * 8);
             let e : event = struct { kind = Load, tag = tag, addr = addr, width = 1, value = unsigned(v) };
             Success(v, record(m, e))
           }
  }
}

function write_bytes(l : layout, m : memory, addr : int, n : int, v : bits(64)) -> access = {
  let i = abs_int(addr - m.base);
  match locate(l, m, addr, n) {
    Outside => Failure(Bounds(Store, addr, n)),
    tag => {
      let data = if n == 1 then set_slice_int(8, m.data, i * 8, truncate(v, 8))
                 else set_slice_int(64, m.data, i * 8, v);
      let ready = if n == 1 then set_slice_int(1, m.ready, i, 0b1)
                  else set_slice_int(8, m.ready, i, 0xff);
      let updated = { m with data = data, ready = ready };
      let e : event = struct { kind = Store, tag = tag, addr = addr, width = n, value = unsigned(v) };
      Success(0x00, record(updated, e))
    }
  }
}
