module CallFair {
  var x: int
  var y: int

  def start(a: int, b: int): bool = x == a and y == b
  action move(u: int, v: int): bool = all { x == u, x' = v, y' = y }
  action init = all { x' = 0, y' = 0 }
  action step = move(0, 1)

  temporal fair = start(0, 0) and always(move(0, 1).orKeep((x, y))) and weakFair(move(0, 1), (x, y))
  temporal strong = start(0, 0) and always(move(0, 1).orKeep((x, y))) and strongFair(move(0, 1), (x, y))
}
