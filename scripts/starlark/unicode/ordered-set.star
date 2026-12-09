# Run only in the pinned Go set-enabled dialect.
def snapshot(s):
    return ([repr(x) for x in s], repr(s), str(s))

def exercise():
    s = set([1.0, ('雪', (True,)), -0.0, 1, 0, ('雪', (True,))])
    alias = s
    initial = snapshot(s)
    alias.remove(1)
    removed = snapshot(s)
    alias.discard(1)
    absent = snapshot(s)
    alias.add(1)
    return (initial, removed, absent, snapshot(s))

def grow():
    s = set()
    for i in range(11, -1, -1):
        s.add(i)
    return s

empty = snapshot(set())
initial, removed, absent, restored = exercise()
grown = snapshot(grow())
s = set([(None,), ('雪',)])
nested = repr({'x': [(s,), s]})
percent = '%s|%r' % (s, set())
brace = '{0}|{0!s}|{0!r}'.format(s)

# Source spans can be selected independently for fault observations.
def unhashable(events):
    s = set([1])
    events.append(1)
    s.add([])
    events.append(2)

def tower():
    x = 7
    for i in range(13):
        x = (x,)
    return x

def deep_equal(events):
    s = set([tower()])
    events.append(1)
    s.add(tower())
    events.append(2)
