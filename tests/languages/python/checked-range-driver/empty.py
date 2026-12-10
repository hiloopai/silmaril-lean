def gen():
    for i in range(0):
        yield i

it = gen()
x = next(it)
