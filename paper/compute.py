"""Enumerate the binary image on an integer lattice."""
from math import lcm
from ouropen_emit import Emitter


def main():
    out = Emitter()
    n = 6
    grid = lcm(*range(1, n + 1))
    sums = {0}
    for k in range(1, n + 1):
        sums |= {a + grid // k for a in sums}
    classes = {a % grid for a in sums}
    out.check('reflection', {max(sums) - a for a in sums} == sums)
    out.check('collision', len(sums) < 2 ** n)
    out.emit('image', len(sums), note='Distinct binary sums at height six')
    out.emit('classes', len(classes), note='Different fractional parts')
    out.save()


if __name__ == '__main__':
    main()
