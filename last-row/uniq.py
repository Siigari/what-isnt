import json, rig; from ball import *
for par in (1, 0):
    b = json.load(open('whole-%d.json' % par))['box']; G = [hull(arb(x) - arb(.01), arb(y) + arb(.01)) for x, y in b]; print('par', par, 'box', b, 'at most one solution in the box (a little wider), for the whole square and every eps:', rig.unique(par, G))
