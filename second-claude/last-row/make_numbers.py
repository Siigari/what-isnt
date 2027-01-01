"""numbers.npz (Lucy) -> numbers.bin for single.cpp:   python make_numbers.py path/to/numbers.npz"""
import sys, numpy as np
d = np.load(sys.argv[1]); np.column_stack([d['m'].astype(float), d['z']]).astype('<f8').tofile('numbers.bin'); print(len(d['m']), 'sizes')
