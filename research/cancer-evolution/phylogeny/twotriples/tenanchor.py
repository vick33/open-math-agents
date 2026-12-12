from tree_mixed import count
rows='000.00 00.000 100.0. 0.1011 .1.011 .1.112 ..0112 1.00.2 0010.. 0000.0'.split()
print('arities',[len(set(c)-{'.'})+c.count('.') for c in zip(*rows)])
print('display counts', count(rows))
print('deleting rows',[count(rows[:i]+rows[i+1:])[0] for i in range(len(rows))])

