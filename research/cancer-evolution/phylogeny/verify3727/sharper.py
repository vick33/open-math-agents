from essential import test
for m in (4,5,6):
    for k in (3,4,5):
        test(m,k-1,k,1)
        assert not test(m,k-1,k,2)
