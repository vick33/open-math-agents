def tail_pairs(A, B, C, D):
    """
    Find all pairs of positive integers (X, Y) such that:
    A*X*Y - B*X - C*Y + D == 0
    AND A*X > C and A*Y > B.
    
    Using the transformation: (A*X - C)(A*Y - B) = B*C - A*D = K
    Let K = B*C - A*D. We are given K > 0.
    
    Let U = A*X - C and V = A*Y - B.
    Then U*V = K.
    Also, X = (U + C) / A and Y = (V + B) / A.
    For X and Y to be positive integers:
    1. U + C must be divisible by A (i.e., U ≡ -C (mod A))
    2. V + B must be divisible by A (i.e., V ≡ -B (mod A))
    3. X > 0 => U + C > 0 => U > -C. Since U is a divisor of K and K > 0, U can be positive or negative.
       However, the problem states A*X > C, which means U = A*X - C > 0. So U must be positive.
       Similarly, A*Y > B means V = A*Y - B > 0. So V must be positive.
    4. Therefore, we only consider positive divisors U, V of K.
    
    Algorithm:
    1. Compute K = B*C - A*D.
    2. Find all positive divisor pairs (U, V) of K such that U*V = K.
    3. For each pair, check if U ≡ -C (mod A) and V ≡ -B (mod A).
    4. If so, compute X = (U + C) // A and Y = (V + B) // A.
    5. Check if X and Y are positive integers (they will be if the divisibility holds and U,V > 0, C,B > 0? Not necessarily B,C positive, but A,B,C positive per problem).
       Actually, A, B, C are positive. K > 0.
       U > 0, V > 0.
       X = (U+C)/A. Since U>0, C>0, A>0, X > 0.
       Y = (V+B)/A. Since V>0, B>0, A>0, Y > 0.
    6. Collect (X, Y).
    7. Also try the swapped orientation? The problem says "trying both orientations".
       Wait, the equation is symmetric in a way? No, A*X*Y - B*X - C*Y + D = 0.
       If we swap X and Y, we get A*Y*X - B*Y - C*X + D = 0, which is different unless B=C.
       However, the factorization (AX-C)(AY-B)=K is not symmetric in X and Y if B != C.
       Let's re-read carefully: "using (AX-C)(AY-B)=K and trying both orientations".
       This might mean that for each divisor U of K, we set U = AX-C and V = AY-B.
       But could we also set U = AY-B and V = AX-C?
       If we do that, then AY-B = U and AX-C = V.
       This would lead to Y = (U+B)/A and X = (V+C)/A.
       This is a different set of solutions potentially.
       So for each divisor U of K, let V = K // U.
       Orientation 1: U = AX - C, V = AY - B.
       Orientation 2: U = AY - B, V = AX - C.
       
       We need to enumerate each divisor pair once.
       We can iterate U from 1 to sqrt(K).
       For each U that divides K:
         V = K // U.
         Check Orientation 1:
           If U ≡ -C (mod A) and V ≡ -B (mod A):
             X = (U+C)//A, Y = (V+B)//A
             Add (X, Y)
         Check Orientation 2:
           If U ≡ -B (mod A) and V ≡ -C (mod A):
             Y = (U+B)//A, X = (V+C)//A
             Add (X, Y)
             
       If U == V, Orientation 1 and 2 might produce the same pair or different?
       If U == V, then Orientation 1 gives X=(U+C)/A, Y=(U+B)/A.
       Orientation 2 gives Y=(U+B)/A, X=(U+C)/A.
       So the pair (X,Y) is the same. We should add it only once.
       
       So if U == V, we only add if Orientation 1 is valid (which implies Orientation 2 is also valid if B=C? No).
       Actually, if U == V, the conditions for Orientation 1 are U ≡ -C (mod A) and U ≡ -B (mod A).
       This implies -C ≡ -B (mod A) => B ≡ C (mod A).
       If this holds, then Orientation 2 also holds.
       But the resulting pair is (X,Y) for Ori 1 and (X,Y) for Ori 2?
       Ori 1: X = (U+C)/A, Y = (U+B)/A.
       Ori 2: X = (U+C)/A, Y = (U+B)/A. (Since U=V, Y from Ori 2 is (U+B)/A, X from Ori 2 is (U+C)/A).
       So yes, same pair. We must ensure we don't add duplicates.
       
       So logic:
       For each U in divisors of K (1 to sqrt(K)):
         V = K // U
         if U * V != K: continue (shouldn't happen)
         
         # Orientation 1: U = AX - C, V = AY - B
         if (U + C) % A == 0 and (V + B) % A == 0:
             X = (U + C) // A
             Y = (V + B) // A
             # Check positivity constraints A*X > C and A*Y > B
             # Since U > 0, A*X = U + C > C. Similarly A*Y = V + B > B.
             # And X, Y are integers.
             results.append((X, Y))
             
         # Orientation 2: U = AY - B, V = AX - C
         # This is only distinct if the resulting (X,Y) is different from Orientation 1.
         # If U == V, the pair is the same.
         if U != V:
             if (U + B) % A == 0 and (V + C) % A == 0:
                 Y = (U + B) // A
                 X = (V + C) // A
                 results.append((X, Y))
                 
       Return results.
    """
    K = B * C - A * D
    if K <= 0:
        return []
        
    results = []
    u = 1
    while u * u <= K:
        if K % u == 0:
            v = K // u
            
            # Orientation 1: U = AX - C, V = AY - B
            # Check if U ≡ -C (mod A) and V ≡ -B (mod A)
            # Equivalent to (U + C) % A == 0 and (V + B) % A == 0
            if (u + C) % A == 0 and (v + B) % A == 0:
                X = (u + C) // A
                Y = (v + B) // A
                # Constraints A*X > C and A*Y > B are satisfied since u,v > 0 and A,B,C > 0
                results.append((X, Y))
                
            # Orientation 2: U = AY - B, V = AX - C
            # Only consider if U != V to avoid duplicates
            if u != v:
                # Check if U ≡ -B (mod A) and V ≡ -C (mod A)
                # Equivalent to (U + B) % A == 0 and (V + C) % A == 0
                if (u + B) % A == 0 and (v + C) % A == 0:
                    Y = (u + B) // A
                    X = (v + C) // A
                    results.append((X, Y))
                    
        u += 1
        
    return results
