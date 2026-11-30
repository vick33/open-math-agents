def has_close_four(roots, span):
    n = len(roots)
    if n < 4:
        return False
    
    # We need to find if there exists a window of 4 elements (consecutive in the sorted list)
    # such that roots[i+3] - roots[i] <= span.
    # Since the list is sorted, the minimal range for any 4 elements is achieved by taking
    # 4 consecutive elements. If any 4 elements fit in span, then the 4 consecutive ones
    # starting from the smallest of those 4 will also fit (or have an even smaller range).
    # So we just need to check all windows of 4 consecutive elements.
    
    i = 0
    while i <= n - 4:
        if roots[i + 3] - roots[i] <= span:
            return True
        i += 1
    
    return False
