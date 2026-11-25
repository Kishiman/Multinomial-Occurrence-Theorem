def occurrence_set(n, p):
    def generate_sequences(current_sum, remaining_length, order, sequence):
        if remaining_length == 0:
            if current_sum == n:
                result.append(sequence[:])
            return

        for i in range(order, n + 1):
            sequence.append(i)
            generate_sequences(current_sum + (i * (order + 1)), remaining_length - 1, i, sequence)
            sequence.pop()

    result = []
    generate_sequences(0, p, 0, [])
    result.sort(key=lambda x: (min(x), x))

    return result

# Example usage:
n_value = 10
p_value = 3
result_list = occurrence_set(n_value, p_value)
print(result_list)
