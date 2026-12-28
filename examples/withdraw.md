# Withdraw

An account holds 100 cents. Its ID is 42. The caller requests 30 cents.

## Proposed guarantees

The amount must be positive. Balances cannot be negative. Success returns the old balance minus the amount. Failure is allowed only when the amount exceeds the balance.

<details>
<summary>What else could a successful result contain?</summary>

The implementation could return account 99 with 70 cents. It could even preserve ID 1 in both examples from the proposal and change IDs everywhere else.

Require success to return the original account with only its balance changed. Would a reviewer still need to list every protected field if we added a currency tomorrow?

</details>
