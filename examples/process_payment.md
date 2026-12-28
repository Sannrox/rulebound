# Process payment

A worker sends a charge for 500 cents. The payment service accepts it. The worker crashes before saving the receipt. A replacement worker receives the same request.

## Proposed guarantees

Every successful response has a durable receipt. The local store allows only one receipt per payment ID.

<details>
<summary>What could go wrong during recovery?</summary>

The replacement could send a second charge and save one receipt. Both local guarantees hold.

Require at most one external charge per payment ID. Persist the ID and amount before sending. If the service deduplicates retries, reuse that ID within its guaranteed retention window. Reject reuse with a different amount.

If the service can no longer establish the outcome, keep the payment unresolved for reconciliation. A missing local receipt cannot establish that the charge failed.

</details>
