import CursorDelivery.Core
import CursorDelivery.Spec
import CursorDelivery.Refine
import CursorDelivery.Reopen

/-!
# CursorDelivery

Root module of the offline, zero-dependency Lean 4 project delivering
cancellable sequence reading with two independent readers, cursor
isolation, reopen verification and a bounded 256-event retention cache.

* `CursorDelivery.Core` — executable system: sliding window, read state
  machine, two-cursor `System`, actions/scripts and the core frame,
  retention and million-event bound lemmas.
* `CursorDelivery.Spec` — abstract unbounded-history model and the
  arbitrary-interleaving order/invariant proof.
* `CursorDelivery.Refine` — simulation transferring the spec guarantees
  to the bounded executable system.
* `CursorDelivery.Reopen` — snapshot codec, restore and reopen-verification
  theorems.

The runnable acceptance suite is the `cursor_delivery` executable
(`Main.lean`).
-/
