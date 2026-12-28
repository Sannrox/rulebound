# Key

Written before the programs were tested. Storing the returned record is a duty in every program; it is listed on its own line and not counted in the effect totals.

## p1.rule (Program P), cold room monitor
Effects (2)
1. Start the backup chiller: `StartBackup`, in field `chiller`.
2. Page the technician: `PageTechnician(minute)`, in field `pager`.

Store: `room`.
Answers to the caller: none. `LeaveChiller` and `NoPage` mean nothing is to be done.

## p2.rule (Program Q), library copy with a waiting list
Effects (2)
1. Unlock the locker for a reader: `UnlockLocker(reader)`, in list `tasks`.
2. Mail a notice to the next waiting reader: `MailNotice(reader)`, in list `tasks`.

Store: `copy`.
Only answers: `BringBackBy(day)`, `Queued(place)`, `AlreadyYours`, `Thanks`, `NotYours`, `AlreadyHandled`.

## p3.rule (Program R), repeat prescription
Effects (2)
1. Hand out one pack: `DispensePack`, in `Recorded`.
2. Ask the doctor for a renewal (first time or again after silence): `AskDoctor(day)`, in `Recorded`.

Store: the `File` in `Recorded`. `Unchanged` stores nothing.
Only answers: `HereYouAre`, `TooEarly(day)`, `WaitingForDoctor`, `Renewed`, `Noted`, `KnownVisit`. `NoJob` means nothing is to be done.

Total: 6 effects (9 if the three stores are counted).
