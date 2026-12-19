import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step26890 : Forces 17 181 12 [1,3,0,0,0,10,0,0,8,0,6,0,0,9,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10c283166cc524cae51cc4cf34618830c2),(4,p 0x10c283166cc524bae51cc44f34618830c2),(12,p 0x10c273166cc524baa49cc44f34518828c2),(8,p 0x10b6631664b524aa641cc3cb24418820c2),(4,p 0xdb263165ca5248a239cc3491c318818c2),(2,p 0x366318294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step26891 : Forces 17 181 12 [1,3,11,0,0,10,0,0,8,0,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 13 15 14 ?_
  decide +kernel

theorem step49211 : Forces 17 181 13 [1,3,0,11,0,10,0,0,8,0,6,0,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b36629265728e626394834618830c2),(4,p 0x861418b3662925d728e622394834618830c2),(12,p 0x861398b3662925d524e622394834518828c2),(8,p 0x85b318b325a9255320e61e294824418820c2),(4,p 0x1b64c62cb94a491447398314a1c318818c2),(2,p 0x6cc630529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step49212 : Forces 17 181 13 [1,3,12,11,0,10,0,0,8,0,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step49213 : Forces 17 181 13 [1,3,0,11,12,10,0,0,8,0,6,0,0,9,5,2] [] Required := by
  refine priced 9997 [(62,p 0x430a0c59b314932b94730939441c83c718838c2),(125,p 0x430a0c59b314932b94730939439c834618830c2),(487,p 0x430a0c59b31492eb94730839439c834618830c2),(50,p 0x42d9ac59931492e990730739439c834618830c2),(187,p 0x216cc62cc96a4954c839839ca24418820c2)] ?_
  decide +kernel

theorem step68897 : Forces 17 181 14 [1,3,0,11,0,10,12,0,8,0,6,0,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step68898 : Forces 17 181 14 [1,3,13,11,0,10,12,0,8,0,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step68899 : Forces 17 181 14 [1,3,0,11,13,10,12,0,8,0,6,0,0,9,5,2] [] Required := by
  refine priced 9999 [(143,p 0x2185062cd98a4992d071483094144a083c718838c2),(571,p 0x10c283166cc524b96838a418420a34618830c2),(36,p 0x85b318b325a9254941c420c34518828c2),(107,p 0x85b318b325a9254941c420c24418820c2)] ?_
  decide +kernel

theorem step68900 : Forces 17 181 14 [1,3,0,11,0,10,12,13,8,0,6,0,0,9,5,2] [] Required := by
  refine priced 10002 [(397,p 0x2185062cd98a48c5205a8e294626414834618830c2),(714,p 0x85b358b325a9229481e314824418820c2),(79,p 0x42d98c5972d491a294824418820c2),(80,p 0x3ac98c59729491a294824418820c2)] ?_
  decide +kernel

theorem step68901 : Forces 17 181 14 [1,3,0,11,0,10,12,0,8,13,6,0,0,9,5,2] [] Required := by
  refine priced 9999 [(118,p 0x2185062c8314418932620e2d062649483c718838c2),(117,p 0x2185062c8314398932620e2d062649483c718838c2),(118,p 0x2185062c8314398932620e2d062641483c718838c2),(39,p 0x2185062c6b1431892e5a0e290622394834618830c2),(392,p 0x10b66316318a2a4a0e21061e314824418820c2),(314,p 0x3ec98c59321071a294824418820c2)] ?_
  decide +kernel

theorem step68902 : Forces 17 181 14 [1,3,0,11,0,10,12,0,8,0,6,13,0,9,5,2] [] Required := by
  refine priced 10005 [(455,p 0x2141ac20d59b3149325a0e290622394834618830c2),(303,p 0x2141ac20d59b3149325a0e250622394834618830c2),(151,p 0x35ad2e52924c841c294a24418820c2)] ?_
  decide +kernel

theorem step68903 : Forces 17 181 14 [1,3,0,11,0,10,12,0,8,0,6,0,13,9,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step49214 : Forces 17 181 13 [1,3,0,11,0,10,12,0,8,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step68897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68898⟩, True.intro⟩, step68899⟩, True.intro⟩, True.intro⟩, step68900⟩, True.intro⟩, step68901⟩, True.intro⟩, step68902⟩, step68903⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49215 : Forces 17 181 13 [1,3,0,11,0,10,0,12,8,0,6,0,0,9,5,2] [] Required := by
  refine priced 9998 [(552,p 0x430a0c59b314918a41728e626394834618830c2),(61,p 0x430a0c59b314918a41728e622394834618830c2),(62,p 0x42d9ac5992d4916a41324e61a31482c418820c2),(61,p 0x42d98c5992d4914a41320e61a314824418820c2),(246,p 0x216cc62cb96a49320e61a294824418820c2),(61,p 0x1d64c62cb96a4911ce61a294824418820c2)] ?_
  decide +kernel

theorem step49216 : Forces 17 181 13 [1,3,0,11,0,10,0,0,8,12,6,0,0,9,5,2] [] Required := by
  refine priced 10005 [(122,p 0x430a0c59062873126572ce62641483c718838c2),(152,p 0x430a0c58e6286b126572ce62639483c618830c2),(243,p 0x430a0c58d628631265728e626394834618830c2),(243,p 0x42d98c58c628631255320e61e314824418820c2),(30,p 0x2164c62c63144d11ce61a294824418820c2),(243,p 0x10b263164d11ce61a294824418820c2),(31,p 0xeb263164d11ce61a294824418820c2)] ?_
  decide +kernel

theorem step49217 : Forces 17 181 13 [1,3,0,11,0,10,0,0,8,0,6,12,0,9,5,2] [] Required := by
  refine priced 10003 [(185,p 0x42835841ab366a9265728e626394834618830c2),(185,p 0x42835841ab36629265728e622394834618830c2),(371,p 0x42835841ab36629265724e622394834618830c2),(185,p 0xd6b4b94a493447398294a24418820c2)] ?_
  decide +kernel

theorem step49218 : Forces 17 181 13 [1,3,0,11,0,10,0,0,8,0,6,0,12,9,5,2] [] Required := by
  refine priced 10003 [(667,p 0x21418b3662925d728e622394834618830c2),(333,p 0x1b318b325a9255320e61e294824418820c2)] ?_
  decide +kernel

theorem step26892 : Forces 17 181 12 [1,3,0,11,0,10,0,0,8,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step49211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49212⟩, True.intro⟩, step49213⟩, True.intro⟩, step49214⟩, step49215⟩, True.intro⟩, step49216⟩, True.intro⟩, step49217⟩, step49218⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26893 : Forces 17 181 12 [1,3,0,0,11,10,0,0,8,0,6,0,0,9,5,2] [] Required := by
  refine priced 10000 [(109,p 0x861418b36629265728e612728f34618830c2),(592,p 0x861418b3662925d728e612728f34618830c2),(10,p 0x8613d8b3662925d524e610728f34618830c2),(30,p 0x42d98c5972d492678e730b1c318818c2),(108,p 0x3ac98c5972d492678e730b1c318818c2),(50,p 0xe98c6172d492678e730b1c318818c2),(79,p 0xd98c6172d492278e730b1c318818c2),(29,p 0xd98c6172d492278e73091c318818c2),(193,p 0xd98c60a52888e73891c318818c2)] ?_
  decide +kernel

theorem step49219 : Forces 17 181 13 [1,3,0,0,0,10,11,0,8,0,6,0,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41c520c4cf34618830c2),(4,p 0x861418b3662925cb41c520c44f34618830c2),(12,p 0x861398b3662925ca41c4a0c44f34518828c2),(8,p 0x85b318b325a9254941c420c3cb24418820c2),(4,p 0x36c98c597294922420e3491c318818c2),(2,p 0xd98c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step49220 : Forces 17 181 13 [1,3,12,0,0,10,11,0,8,0,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step68904 : Forces 17 181 14 [1,3,0,12,0,10,11,0,8,0,6,0,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step68905 : Forces 17 181 14 [1,3,13,12,0,10,11,0,8,0,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step68906 : Forces 17 181 14 [1,3,0,12,13,10,11,0,8,0,6,0,0,9,5,2] [] Required := by
  refine priced 9999 [(143,p 0x2185062cd98a4992d071483094144a083c718838c2),(571,p 0x10c283166cc524b96838a418420a34618830c2),(36,p 0x85b318b325a9254941c420c34518828c2),(107,p 0x85b318b325a9254941c420c24418820c2)] ?_
  decide +kernel

theorem step68907 : Forces 17 181 14 [1,3,0,12,0,10,11,13,8,0,6,0,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step68908 : Forces 17 181 14 [1,3,0,12,0,10,11,0,8,13,6,0,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step105347 : Forces 17 181 16 [1,3,0,12,0,10,11,0,8,0,6,13,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step105348 : Forces 17 181 16 [1,3,15,12,0,10,11,0,8,0,6,13,0,9,5,2] [] Required := by
  refine collision 0 3 10 12 19 ?_
  decide +kernel

theorem step105349 : Forces 17 181 16 [1,3,0,12,15,10,11,0,8,0,6,13,0,9,5,2] [] Required := by
  refine priced 40 [(1,p 0x8506b083566cc524c96838a4184a0a34618830c2),(2,p 0x8506b083566cc524b96838a418420a34618830c2),(1,p 0x1ad697294922420e1c318818c2)] ?_
  decide +kernel

theorem step105350 : Forces 17 181 16 [1,3,0,12,0,10,11,15,8,0,6,13,0,9,5,2] [] Required := by
  refine priced 10001 [(482,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(241,p 0x10a0d6106acd98a48c5205a8e294622394834518828c2),(602,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step105351 : Forces 17 181 16 [1,3,0,12,0,10,11,0,8,15,6,13,0,9,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step105352 : Forces 17 181 16 [1,3,0,12,0,10,11,0,8,0,6,13,15,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step84871 : Forces 17 181 15 [1,3,0,12,0,10,11,0,8,0,6,13,0,9,5,2] [] Required := by
  refine splitGap ?_ step105347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105348⟩, True.intro⟩, step105349⟩, True.intro⟩, True.intro⟩, step105350⟩, True.intro⟩, step105351⟩, True.intro⟩, True.intro⟩, step105352⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68909 : Forces 17 181 14 [1,3,0,12,0,10,11,0,8,0,6,13,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step84871
  decide +kernel

theorem step68910 : Forces 17 181 14 [1,3,0,12,0,10,11,0,8,0,6,0,13,9,5,2] [] Required := by
  refine priced 714 [(4,p 0x10a0c5a13949325a0e2d062641483c718838c2),(12,p 0x10a0c59b3149325a0e290626394834618830c2),(24,p 0x10a0c59b31492e5a0e25062239482c518828c2),(11,p 0xd98c5992d492a4a0e21061e314824418820c2),(27,p 0x6cc62cb96a49325071e314824418820c2),(11,p 0x6cc62cb96a49325071e294824418820c2)] ?_
  decide +kernel

theorem step49221 : Forces 17 181 13 [1,3,0,12,0,10,11,0,8,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step68904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68905⟩, True.intro⟩, step68906⟩, True.intro⟩, True.intro⟩, step68907⟩, True.intro⟩, step68908⟩, True.intro⟩, step68909⟩, step68910⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49222 : Forces 17 181 13 [1,3,0,0,12,10,11,0,8,0,6,0,0,9,5,2] [] Required := by
  refine priced 10003 [(23,p 0x430a0c5a1414932620e2d061682913c718838c2),(137,p 0x430a0c59b3149325a0e290612828f3c618830c2),(378,p 0x430a0c59b31492e5a0e290612828f3c618830c2),(138,p 0x430a0c59b31492e5a0e290612828f34618830c2),(172,p 0x10b263165cb524990838b1c318818c2),(103,p 0xeb263165ca52489083891c318818c2),(57,p 0xdb263165ca52489083891c318818c2),(103,p 0x36c98c59729491084091c318818c2)] ?_
  decide +kernel

theorem step49223 : Forces 17 181 13 [1,3,0,0,0,10,11,12,8,0,6,0,0,9,5,2] [] Required := by
  refine priced 10004 [(48,p 0x430a0c59b314918a40b51c528c4d134618830c2),(480,p 0x430a0c59b314918a40b51c528c4cf34618830c2),(48,p 0x430a0c59b314916a40b51c528c4cf34618830c2),(95,p 0x10ba6b1664b52452903cb24418820c2),(240,p 0x10b6631664b52452903cb24418820c2),(96,p 0x85b318b2e5a923cb24418820c2),(168,p 0x6cc63052942c91c318818c2)] ?_
  decide +kernel

theorem step49224 : Forces 17 181 13 [1,3,0,0,0,10,11,0,8,12,6,0,0,9,5,2] [] Required := by
  refine priced 9996 [(444,p 0x430a0c5906286b1264b41c5a0c4d13c718838c2),(445,p 0x216cc62c631454941c420c3cb24418820c2),(222,p 0x6cc63042102c91c318818c2)] ?_
  decide +kernel

theorem step49225 : Forces 17 181 13 [1,3,0,0,0,10,11,0,8,0,6,12,0,9,5,2] [] Required := by
  refine priced 5002 [(115,p 0x42835841ab3a6a9264b41c520c4cf34618830c2),(115,p 0x42835841ab36629264b41c520c4cf34618830c2),(115,p 0x42835841ab36629264b41c520c44f34618830c2),(287,p 0x1ad68a52842102c91c318818c2)] ?_
  decide +kernel

theorem step49226 : Forces 17 181 13 [1,3,0,0,0,10,11,0,8,0,6,0,12,9,5,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step26894 : Forces 17 181 12 [1,3,0,0,0,10,11,0,8,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step49219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49220⟩, step49221⟩, step49222⟩, True.intro⟩, True.intro⟩, step49223⟩, True.intro⟩, step49224⟩, True.intro⟩, step49225⟩, step49226⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26895 : Forces 17 181 12 [1,3,0,0,0,10,0,11,8,0,6,0,0,9,5,2] [] Required := by
  refine priced 10000 [(614,p 0x861418b36629231482e51cc4cf34618830c2),(88,p 0x85b358b325a9229482641cc3cd24418820c2),(87,p 0x85b358b2e5a9229482641cc34b24418820c2),(88,p 0x85b318b2e5a9229482641cc34b24418820c2),(88,p 0x859318b2e5a9229482641cc34b24418820c2),(175,p 0xd98c60a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step26896 : Forces 17 181 12 [1,3,0,0,0,10,0,0,8,11,6,0,0,9,5,2] [] Required := by
  refine priced 9999 [(151,p 0x861418b20c50d624cae59cc5513c718838c2),(189,p 0x861418b20c50d624cae59cc4cf3c618830c2),(99,p 0x861418b1ac50c624cae51cc4cf34618830c2),(302,p 0x42d98c58c628aa641cc3cd24418820c2),(202,p 0x42d98c58c628aa239cc34d24418820c2),(115,p 0x1d64c62c99e39cc34924318818c2),(65,p 0x1b64c62c99e39cc34924318818c2),(115,p 0x6cc63099e39cc3491c318818c2)] ?_
  decide +kernel

theorem step26897 : Forces 17 181 12 [1,3,0,0,0,10,0,0,8,0,6,11,0,9,5,2] [] Required := by
  refine priced 10003 [(741,p 0x8506b083566cc524cae51cc44f34618830c2),(370,p 0x6b5a294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step26898 : Forces 17 181 12 [1,3,0,0,0,10,0,0,8,0,6,0,11,9,5,2] [] Required := by
  refine priced 10001 [(136,p 0x42831674d524cae51cc4cf34618830c2),(319,p 0x4283166cc524bae51cc44f34618830c2),(181,p 0x4283166cc524baa49cc44f34518828c2),(91,p 0x366b165cb524aa641cc3cd24418820c2),(137,p 0x3663165cb524aa641cc3cd24418820c2),(91,p 0x3663165cb5249a239cc34b24418820c2),(272,p 0x63185ca5249a239cc3491c318818c2)] ?_
  decide +kernel

theorem step10827 : Forces 17 181 11 [1,3,0,0,0,10,0,0,8,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step26890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26891⟩, step26892⟩, step26893⟩, True.intro⟩, step26894⟩, step26895⟩, True.intro⟩, step26896⟩, True.intro⟩, step26897⟩, step26898⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26899 : Forces 17 181 12 [1,3,0,0,0,0,10,0,8,0,6,0,0,9,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c9683954cf34618830c2),(4,p 0x10c283166cc524b96839544f34618830c2),(12,p 0x10c273166cc524b94839344f34518828c2),(8,p 0x10b6631664b524a9283913cb24418820c2),(4,p 0xdb263165ca524890838f3491c318818c2),(2,p 0x366318294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step26900 : Forces 17 181 12 [1,3,11,0,0,0,10,0,8,0,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 13 15 14 ?_
  decide +kernel

theorem step49227 : Forces 17 181 13 [1,3,0,11,0,0,10,0,8,0,6,0,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41caa6394834618830c2),(4,p 0x861418b3662925cb41caa2394834618830c2),(12,p 0x861398b3662925ca41c9a2394834518828c2),(8,p 0x85b318b325a9254941c89e294824418820c2),(4,p 0x1b64c62cb94a49121071e314a1c318818c2),(2,p 0x6cc630529421081a294a1c318818c2)] ?_
  decide +kernel

theorem step49228 : Forces 17 181 13 [1,3,12,11,0,0,10,0,8,0,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step49229 : Forces 17 181 13 [1,3,0,11,12,0,10,0,8,0,6,0,0,9,5,2] [] Required := by
  refine priced 10003 [(115,p 0x430a0c59f3549325a0e5c931441883c718838c2),(34,p 0x430a0c59b3149325a0e54931441883c718838c2),(265,p 0x430a0c59b31492e5a0e4c8314398834618830c2),(253,p 0x4309cc59931492e5a0e4c831439882c518828c2),(207,p 0x42e9ac59931492e520e44731439882c518828c2),(74,p 0x2164c62cb96a49325071e398a24418820c2)] ?_
  decide +kernel

theorem step68911 : Forces 17 181 14 [1,3,0,11,0,12,10,0,8,0,6,0,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step68912 : Forces 17 181 14 [1,3,13,11,0,12,10,0,8,0,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step68913 : Forces 17 181 14 [1,3,0,11,13,12,10,0,8,0,6,0,0,9,5,2] [] Required := by
  refine priced 10002 [(398,p 0x2185062ce9aa4992d0716830941442083c718838c2),(50,p 0x2185062cd98a4972d0714830941442083c718838c2),(149,p 0x10c283166cc524b96838a418420a34618830c2),(50,p 0x10c2831664c524b968389418420a34618830c2),(149,p 0x42c98c5992d49264a0e24418820c2)] ?_
  decide +kernel

theorem step68914 : Forces 17 181 14 [1,3,0,11,0,12,10,13,8,0,6,0,0,9,5,2] [] Required := by
  refine priced 10002 [(397,p 0x2185062cd98a48c5205a8e294626414834618830c2),(714,p 0x85b358b325a9229481e314824418820c2),(79,p 0x42d98c5972d491a294824418820c2),(80,p 0x3ac98c59729491a294824418820c2)] ?_
  decide +kernel

theorem step68915 : Forces 17 181 14 [1,3,0,11,0,12,10,0,8,13,6,0,0,9,5,2] [] Required := by
  refine priced 9999 [(118,p 0x2185062c8314418932620e2d062649483c718838c2),(117,p 0x2185062c8314398932620e2d062649483c718838c2),(118,p 0x2185062c8314398932620e2d062641483c718838c2),(39,p 0x2185062c6b1431892e5a0e290622394834618830c2),(392,p 0x10b66316318a2a4a0e21061e314824418820c2),(314,p 0x3ec98c59321071a294824418820c2)] ?_
  decide +kernel

theorem step105353 : Forces 17 181 16 [1,3,0,11,0,12,10,0,8,0,6,13,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step105354 : Forces 17 181 16 [1,3,15,11,0,12,10,0,8,0,6,13,0,9,5,2] [] Required := by
  refine collision 0 3 10 12 19 ?_
  decide +kernel

theorem step105355 : Forces 17 181 16 [1,3,0,11,15,12,10,0,8,0,6,13,0,9,5,2] [] Required := by
  refine priced 15 [(1,p 0x10a0d6106ace9aa4992d0714830941442083c718838c2)] ?_
  decide +kernel

theorem step105356 : Forces 17 181 16 [1,3,0,11,0,12,10,15,8,0,6,13,0,9,5,2] [] Required := by
  refine priced 10000 [(635,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(317,p 0x109ad6192d491a294824418820c2),(159,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step105357 : Forces 17 181 16 [1,3,0,11,0,12,10,0,8,15,6,13,0,9,5,2] [] Required := by
  refine priced 10005 [(103,p 0x10a0d6106ac835441a932620e2d062641483c718838c2),(103,p 0x10a0d6106ac835439a932620e2d062641483c618830c2),(413,p 0x8506b0835635aa325a0e290626394834618830c2),(721,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step105358 : Forces 17 181 16 [1,3,0,11,0,12,10,0,8,0,6,13,15,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step84872 : Forces 17 181 15 [1,3,0,11,0,12,10,0,8,0,6,13,0,9,5,2] [] Required := by
  refine splitGap ?_ step105353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105354⟩, True.intro⟩, step105355⟩, True.intro⟩, True.intro⟩, step105356⟩, True.intro⟩, step105357⟩, True.intro⟩, True.intro⟩, step105358⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68916 : Forces 17 181 14 [1,3,0,11,0,12,10,0,8,0,6,13,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step84872
  decide +kernel

theorem step68917 : Forces 17 181 14 [1,3,0,11,0,12,10,0,8,0,6,0,13,9,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step49230 : Forces 17 181 13 [1,3,0,11,0,12,10,0,8,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step68911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68912⟩, True.intro⟩, step68913⟩, True.intro⟩, True.intro⟩, step68914⟩, True.intro⟩, step68915⟩, True.intro⟩, step68916⟩, step68917⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49231 : Forces 17 181 13 [1,3,0,11,0,0,10,12,8,0,6,0,0,9,5,2] [] Required := by
  refine priced 10002 [(288,p 0x430a0c59b314918a40b51caa6414834618830c2),(178,p 0x430a0c59b314918a40b51c9a239482c518828c2),(258,p 0x4309cc599314916a40b51c9a239482c518828c2),(10,p 0x216cc62cc96a48a52089e294824418820c2),(199,p 0x10b263165cb52489a294824418820c2),(29,p 0x10b263165ca52489a294824418820c2),(199,p 0xeb263165ca52489a294824418820c2)] ?_
  decide +kernel

theorem step49232 : Forces 17 181 13 [1,3,0,11,0,0,10,0,8,12,6,0,0,9,5,2] [] Required := by
  refine priced 9999 [(267,p 0x430a0c590628731264c41cba641483c718838c2),(186,p 0x4309cc58c62863125cb41c99e39482c518828c2),(82,p 0x42e9ac58c62863125ca41c99e39482c518828c2),(494,p 0x216cc62c631454941c79e314824418820c2),(41,p 0x2164c62c631454941c79a294824418820c2),(62,p 0xeb263164c841c79a294824418820c2)] ?_
  decide +kernel

theorem step49233 : Forces 17 181 13 [1,3,0,11,0,0,10,0,8,0,6,12,0,9,5,2] [] Required := by
  refine priced 40 [(1,p 0x42835841ab36629264b41caa2394834618830c2),(2,p 0x42835841ab36629264b41c9a2394834618830c2),(1,p 0xd6b4b94a49321071e294a24318818c2)] ?_
  decide +kernel

theorem step49234 : Forces 17 181 13 [1,3,0,11,0,0,10,0,8,0,6,0,12,9,5,2] [] Required := by
  refine priced 10003 [(617,p 0x21418b3662925cb41caa2394834618830c2),(124,p 0x21398b3262925cb41c9a239482c518828c2),(247,p 0x1b318b2e5a9254941c79a294824418820c2)] ?_
  decide +kernel

theorem step26901 : Forces 17 181 12 [1,3,0,11,0,0,10,0,8,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step49227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49228⟩, True.intro⟩, step49229⟩, step49230⟩, True.intro⟩, step49231⟩, True.intro⟩, step49232⟩, True.intro⟩, step49233⟩, step49234⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49235 : Forces 17 181 13 [1,3,0,0,11,0,10,0,8,0,6,0,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41ca92628f34618830c2),(4,p 0x861418b3662925cb41ca90628f34618830c2),(12,p 0x861398b3662925ca41c990628f34518828c2),(8,p 0x85b318b325a9254941c88e628b24418820c2),(4,p 0x6d9318b2e529244841c78c62891c318818c2),(2,p 0x6cc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step49236 : Forces 17 181 13 [1,3,12,0,11,0,10,0,8,0,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step49237 : Forces 17 181 13 [1,3,0,12,11,0,10,0,8,0,6,0,0,9,5,2] [] Required := by
  refine priced 10000 [(62,p 0x430a0c5a13949325a0e5ca31449883c718838c2),(390,p 0x430a0c59b31492e5a0e4c8314398834618830c2),(140,p 0x4309cc59931492e5a0e4c831439882c518828c2),(320,p 0x42e9ac59931492e520e4c731439882c518828c2),(16,p 0x42d98c5992d492a4a0e3c731431882c418820c2),(23,p 0x42c98c5972d49264a0e3c7314318824418820c2)] ?_
  decide +kernel

theorem step49238 : Forces 17 181 13 [1,3,0,0,11,12,10,0,8,0,6,0,0,9,5,2] [] Required := by
  refine priced 10003 [(667,p 0x430a0c59b31492e5a0e250612828f34618830c2),(666,p 0xeb263165cb524990838b1c318818c2)] ?_
  decide +kernel

theorem step49239 : Forces 17 181 13 [1,3,0,0,11,0,10,12,8,0,6,0,0,9,5,2] [] Required := by
  refine priced 10003 [(317,p 0x430a0c59b314916a40b51c992628f34618830c2),(477,p 0x4309cc599314916a40b51c990628f2c518828c2),(476,p 0xeb263165ca52478c628b1c318818c2),(159,p 0x3663182d4a0c63091c318818c2)] ?_
  decide +kernel

theorem step49240 : Forces 17 181 13 [1,3,0,0,11,0,10,0,8,12,6,0,0,9,5,2] [] Required := by
  refine priced 9997 [(312,p 0x430a0c5906287b1264c41cb9462913c718838c2),(313,p 0x42e9ac58c62863125ca41c88e628d2c518828c2),(625,p 0xfb263164c841c78c628b24318818c2)] ?_
  decide +kernel

theorem step49241 : Forces 17 181 13 [1,3,0,0,11,0,10,0,8,0,6,12,0,9,5,2] [] Required := by
  refine priced 10007 [(57,p 0x42835841ab426a9264c41ca92628f3c618830c2),(283,p 0x42835841ab36629264b41ca92628f34618830c2),(57,p 0x42835841ab36629264b41c992628f34618830c2),(340,p 0x42835841ab36629264b41c990628f34618830c2),(170,p 0xd6b45a9421080c63091c318818c2),(28,p 0xd6b4529421080c63091c318818c2),(170,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step49242 : Forces 17 181 13 [1,3,0,0,11,0,10,0,8,0,6,0,12,9,5,2] [] Required := by
  refine priced 16 [(1,p 0x21418b3662925cb41ca90628f34618830c2),(1,p 0x1b318b2e5a924c941c78c628b24318818c2)] ?_
  decide +kernel

theorem step26902 : Forces 17 181 12 [1,3,0,0,11,0,10,0,8,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step49235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49236⟩, step49237⟩, True.intro⟩, step49238⟩, True.intro⟩, step49239⟩, True.intro⟩, step49240⟩, True.intro⟩, step49241⟩, step49242⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49243 : Forces 17 181 13 [1,3,0,0,0,11,10,0,8,0,6,0,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41c520c4cf34618830c2),(4,p 0x861418b3662925cb41c520c44f34618830c2),(12,p 0x861398b3662925ca41c4a0c44f34518828c2),(8,p 0x85b318b325a9254941c420c3cb24418820c2),(4,p 0x36c98c597294922420e3491c318818c2),(2,p 0xd98c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step49244 : Forces 17 181 13 [1,3,12,0,0,11,10,0,8,0,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step68918 : Forces 17 181 14 [1,3,0,12,0,11,10,0,8,0,6,0,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step68919 : Forces 17 181 14 [1,3,13,12,0,11,10,0,8,0,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step68920 : Forces 17 181 14 [1,3,0,12,13,11,10,0,8,0,6,0,0,9,5,2] [] Required := by
  refine priced 10002 [(398,p 0x2185062ce9aa4992d0716830941442083c718838c2),(50,p 0x2185062cd98a4972d0714830941442083c718838c2),(149,p 0x10c283166cc524b96838a418420a34618830c2),(50,p 0x10c2831664c524b968389418420a34618830c2),(149,p 0x42c98c5992d49264a0e24418820c2)] ?_
  decide +kernel

theorem step68921 : Forces 17 181 14 [1,3,0,12,0,11,10,13,8,0,6,0,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step68922 : Forces 17 181 14 [1,3,0,12,0,11,10,0,8,13,6,0,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step105359 : Forces 17 181 16 [1,3,0,12,0,11,10,0,8,0,6,13,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step105360 : Forces 17 181 16 [1,3,15,12,0,11,10,0,8,0,6,13,0,9,5,2] [] Required := by
  refine collision 0 3 10 12 19 ?_
  decide +kernel

theorem step105361 : Forces 17 181 16 [1,3,0,12,15,11,10,0,8,0,6,13,0,9,5,2] [] Required := by
  refine priced 15 [(1,p 0x10a0d6106ace9aa4992d0714830941442083c718838c2)] ?_
  decide +kernel

theorem step105362 : Forces 17 181 16 [1,3,0,12,0,11,10,15,8,0,6,13,0,9,5,2] [] Required := by
  refine priced 10000 [(635,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(317,p 0x109ad6192d491a294824418820c2),(159,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step105363 : Forces 17 181 16 [1,3,0,12,0,11,10,0,8,15,6,13,0,9,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step105364 : Forces 17 181 16 [1,3,0,12,0,11,10,0,8,0,6,13,15,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step84873 : Forces 17 181 15 [1,3,0,12,0,11,10,0,8,0,6,13,0,9,5,2] [] Required := by
  refine splitGap ?_ step105359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105360⟩, True.intro⟩, step105361⟩, True.intro⟩, True.intro⟩, step105362⟩, True.intro⟩, step105363⟩, True.intro⟩, True.intro⟩, step105364⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68923 : Forces 17 181 14 [1,3,0,12,0,11,10,0,8,0,6,13,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step84873
  decide +kernel

theorem step68924 : Forces 17 181 14 [1,3,0,12,0,11,10,0,8,0,6,0,13,9,5,2] [] Required := by
  refine priced 714 [(4,p 0x10a0c5a13949325a0e2d062641483c718838c2),(12,p 0x10a0c59b3149325a0e290626394834618830c2),(24,p 0x10a0c59b31492e5a0e25062239482c518828c2),(11,p 0xd98c5992d492a4a0e21061e314824418820c2),(27,p 0x6cc62cb96a49325071e314824418820c2),(11,p 0x6cc62cb96a49325071e294824418820c2)] ?_
  decide +kernel

theorem step49245 : Forces 17 181 13 [1,3,0,12,0,11,10,0,8,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step68918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68919⟩, True.intro⟩, step68920⟩, True.intro⟩, True.intro⟩, step68921⟩, True.intro⟩, step68922⟩, True.intro⟩, step68923⟩, step68924⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49246 : Forces 17 181 13 [1,3,0,0,12,11,10,0,8,0,6,0,0,9,5,2] [] Required := by
  refine priced 10003 [(667,p 0x430a0c59b31492e5a0e250612828f34618830c2),(666,p 0xeb263165cb524990838b1c318818c2)] ?_
  decide +kernel

theorem step49247 : Forces 17 181 13 [1,3,0,0,0,11,10,12,8,0,6,0,0,9,5,2] [] Required := by
  refine priced 10004 [(48,p 0x430a0c59b314918a40b51c528c4d134618830c2),(480,p 0x430a0c59b314918a40b51c528c4cf34618830c2),(48,p 0x430a0c59b314916a40b51c528c4cf34618830c2),(95,p 0x10ba6b1664b52452903cb24418820c2),(240,p 0x10b6631664b52452903cb24418820c2),(96,p 0x85b318b2e5a923cb24418820c2),(168,p 0x6cc63052942c91c318818c2)] ?_
  decide +kernel

theorem step49248 : Forces 17 181 13 [1,3,0,0,0,11,10,0,8,12,6,0,0,9,5,2] [] Required := by
  refine priced 9996 [(444,p 0x430a0c5906286b1264b41c5a0c4d13c718838c2),(445,p 0x216cc62c631454941c420c3cb24418820c2),(222,p 0x6cc63042102c91c318818c2)] ?_
  decide +kernel

theorem step49249 : Forces 17 181 13 [1,3,0,0,0,11,10,0,8,0,6,12,0,9,5,2] [] Required := by
  refine priced 9999 [(577,p 0x42835841ab36629264b41c520c44f34618830c2),(192,p 0x42835841ab3662925cb41c4a0c44f34518828c2),(385,p 0xa52842102c91c318818c2)] ?_
  decide +kernel

theorem step49250 : Forces 17 181 13 [1,3,0,0,0,11,10,0,8,0,6,0,12,9,5,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step26903 : Forces 17 181 12 [1,3,0,0,0,11,10,0,8,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step49243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49244⟩, step49245⟩, step49246⟩, True.intro⟩, True.intro⟩, step49247⟩, True.intro⟩, step49248⟩, True.intro⟩, step49249⟩, step49250⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26904 : Forces 17 181 12 [1,3,0,0,0,0,10,11,8,0,6,0,0,9,5,2] [] Required := by
  refine priced 10000 [(256,p 0x861418b366292314816a3954cf34618830c2),(257,p 0x861398b3262922d4816a39344f2c518828c2),(256,p 0x861398b325a922d4814a39344f2c518828c2),(257,p 0x42d98c5992d4914a4113cb24418820c2),(256,p 0x6d9318b16a50f2c91c318818c2)] ?_
  decide +kernel

theorem step26905 : Forces 17 181 12 [1,3,0,0,0,0,10,0,8,11,6,0,0,9,5,2] [] Required := by
  refine priced 9997 [(320,p 0x861418b20c50e624c9883975513c718838c2),(46,p 0x861418b1ac50c624b96839344f34518828c2),(92,p 0x85d358b18c50c624b9483913cd2c518828c2),(412,p 0x42d98c58c628a92838f3cb24418820c2),(228,p 0x42c98c58c628992838f3cb24418820c2),(23,p 0x1b318c10840d2c91c318818c2)] ?_
  decide +kernel

theorem step26906 : Forces 17 181 12 [1,3,0,0,0,0,10,0,8,0,6,11,0,9,5,2] [] Required := by
  refine priced 10000 [(330,p 0x8506b083566cc524c9683954cf34618830c2),(439,p 0x8506b083566cc524b96839344f34518828c2),(330,p 0x2d4a10840f2c91c318818c2),(220,p 0x294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step26907 : Forces 17 181 12 [1,3,0,0,0,0,10,0,8,0,6,0,11,9,5,2] [] Required := by
  refine priced 10003 [(66,p 0x42831684e524c9683975533c718838c2),(214,p 0x4283166cc524b9683954cf34618830c2),(17,p 0x4283166cc524b96839544f34618830c2),(214,p 0x4283166cc524b96839344f2c518828c2),(148,p 0x3a6b165cb52499283913cb24418820c2),(231,p 0x3663165cb524992838f3cb24418820c2),(280,p 0x3663165cb524992838f3cb24318818c2),(230,p 0x3663165cb524990838f34b24318818c2)] ?_
  decide +kernel

theorem step10828 : Forces 17 181 11 [1,3,0,0,0,0,10,0,8,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step26899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26900⟩, step26901⟩, step26902⟩, step26903⟩, True.intro⟩, step26904⟩, True.intro⟩, step26905⟩, True.intro⟩, step26906⟩, step26907⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10829 : Forces 17 181 11 [1,3,0,0,0,0,0,10,8,0,6,0,0,9,5,2] [] Required := by
  refine priced 10000 [(54,p 0x10c283166cc52462905d54d134618830c2),(484,p 0x10c283166cc52462905d54cf34618830c2),(53,p 0x10c2831664c52462905d54cf34618830c2),(54,p 0x10c27b1664c5245a905d344d2c518828c2),(54,p 0x10b6631664b52452904d13cb24418820c2),(269,p 0x10b663165cb52452904cf34b24418820c2),(161,p 0x6cc630529444d2c91c318818c2)] ?_
  decide +kernel

theorem step10830 : Forces 17 181 11 [1,3,0,0,0,0,0,0,8,10,6,0,0,9,5,2] [] Required := by
  refine collision 9 11 13 16 16 ?_
  decide +kernel

theorem step10831 : Forces 17 181 11 [1,3,0,0,0,0,0,0,8,0,6,10,0,9,5,2] [] Required := by
  refine collision 10 12 13 16 16 ?_
  decide +kernel

theorem step10832 : Forces 17 181 11 [1,3,0,0,0,0,0,0,8,0,6,0,10,9,5,2] [] Required := by
  refine priced 16 [(1,p 0x85062cd98a4975d544f34618830c2),(1,p 0x6cc62cb96a4934cf34b24318818c2)] ?_
  decide +kernel

theorem step3772 : Forces 17 181 10 [1,3,0,0,0,0,0,0,0,8,6,0,0,0,5,2] [9] Required := by
  refine priced 282 [(4,p 0x86185062c6b146595d54cf34618830c2),(4,p 0x86185062c6b146575d544f34618830c2),(12,p 0x86184e62c6b1465755344f34518828c2),(8,p 0x8616cc62c63145d54d13cb24418820c2),(4,p 0x42db2631655144f3491c318818c2),(2,p 0x10b663184d13cd2c91c318818c2)] ?_
  decide +kernel

theorem step3773 : Forces 17 181 10 [1,3,9,0,0,0,0,0,0,8,6,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x75b318c2689e6962108)] ?_
  decide +kernel

theorem step3774 : Forces 17 181 10 [1,3,0,9,0,0,0,0,0,8,6,0,0,0,5,2] [] Required := by
  refine priced 10007 [(103,p 0x430c28316418a36caeba641483c718838c2),(355,p 0x430c28316398a32caeaa2414834618830c2),(28,p 0x430ba6b16318a32baa89e39482c518828c2),(112,p 0x430ba6b16318a32baa89e31482c518828c2),(28,p 0x430ba6b16318a2ebaa89e31482c518828c2),(233,p 0x430b66316318a2eaa689e314824418820c2),(103,p 0x430b66316318a2e9a279a294824418820c2),(93,p 0x430b26316318a2e9a279a294824418820c2),(19,p 0x42fb26316318a2e9a279a294824418820c2)] ?_
  decide +kernel

end Pure17L181
