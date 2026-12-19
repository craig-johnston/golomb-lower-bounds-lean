import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step88474 : Forces 17 181 15 [1,3,0,0,0,12,8,0,10,0,9,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41c520c4cf34618830c2),(4,p 0x861418b3662925cb41c520c44f34618830c2),(12,p 0x861398b3662925ca41c4a0c44f34518828c2),(8,p 0x85b318b325a9254941c420c3cb24418820c2),(4,p 0x36c98c597294922420e3491c318818c2),(2,p 0xd98c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step88475 : Forces 17 181 15 [1,3,14,0,0,12,8,0,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc63052942108162108)] ?_
  decide +kernel

theorem step109703 : Forces 17 181 16 [1,3,0,14,0,12,8,0,10,0,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step109704 : Forces 17 181 16 [1,3,15,14,0,12,8,0,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a508420294a)] ?_
  decide +kernel

theorem step138497 : Forces 17 181 17 [1,3,0,14,15,12,8,0,10,0,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c96838a4184a0a34618830c2),(4,p 0x10c283166cc524b96838a418420a34618830c2),(12,p 0x10c273166cc524b948389418420a34518828c2),(8,p 0x85b318b325a9254941c420c24418820c2),(4,p 0x36c98c597294922420e1c318818c2),(2,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step138498 : Forces 17 181 17 [1,3,16,14,15,12,8,0,10,0,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step138499 : Forces 17 181 17 [1,3,0,14,15,12,8,16,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x430a0c59b314916a40b51c528c34618830c2),(222,p 0x10b6631664b524529024418820c2),(222,p 0x6d9318b2e52921c318818c2)] ?_
  decide +kernel

theorem step138500 : Forces 17 181 17 [1,3,0,14,15,12,8,0,10,16,9,0,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 35 ?_
  decide +kernel

theorem step162365 : Forces 17 181 18 [1,3,0,14,15,12,8,0,10,0,9,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step162366 : Forces 17 181 18 [1,3,17,14,15,12,8,0,10,0,9,16,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step162367 : Forces 17 181 18 [1,3,0,14,15,12,8,17,10,0,9,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step162368 : Forces 17 181 18 [1,3,0,14,15,12,8,0,10,17,9,16,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 27 ?_
  decide +kernel

theorem step162369 : Forces 17 181 18 [1,3,0,14,15,12,8,0,10,0,9,16,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x6cc524c96838a4184a0a34618830c2),(4,p 0x6cc524b96838a418420a34618830c2),(12,p 0x6cc524b948389418420a34518828c2),(8,p 0x325a9254941c420c24418820c2),(4,p 0x17294922420e1c318818c2),(2,p 0xa52842101c318818c2)] ?_
  decide +kernel

theorem step138501 : Forces 17 181 17 [1,3,0,14,15,12,8,0,10,0,9,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step162365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162366⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162367⟩, True.intro⟩, step162368⟩, True.intro⟩, True.intro⟩, step162369⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138502 : Forces 17 181 17 [1,3,0,14,15,12,8,0,10,0,9,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step109705 : Forces 17 181 16 [1,3,0,14,15,12,8,0,10,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step138497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138498⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138499⟩, True.intro⟩, step138500⟩, True.intro⟩, step138501⟩, step138502⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138503 : Forces 17 181 17 [1,3,0,14,0,12,8,15,10,0,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a48c5205a8e294626394834618830c2),(4,p 0x2185062cd98a48b5205a8e294622394834618830c2),(12,p 0x10c273166cc5245a90294722394834518828c2),(8,p 0x85b318b325a9229481e294824418820c2),(4,p 0xdb263165ca524314a1c318818c2),(2,p 0xd98c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step138504 : Forces 17 181 17 [1,3,16,14,0,12,8,15,10,0,9,0,0,6,5,2] [] Required := by
  refine collision 1 4 6 9 33 ?_
  decide +kernel

theorem step138505 : Forces 17 181 17 [1,3,0,14,16,12,8,15,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x430a0c59b314916a40b51c528c34618830c2),(222,p 0x10b6631664b524529024418820c2),(222,p 0x6d9318b2e52921c318818c2)] ?_
  decide +kernel

theorem step138506 : Forces 17 181 17 [1,3,0,14,0,12,8,15,10,16,9,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step138507 : Forces 17 181 17 [1,3,0,14,0,12,8,15,10,0,9,16,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step138508 : Forces 17 181 17 [1,3,0,14,0,12,8,15,10,0,9,0,16,6,5,2] [] Required := by
  refine priced 9999 [(769,p 0x42831664b5245a9029472239482c518828c2),(513,p 0xd98c5972d491e294824418820c2)] ?_
  decide +kernel

theorem step109706 : Forces 17 181 16 [1,3,0,14,0,12,8,15,10,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step138503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138504⟩, True.intro⟩, step138505⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138506⟩, True.intro⟩, step138507⟩, step138508⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138509 : Forces 17 181 17 [1,3,0,14,0,12,8,0,10,15,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step138510 : Forces 17 181 17 [1,3,16,14,0,12,8,0,10,15,9,0,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 34 ?_
  decide +kernel

theorem step162370 : Forces 17 181 18 [1,3,0,14,16,12,8,0,10,15,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step162371 : Forces 17 181 18 [1,3,17,14,16,12,8,0,10,15,9,0,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 34 ?_
  decide +kernel

theorem step162372 : Forces 17 181 18 [1,3,0,14,16,12,8,17,10,15,9,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step173968 : Forces 17 181 19 [1,3,0,14,16,12,8,0,10,15,9,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step173969 : Forces 17 181 19 [1,3,18,14,16,12,8,0,10,15,9,17,0,6,5,2] [] Required := by
  refine collision 1 5 8 12 51 ?_
  decide +kernel

theorem step173970 : Forces 17 181 19 [1,3,0,14,16,12,8,18,10,15,9,17,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step173971 : Forces 17 181 19 [1,3,0,14,16,12,8,0,10,15,9,17,18,6,5,2] [] Required := by
  refine collision 9 11 12 14 24 ?_
  decide +kernel

theorem step162373 : Forces 17 181 18 [1,3,0,14,16,12,8,0,10,15,9,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step173968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173969⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173971⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162374 : Forces 17 181 18 [1,3,0,14,16,12,8,0,10,15,9,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step138511 : Forces 17 181 17 [1,3,0,14,16,12,8,0,10,15,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step162370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162371⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162372⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162373⟩, step162374⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138512 : Forces 17 181 17 [1,3,0,14,0,12,8,16,10,15,9,0,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step138513 : Forces 17 181 17 [1,3,0,14,0,12,8,0,10,15,9,16,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step138514 : Forces 17 181 17 [1,3,0,14,0,12,8,0,10,15,9,0,16,6,5,2] [] Required := by
  refine priced 9999 [(769,p 0x84f62c631431892e520e25062239482c518828c2),(385,p 0x1b318b264a0e21061e314824418820c2),(128,p 0xd98c59321071a294824418820c2)] ?_
  decide +kernel

theorem step109707 : Forces 17 181 16 [1,3,0,14,0,12,8,0,10,15,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step138509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138510⟩, True.intro⟩, step138511⟩, True.intro⟩, True.intro⟩, step138512⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138513⟩, step138514⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138515 : Forces 17 181 17 [1,3,0,14,0,12,8,0,10,0,9,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step138516 : Forces 17 181 17 [1,3,16,14,0,12,8,0,10,0,9,15,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step162375 : Forces 17 181 18 [1,3,0,14,16,12,8,0,10,0,9,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step162376 : Forces 17 181 18 [1,3,17,14,16,12,8,0,10,0,9,15,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step173972 : Forces 17 181 19 [1,3,0,14,16,12,8,17,10,0,9,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b314918a40b51c528c34618830c2),(4,p 0x2141ac20d59b314916a40b51c528c34618830c2),(12,p 0x10a0d60e6acd98a48b520528e34518828c2),(8,p 0x426b5864b524529024418820c2),(4,p 0x35ad2e52921c318818c2),(2,p 0xd6b452941c318818c2)] ?_
  decide +kernel

theorem step173973 : Forces 17 181 19 [1,3,18,14,16,12,8,17,10,0,9,15,0,6,5,2] [] Required := by
  refine collision 1 4 6 9 35 ?_
  decide +kernel

theorem step173974 : Forces 17 181 19 [1,3,0,14,16,12,8,17,10,18,9,15,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 42 ?_
  decide +kernel

theorem step173975 : Forces 17 181 19 [1,3,0,14,16,12,8,17,10,0,9,15,18,6,5,2] [] Required := by
  refine collision 10 12 12 14 24 ?_
  decide +kernel

theorem step162377 : Forces 17 181 18 [1,3,0,14,16,12,8,17,10,0,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step173972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173974⟩, True.intro⟩, True.intro⟩, step173975⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162378 : Forces 17 181 18 [1,3,0,14,16,12,8,0,10,17,9,15,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 36 ?_
  decide +kernel

theorem step162379 : Forces 17 181 18 [1,3,0,14,16,12,8,0,10,0,9,15,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step138517 : Forces 17 181 17 [1,3,0,14,16,12,8,0,10,0,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step162375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162377⟩, True.intro⟩, step162378⟩, True.intro⟩, True.intro⟩, step162379⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138518 : Forces 17 181 17 [1,3,0,14,0,12,8,16,10,0,9,15,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step162380 : Forces 17 181 18 [1,3,0,14,0,12,8,0,10,16,9,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step162381 : Forces 17 181 18 [1,3,17,14,0,12,8,0,10,16,9,15,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 35 ?_
  decide +kernel

theorem step173976 : Forces 17 181 19 [1,3,0,14,17,12,8,0,10,16,9,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step173977 : Forces 17 181 19 [1,3,18,14,17,12,8,0,10,16,9,15,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 35 ?_
  decide +kernel

theorem step173978 : Forces 17 181 19 [1,3,0,14,17,12,8,18,10,16,9,15,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step173979 : Forces 17 181 19 [1,3,0,14,17,12,8,0,10,16,9,15,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step162382 : Forces 17 181 18 [1,3,0,14,17,12,8,0,10,16,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step173976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173977⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173978⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173979⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162383 : Forces 17 181 18 [1,3,0,14,0,12,8,17,10,16,9,15,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step162384 : Forces 17 181 18 [1,3,0,14,0,12,8,0,10,16,9,15,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e290626394834618830c2),(4,p 0x2e5a0e290622394834618830c2),(12,p 0x2e520e250622394834518828c2),(8,p 0x2a4a0e21061e294824418820c2),(4,p 0x44841c314a1c318818c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step138519 : Forces 17 181 17 [1,3,0,14,0,12,8,0,10,16,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step162380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162381⟩, True.intro⟩, step162382⟩, True.intro⟩, True.intro⟩, step162383⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162384⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138520 : Forces 17 181 17 [1,3,0,14,0,12,8,0,10,0,9,15,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step109708 : Forces 17 181 16 [1,3,0,14,0,12,8,0,10,0,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step138515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138516⟩, True.intro⟩, step138517⟩, True.intro⟩, True.intro⟩, step138518⟩, True.intro⟩, step138519⟩, True.intro⟩, True.intro⟩, step138520⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109709 : Forces 17 181 16 [1,3,0,14,0,12,8,0,10,0,9,0,15,6,5,2] [] Required := by
  refine priced 10002 [(667,p 0x10a0c59931492e5a0e25062239482c518828c2),(333,p 0xd98c5972d49264a0e21061e294824418820c2),(333,p 0x6cc62cb96a49321071e294824418820c2)] ?_
  decide +kernel

theorem step88476 : Forces 17 181 15 [1,3,0,14,0,12,8,0,10,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step109703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109704⟩, True.intro⟩, step109705⟩, True.intro⟩, True.intro⟩, step109706⟩, True.intro⟩, step109707⟩, True.intro⟩, step109708⟩, step109709⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109710 : Forces 17 181 16 [1,3,0,0,14,12,8,0,10,0,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290612828f34618830c2),(4,p 0x430a0c59b31492e5a0e290610828f34618830c2),(12,p 0x4309cc59b31492e520e250610828f34518828c2),(8,p 0x216cc62cc96a495250710830b24418820c2),(4,p 0xdb263165ca52489083891c318818c2),(2,p 0x366318294a1084091c318818c2)] ?_
  decide +kernel

theorem step109711 : Forces 17 181 16 [1,3,15,0,14,12,8,0,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a5084202108)] ?_
  decide +kernel

theorem step138521 : Forces 17 181 17 [1,3,0,15,14,12,8,0,10,0,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c96838a4184a0a34618830c2),(4,p 0x10c283166cc524b96838a418420a34618830c2),(12,p 0x10c273166cc524b948389418420a34518828c2),(8,p 0x85b318b325a9254941c420c24418820c2),(4,p 0x36c98c597294922420e1c318818c2),(2,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step138522 : Forces 17 181 17 [1,3,16,15,14,12,8,0,10,0,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step138523 : Forces 17 181 17 [1,3,0,15,14,12,8,16,10,0,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step138524 : Forces 17 181 17 [1,3,0,15,14,12,8,0,10,16,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step162385 : Forces 17 181 18 [1,3,0,15,14,12,8,0,10,0,9,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step162386 : Forces 17 181 18 [1,3,17,15,14,12,8,0,10,0,9,16,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step162387 : Forces 17 181 18 [1,3,0,15,14,12,8,17,10,0,9,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step162388 : Forces 17 181 18 [1,3,0,15,14,12,8,0,10,17,9,16,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step162389 : Forces 17 181 18 [1,3,0,15,14,12,8,0,10,0,9,16,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x6cc524c96838a4184a0a34618830c2),(4,p 0x6cc524b96838a418420a34618830c2),(12,p 0x6cc524b948389418420a34518828c2),(8,p 0x325a9254941c420c24418820c2),(4,p 0x17294922420e1c318818c2),(2,p 0xa52842101c318818c2)] ?_
  decide +kernel

theorem step138525 : Forces 17 181 17 [1,3,0,15,14,12,8,0,10,0,9,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step162385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162386⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162387⟩, True.intro⟩, step162388⟩, True.intro⟩, True.intro⟩, step162389⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138526 : Forces 17 181 17 [1,3,0,15,14,12,8,0,10,0,9,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step109712 : Forces 17 181 16 [1,3,0,15,14,12,8,0,10,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step138521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138522⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138523⟩, True.intro⟩, step138524⟩, True.intro⟩, step138525⟩, step138526⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109713 : Forces 17 181 16 [1,3,0,0,14,12,8,15,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x10c283166cc5245a902d4714a31134618830c2),(666,p 0x1d64c62cb94a4891c318818c2)] ?_
  decide +kernel

theorem step109714 : Forces 17 181 16 [1,3,0,0,14,12,8,0,10,15,9,0,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 34 ?_
  decide +kernel

theorem step138527 : Forces 17 181 17 [1,3,0,0,14,12,8,0,10,0,9,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(4,p 0x2141ac20d59b31492e5a0e290610828f34618830c2),(12,p 0x2141ac1cd59b31492e520e250610828f34518828c2),(8,p 0x84d6b0c96a495250710830b24418820c2),(4,p 0x6b5a5ca52489083891c318818c2),(2,p 0x6b5a294a1084091c318818c2)] ?_
  decide +kernel

theorem step138528 : Forces 17 181 17 [1,3,16,0,14,12,8,0,10,0,9,15,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step162390 : Forces 17 181 18 [1,3,0,16,14,12,8,0,10,0,9,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step162391 : Forces 17 181 18 [1,3,17,16,14,12,8,0,10,0,9,15,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step162392 : Forces 17 181 18 [1,3,0,16,14,12,8,17,10,0,9,15,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141ac20d59b314918a40b51c528c3c618830c2)] ?_
  decide +kernel

theorem step162393 : Forces 17 181 18 [1,3,0,16,14,12,8,0,10,17,9,15,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step162394 : Forces 17 181 18 [1,3,0,16,14,12,8,0,10,0,9,15,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step138529 : Forces 17 181 17 [1,3,0,16,14,12,8,0,10,0,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step162390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162391⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162392⟩, True.intro⟩, step162393⟩, True.intro⟩, True.intro⟩, step162394⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138530 : Forces 17 181 17 [1,3,0,0,14,12,8,16,10,0,9,15,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step138531 : Forces 17 181 17 [1,3,0,0,14,12,8,0,10,16,9,15,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step138532 : Forces 17 181 17 [1,3,0,0,14,12,8,0,10,0,9,15,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290612828f34618830c2),(4,p 0x1b31492e5a0e290610828f34618830c2),(12,p 0x1b31492e520e250610828f34518828c2),(8,p 0xc96a495250710830b24418820c2),(4,p 0x5ca52489083891c318818c2),(2,p 0x294a1084091c318818c2)] ?_
  decide +kernel

theorem step109715 : Forces 17 181 16 [1,3,0,0,14,12,8,0,10,0,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step138527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138528⟩, step138529⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138530⟩, True.intro⟩, step138531⟩, True.intro⟩, True.intro⟩, step138532⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109716 : Forces 17 181 16 [1,3,0,0,14,12,8,0,10,0,9,0,15,6,5,2] [] Required := by
  refine collision 4 6 12 15 26 ?_
  decide +kernel

theorem step88477 : Forces 17 181 15 [1,3,0,0,14,12,8,0,10,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step109710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109711⟩, step109712⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109713⟩, True.intro⟩, step109714⟩, True.intro⟩, step109715⟩, step109716⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109717 : Forces 17 181 16 [1,3,0,0,0,12,8,14,10,0,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b314918a40b51c528c4cf34618830c2),(4,p 0x430a0c59b314916a40b51c528c44f34618830c2),(12,p 0x2184e62cd98a48b520528e44f34518828c2),(8,p 0x10b6631664b52452903cb24418820c2),(4,p 0x6d9318b2e52923491c318818c2),(2,p 0x6cc63052942c91c318818c2)] ?_
  decide +kernel

theorem step109718 : Forces 17 181 16 [1,3,15,0,0,12,8,14,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x366318294a162108)] ?_
  decide +kernel

theorem step138533 : Forces 17 181 17 [1,3,0,15,0,12,8,14,10,0,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a48c5205a8e294626394834618830c2),(4,p 0x2185062cd98a48b5205a8e294622394834618830c2),(12,p 0x10c273166cc5245a90294722394834518828c2),(8,p 0x85b318b325a9229481e294824418820c2),(4,p 0xdb263165ca524314a1c318818c2),(2,p 0xd98c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step138534 : Forces 17 181 17 [1,3,16,15,0,12,8,14,10,0,9,0,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 34 ?_
  decide +kernel

theorem step138535 : Forces 17 181 17 [1,3,0,15,16,12,8,14,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x430a0c59b314916a40b51c528c34618830c2),(222,p 0x10b6631664b524529024418820c2),(222,p 0x6d9318b2e52921c318818c2)] ?_
  decide +kernel

theorem step138536 : Forces 17 181 17 [1,3,0,15,0,12,8,14,10,16,9,0,0,6,5,2] [] Required := by
  refine priced 10001 [(667,p 0x2184e62c631431892239482c518828c2),(666,p 0x10b66316318a1e294824418820c2),(667,p 0xc630294a)] ?_
  decide +kernel

theorem step162395 : Forces 17 181 18 [1,3,0,15,0,12,8,14,10,0,9,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step162396 : Forces 17 181 18 [1,3,17,15,0,12,8,14,10,0,9,16,0,6,5,2] [] Required := by
  refine collision 2 4 6 9 32 ?_
  decide +kernel

theorem step162397 : Forces 17 181 18 [1,3,0,15,17,12,8,14,10,0,9,16,0,6,5,2] [] Required := by
  refine collision 3 5 6 9 32 ?_
  decide +kernel

theorem step162398 : Forces 17 181 18 [1,3,0,15,0,12,8,14,10,17,9,16,0,6,5,2] [] Required := by
  refine priced 10000 [(667,p 0x42835839ab2239482c518828c2),(666,p 0x2135ac1e314824418820c2)] ?_
  decide +kernel

theorem step162399 : Forces 17 181 18 [1,3,0,15,0,12,8,14,10,0,9,16,17,6,5,2] [] Required := by
  refine collision 5 9 11 15 44 ?_
  decide +kernel

theorem step138537 : Forces 17 181 17 [1,3,0,15,0,12,8,14,10,0,9,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step162395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162396⟩, True.intro⟩, step162397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162398⟩, True.intro⟩, True.intro⟩, step162399⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138538 : Forces 17 181 17 [1,3,0,15,0,12,8,14,10,0,9,0,16,6,5,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step109719 : Forces 17 181 16 [1,3,0,15,0,12,8,14,10,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step138533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138534⟩, True.intro⟩, step138535⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138536⟩, True.intro⟩, step138537⟩, step138538⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109720 : Forces 17 181 16 [1,3,0,0,15,12,8,14,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x10c283166cc5245a902d4714a31134618830c2),(666,p 0x1d64c62cb94a4891c318818c2)] ?_
  decide +kernel

theorem step109721 : Forces 17 181 16 [1,3,0,0,0,12,8,14,10,15,9,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step109722 : Forces 17 181 16 [1,3,0,0,0,12,8,14,10,0,9,15,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step109723 : Forces 17 181 16 [1,3,0,0,0,12,8,14,10,0,9,0,15,6,5,2] [] Required := by
  refine priced 10001 [(148,p 0x10a0c5a1314918a40b51c528c4cf34618830c2),(51,p 0x10a0c59b314916a40b51c528c44f34618830c2),(100,p 0x84f62cc98a48b5205a8e44f34518828c2),(244,p 0x84e62cc98a48b520528e44f34518828c2),(99,p 0x84e62cc98a48b520528e44f2c518828c2),(300,p 0x3a631664b52452903cd24418820c2),(191,p 0x19318b2e529234b24318818c2),(8,p 0x19318b2e529234b1c318818c2),(144,p 0x19318b2e52923491c318818c2),(78,p 0xc63052942c91c318818c2),(27,p 0x18c60a52859218c6)] ?_
  decide +kernel

theorem step88478 : Forces 17 181 15 [1,3,0,0,0,12,8,14,10,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step109717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109718⟩, step109719⟩, step109720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109721⟩, True.intro⟩, step109722⟩, step109723⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109724 : Forces 17 181 16 [1,3,0,0,0,12,8,0,10,14,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41c520c4cf34618830c2),(4,p 0x430a0c58d62863125cb41c520c44f34618830c2),(12,p 0x4309cc58d62863125ca41c4a0c44f34518828c2),(8,p 0x216cc62c631454941c420c3cb24418820c2),(4,p 0x6d9318b22420e3491c318818c2),(2,p 0x6cc63042102c91c318818c2)] ?_
  decide +kernel

theorem step109725 : Forces 17 181 16 [1,3,15,0,0,12,8,0,10,14,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x3663182108162108)] ?_
  decide +kernel

theorem step138539 : Forces 17 181 17 [1,3,0,15,0,12,8,0,10,14,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step138540 : Forces 17 181 17 [1,3,16,15,0,12,8,0,10,14,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step162400 : Forces 17 181 18 [1,3,0,15,16,12,8,0,10,14,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step162401 : Forces 17 181 18 [1,3,17,15,16,12,8,0,10,14,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step162402 : Forces 17 181 18 [1,3,0,15,16,12,8,17,10,14,9,0,0,6,5,2] [] Required := by
  refine priced 9996 [(370,p 0x10c28316418a1ac48c620630e3c718838c2),(741,p 0x216cc62c631424418820c2)] ?_
  decide +kernel

theorem step173980 : Forces 17 181 19 [1,3,0,15,16,12,8,0,10,14,9,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step173981 : Forces 17 181 19 [1,3,18,15,16,12,8,0,10,14,9,17,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 33 ?_
  decide +kernel

theorem step173982 : Forces 17 181 19 [1,3,0,15,16,12,8,18,10,14,9,17,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step173983 : Forces 17 181 19 [1,3,0,15,16,12,8,0,10,14,9,17,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step162403 : Forces 17 181 18 [1,3,0,15,16,12,8,0,10,14,9,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step173980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173981⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173983⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162404 : Forces 17 181 18 [1,3,0,15,16,12,8,0,10,14,9,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step138541 : Forces 17 181 17 [1,3,0,15,16,12,8,0,10,14,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step162400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162402⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162403⟩, step162404⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138542 : Forces 17 181 17 [1,3,0,15,0,12,8,16,10,14,9,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step162405 : Forces 17 181 18 [1,3,0,15,0,12,8,0,10,14,9,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step162406 : Forces 17 181 18 [1,3,17,15,0,12,8,0,10,14,9,16,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step173984 : Forces 17 181 19 [1,3,0,15,17,12,8,0,10,14,9,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step173985 : Forces 17 181 19 [1,3,18,15,17,12,8,0,10,14,9,16,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 33 ?_
  decide +kernel

theorem step177194 : Forces 17 181 20 [1,3,0,15,17,12,8,18,10,14,9,16,0,6,5,2] [19] Required := by
  refine priced 282 [(8,p 0x10a0d6106ac6b5434618830c2),(12,p 0x10a0d60e6ac6b5434518828c2),(8,p 0x426b5824418820c2),(6,p 0x6b5a1c318818c2)] ?_
  decide +kernel

theorem step177195 : Forces 17 181 20 [1,3,19,15,17,12,8,18,10,14,9,16,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 23 ?_
  decide +kernel

theorem step177196 : Forces 17 181 20 [1,3,0,15,17,12,8,18,10,14,9,16,19,6,5,2] [] Required := by
  refine collision 3 5 12 16 32 ?_
  decide +kernel

theorem step173986 : Forces 17 181 19 [1,3,0,15,17,12,8,18,10,14,9,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step177194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177196⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173987 : Forces 17 181 19 [1,3,0,15,17,12,8,0,10,14,9,16,18,6,5,2] [] Required := by
  refine collision 4 6 12 15 29 ?_
  decide +kernel

theorem step162407 : Forces 17 181 18 [1,3,0,15,17,12,8,0,10,14,9,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step173984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173985⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173987⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162408 : Forces 17 181 18 [1,3,0,15,0,12,8,17,10,14,9,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step162409 : Forces 17 181 18 [1,3,0,15,0,12,8,0,10,14,9,16,17,6,5,2] [] Required := by
  refine collision 9 11 12 14 23 ?_
  decide +kernel

theorem step138543 : Forces 17 181 17 [1,3,0,15,0,12,8,0,10,14,9,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step162405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162406⟩, True.intro⟩, step162407⟩, True.intro⟩, True.intro⟩, step162408⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162409⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138544 : Forces 17 181 17 [1,3,0,15,0,12,8,0,10,14,9,0,16,6,5,2] [] Required := by
  refine priced 9999 [(769,p 0x84f62c631431892e520e25062239482c518828c2),(385,p 0x1b318b264a0e21061e314824418820c2),(128,p 0xd98c59321071a294824418820c2)] ?_
  decide +kernel

theorem step109726 : Forces 17 181 16 [1,3,0,15,0,12,8,0,10,14,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step138539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138540⟩, True.intro⟩, step138541⟩, True.intro⟩, True.intro⟩, step138542⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138543⟩, step138544⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138545 : Forces 17 181 17 [1,3,0,0,15,12,8,0,10,14,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290612828f34618830c2),(4,p 0x2185062c6b1431892e5a0e290610828f34618830c2),(12,p 0x2184e62c6b1431892e520e250610828f34518828c2),(8,p 0x85b318b18c515250710830b24418820c2),(4,p 0x1b64c62c89083891c318818c2),(2,p 0x1b318c1084091c318818c2)] ?_
  decide +kernel

theorem step138546 : Forces 17 181 17 [1,3,16,0,15,12,8,0,10,14,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step162410 : Forces 17 181 18 [1,3,0,16,15,12,8,0,10,14,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step162411 : Forces 17 181 18 [1,3,17,16,15,12,8,0,10,14,9,0,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 33 ?_
  decide +kernel

theorem step162412 : Forces 17 181 18 [1,3,0,16,15,12,8,17,10,14,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 27 ?_
  decide +kernel

theorem step173988 : Forces 17 181 19 [1,3,0,16,15,12,8,0,10,14,9,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step177197 : Forces 17 181 20 [1,3,18,16,15,12,8,0,10,14,9,17,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a),(4,p 0x2141ac20d58d6a8b96838a418420a),(12,p 0x2141ac1cd58d6a8b948389418420a),(8,p 0x426b5854941c420c),(4,p 0x35ad22420e),(2,p 0xd6b44210)] ?_
  decide +kernel

theorem step177198 : Forces 17 181 20 [1,3,18,16,15,12,8,19,10,14,9,17,0,6,5,2] [] Required := by
  refine collision 2 7 7 12 69 ?_
  decide +kernel

theorem step177199 : Forces 17 181 20 [1,3,18,16,15,12,8,0,10,14,9,17,19,6,5,2] [] Required := by
  refine collision 2 5 11 16 49 ?_
  decide +kernel

theorem step173989 : Forces 17 181 19 [1,3,18,16,15,12,8,0,10,14,9,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step177197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177198⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177199⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173990 : Forces 17 181 19 [1,3,0,16,15,12,8,18,10,14,9,17,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step173991 : Forces 17 181 19 [1,3,0,16,15,12,8,0,10,14,9,17,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step162413 : Forces 17 181 18 [1,3,0,16,15,12,8,0,10,14,9,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step173988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173990⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173991⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162414 : Forces 17 181 18 [1,3,0,16,15,12,8,0,10,14,9,0,17,6,5,2] [] Required := by
  refine collision 9 11 12 14 23 ?_
  decide +kernel

theorem step138547 : Forces 17 181 17 [1,3,0,16,15,12,8,0,10,14,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step162410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162411⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162412⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162413⟩, step162414⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138548 : Forces 17 181 17 [1,3,0,0,15,12,8,16,10,14,9,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step162415 : Forces 17 181 18 [1,3,0,0,15,12,8,0,10,14,9,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290612828f34618830c2),(4,p 0x8506b0835635aa2e5a0e290610828f34618830c2),(12,p 0x8506b0735635aa2e520e250610828f34518828c2),(8,p 0x109ad615250710830b24418820c2),(4,p 0xd6b489083891c318818c2),(2,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step162416 : Forces 17 181 18 [1,3,17,0,15,12,8,0,10,14,9,16,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step173992 : Forces 17 181 19 [1,3,0,17,15,12,8,0,10,14,9,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step173993 : Forces 17 181 19 [1,3,18,17,15,12,8,0,10,14,9,16,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 39 ?_
  decide +kernel

theorem step173994 : Forces 17 181 19 [1,3,0,17,15,12,8,18,10,14,9,16,0,6,5,2] [] Required := by
  refine priced 17 [(1,p 0x2141ac20d5906a86b523c718838c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step173995 : Forces 17 181 19 [1,3,0,17,15,12,8,0,10,14,9,16,18,6,5,2] [] Required := by
  refine collision 8 10 12 14 24 ?_
  decide +kernel

theorem step162417 : Forces 17 181 18 [1,3,0,17,15,12,8,0,10,14,9,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step173992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173993⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173994⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173995⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162418 : Forces 17 181 18 [1,3,0,0,15,12,8,17,10,14,9,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step162419 : Forces 17 181 18 [1,3,0,0,15,12,8,0,10,14,9,16,17,6,5,2] [] Required := by
  refine collision 9 11 12 14 23 ?_
  decide +kernel

theorem step138549 : Forces 17 181 17 [1,3,0,0,15,12,8,0,10,14,9,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step162415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162416⟩, step162417⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162418⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162419⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138550 : Forces 17 181 17 [1,3,0,0,15,12,8,0,10,14,9,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step109727 : Forces 17 181 16 [1,3,0,0,15,12,8,0,10,14,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step138545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138546⟩, step138547⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138548⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138549⟩, step138550⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109728 : Forces 17 181 16 [1,3,0,0,0,12,8,15,10,14,9,0,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step109729 : Forces 17 181 16 [1,3,0,0,0,12,8,0,10,14,9,15,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step109730 : Forces 17 181 16 [1,3,0,0,0,12,8,0,10,14,9,0,15,6,5,2] [] Required := by
  refine priced 10006 [(220,p 0x10a0c590628831264c41c5a0c5533c718838c2),(110,p 0x109ec58c62863125ca41c4a0c44f2c418820c2),(769,p 0x19318b26420e34b1c318818c2),(1209,p 0x19318b22420e3491c318818c2)] ?_
  decide +kernel

theorem step88479 : Forces 17 181 15 [1,3,0,0,0,12,8,0,10,14,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step109724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109725⟩, step109726⟩, step109727⟩, True.intro⟩, True.intro⟩, step109728⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109729⟩, step109730⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109731 : Forces 17 181 16 [1,3,0,0,0,12,8,0,10,0,9,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41c520c4cf34618830c2),(4,p 0x42835841ab3662925cb41c520c44f34618830c2),(12,p 0x42835839ab3662925ca41c4a0c44f34518828c2),(8,p 0x2135ac325a9254941c420c3cb24418820c2),(4,p 0x1ad697294922420e3491c318818c2),(2,p 0x1ad68a52842102c91c318818c2)] ?_
  decide +kernel

theorem step109732 : Forces 17 181 16 [1,3,15,0,0,12,8,0,10,0,9,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b452942108162108)] ?_
  decide +kernel

theorem step138551 : Forces 17 181 17 [1,3,0,15,0,12,8,0,10,0,9,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step138552 : Forces 17 181 17 [1,3,16,15,0,12,8,0,10,0,9,14,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step162420 : Forces 17 181 18 [1,3,0,15,16,12,8,0,10,0,9,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step162421 : Forces 17 181 18 [1,3,17,15,16,12,8,0,10,0,9,14,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step173996 : Forces 17 181 19 [1,3,0,15,16,12,8,17,10,0,9,14,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b314918a40b51c528c34618830c2),(4,p 0x2141ac20d59b314916a40b51c528c34618830c2),(12,p 0x10a0d60e6acd98a48b520528e34518828c2),(8,p 0x426b5864b524529024418820c2),(4,p 0x35ad2e52921c318818c2),(2,p 0xd6b452941c318818c2)] ?_
  decide +kernel

theorem step173997 : Forces 17 181 19 [1,3,18,15,16,12,8,17,10,0,9,14,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 37 ?_
  decide +kernel

theorem step173998 : Forces 17 181 19 [1,3,0,15,16,12,8,17,10,18,9,14,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 27 ?_
  decide +kernel

theorem step173999 : Forces 17 181 19 [1,3,0,15,16,12,8,17,10,0,9,14,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step162422 : Forces 17 181 18 [1,3,0,15,16,12,8,17,10,0,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step173996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173998⟩, True.intro⟩, True.intro⟩, step173999⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162423 : Forces 17 181 18 [1,3,0,15,16,12,8,0,10,17,9,14,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 36 ?_
  decide +kernel

theorem step162424 : Forces 17 181 18 [1,3,0,15,16,12,8,0,10,0,9,14,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step138553 : Forces 17 181 17 [1,3,0,15,16,12,8,0,10,0,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step162420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162421⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162422⟩, True.intro⟩, step162423⟩, True.intro⟩, True.intro⟩, step162424⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162425 : Forces 17 181 18 [1,3,0,15,0,12,8,16,10,0,9,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step162426 : Forces 17 181 18 [1,3,17,15,0,12,8,16,10,0,9,14,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 36 ?_
  decide +kernel

theorem step174000 : Forces 17 181 19 [1,3,0,15,17,12,8,16,10,0,9,14,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b314918a40b51c528c34618830c2),(4,p 0x2141ac20d59b314916a40b51c528c34618830c2),(12,p 0x10a0d60e6acd98a48b520528e34518828c2),(8,p 0x426b5864b524529024418820c2),(4,p 0x35ad2e52921c318818c2),(2,p 0xd6b452941c318818c2)] ?_
  decide +kernel

theorem step174001 : Forces 17 181 19 [1,3,18,15,17,12,8,16,10,0,9,14,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 36 ?_
  decide +kernel

theorem step174002 : Forces 17 181 19 [1,3,0,15,17,12,8,16,10,18,9,14,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 37 ?_
  decide +kernel

theorem step174003 : Forces 17 181 19 [1,3,0,15,17,12,8,16,10,0,9,14,18,6,5,2] [] Required := by
  refine collision 4 6 12 15 29 ?_
  decide +kernel

theorem step162427 : Forces 17 181 18 [1,3,0,15,17,12,8,16,10,0,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step174000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174001⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174002⟩, True.intro⟩, True.intro⟩, step174003⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162428 : Forces 17 181 18 [1,3,0,15,0,12,8,16,10,17,9,14,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step162429 : Forces 17 181 18 [1,3,0,15,0,12,8,16,10,0,9,14,17,6,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step138554 : Forces 17 181 17 [1,3,0,15,0,12,8,16,10,0,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step162425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162426⟩, True.intro⟩, step162427⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162428⟩, True.intro⟩, True.intro⟩, step162429⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162430 : Forces 17 181 18 [1,3,0,15,0,12,8,0,10,16,9,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step162431 : Forces 17 181 18 [1,3,17,15,0,12,8,0,10,16,9,14,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 35 ?_
  decide +kernel

theorem step174004 : Forces 17 181 19 [1,3,0,15,17,12,8,0,10,16,9,14,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174005 : Forces 17 181 19 [1,3,18,15,17,12,8,0,10,16,9,14,0,6,5,2] [] Required := by
  refine collision 0 4 4 7 37 ?_
  decide +kernel

theorem step174006 : Forces 17 181 19 [1,3,0,15,17,12,8,18,10,16,9,14,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step174007 : Forces 17 181 19 [1,3,0,15,17,12,8,0,10,16,9,14,18,6,5,2] [] Required := by
  refine collision 4 6 12 15 29 ?_
  decide +kernel

theorem step162432 : Forces 17 181 18 [1,3,0,15,17,12,8,0,10,16,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step174004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174005⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174006⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174007⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162433 : Forces 17 181 18 [1,3,0,15,0,12,8,17,10,16,9,14,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step162434 : Forces 17 181 18 [1,3,0,15,0,12,8,0,10,16,9,14,17,6,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step138555 : Forces 17 181 17 [1,3,0,15,0,12,8,0,10,16,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step162430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162431⟩, True.intro⟩, step162432⟩, True.intro⟩, True.intro⟩, step162433⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162434⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138556 : Forces 17 181 17 [1,3,0,15,0,12,8,0,10,0,9,14,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step109733 : Forces 17 181 16 [1,3,0,15,0,12,8,0,10,0,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step138551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138552⟩, True.intro⟩, step138553⟩, True.intro⟩, True.intro⟩, step138554⟩, True.intro⟩, step138555⟩, True.intro⟩, True.intro⟩, step138556⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138557 : Forces 17 181 17 [1,3,0,0,15,12,8,0,10,0,9,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(4,p 0x2141ac20d59b31492e5a0e290610828f34618830c2),(12,p 0x2141ac1cd59b31492e520e250610828f34518828c2),(8,p 0x84d6b0c96a495250710830b24418820c2),(4,p 0x6b5a5ca52489083891c318818c2),(2,p 0x6b5a294a1084091c318818c2)] ?_
  decide +kernel

theorem step138558 : Forces 17 181 17 [1,3,16,0,15,12,8,0,10,0,9,14,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step162435 : Forces 17 181 18 [1,3,0,16,15,12,8,0,10,0,9,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step162436 : Forces 17 181 18 [1,3,17,16,15,12,8,0,10,0,9,14,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step162437 : Forces 17 181 18 [1,3,0,16,15,12,8,17,10,0,9,14,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 27 ?_
  decide +kernel

theorem step162438 : Forces 17 181 18 [1,3,0,16,15,12,8,0,10,17,9,14,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 27 ?_
  decide +kernel

theorem step162439 : Forces 17 181 18 [1,3,0,16,15,12,8,0,10,0,9,14,17,6,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step138559 : Forces 17 181 17 [1,3,0,16,15,12,8,0,10,0,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step162435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162436⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162437⟩, True.intro⟩, step162438⟩, True.intro⟩, True.intro⟩, step162439⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162440 : Forces 17 181 18 [1,3,0,0,15,12,8,16,10,0,9,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc52462902d4714a30f34618830c2),(4,p 0x8506b083566cc5245a902d4714a30f34618830c2),(12,p 0x42835839ab3662922d4814a38f34518828c2),(8,p 0x109ad6192d4914a40b24418820c2),(4,p 0xd6b4b94a4891c318818c2),(2,p 0x35ad14a5091c318818c2)] ?_
  decide +kernel

theorem step162441 : Forces 17 181 18 [1,3,17,0,15,12,8,16,10,0,9,14,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step174008 : Forces 17 181 19 [1,3,0,17,15,12,8,16,10,0,9,14,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b314918a40b51c528c34618830c2),(4,p 0x2141ac20d59b314916a40b51c528c34618830c2),(12,p 0x10a0d60e6acd98a48b520528e34518828c2),(8,p 0x426b5864b524529024418820c2),(4,p 0x35ad2e52921c318818c2),(2,p 0xd6b452941c318818c2)] ?_
  decide +kernel

theorem step174009 : Forces 17 181 19 [1,3,18,17,15,12,8,16,10,0,9,14,0,6,5,2] [] Required := by
  refine collision 2 4 4 7 35 ?_
  decide +kernel

theorem step174010 : Forces 17 181 19 [1,3,0,17,15,12,8,16,10,18,9,14,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 27 ?_
  decide +kernel

theorem step174011 : Forces 17 181 19 [1,3,0,17,15,12,8,16,10,0,9,14,18,6,5,2] [] Required := by
  refine collision 6 8 12 14 24 ?_
  decide +kernel

theorem step162442 : Forces 17 181 18 [1,3,0,17,15,12,8,16,10,0,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step174008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174009⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174010⟩, True.intro⟩, True.intro⟩, step174011⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162443 : Forces 17 181 18 [1,3,0,0,15,12,8,16,10,17,9,14,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step162444 : Forces 17 181 18 [1,3,0,0,15,12,8,16,10,0,9,14,17,6,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step138560 : Forces 17 181 17 [1,3,0,0,15,12,8,16,10,0,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step162440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162441⟩, step162442⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162443⟩, True.intro⟩, True.intro⟩, step162444⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138561 : Forces 17 181 17 [1,3,0,0,15,12,8,0,10,16,9,14,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 35 ?_
  decide +kernel

theorem step138562 : Forces 17 181 17 [1,3,0,0,15,12,8,0,10,0,9,14,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step109734 : Forces 17 181 16 [1,3,0,0,15,12,8,0,10,0,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step138557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138558⟩, step138559⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138560⟩, True.intro⟩, step138561⟩, True.intro⟩, True.intro⟩, step138562⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109735 : Forces 17 181 16 [1,3,0,0,0,12,8,15,10,0,9,14,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step138563 : Forces 17 181 17 [1,3,0,0,0,12,8,0,10,15,9,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41c520c4cf34618830c2),(4,p 0x10a0d6106ac6b545cb41c520c44f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c4a0c44f34518828c2),(8,p 0x426b5854941c420c3cb24418820c2),(4,p 0x35ad22420e3491c318818c2),(2,p 0xd6b442102c91c318818c2)] ?_
  decide +kernel

theorem step138564 : Forces 17 181 17 [1,3,16,0,0,12,8,0,10,15,9,14,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step162445 : Forces 17 181 18 [1,3,0,16,0,12,8,0,10,15,9,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step162446 : Forces 17 181 18 [1,3,17,16,0,12,8,0,10,15,9,14,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step174012 : Forces 17 181 19 [1,3,0,16,17,12,8,0,10,15,9,14,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174013 : Forces 17 181 19 [1,3,18,16,17,12,8,0,10,15,9,14,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 38 ?_
  decide +kernel

theorem step174014 : Forces 17 181 19 [1,3,0,16,17,12,8,18,10,15,9,14,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 38 ?_
  decide +kernel

theorem step174015 : Forces 17 181 19 [1,3,0,16,17,12,8,0,10,15,9,14,18,6,5,2] [] Required := by
  refine collision 4 6 12 15 29 ?_
  decide +kernel

theorem step162447 : Forces 17 181 18 [1,3,0,16,17,12,8,0,10,15,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step174012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174013⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174014⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174015⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162448 : Forces 17 181 18 [1,3,0,16,0,12,8,17,10,15,9,14,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step162449 : Forces 17 181 18 [1,3,0,16,0,12,8,0,10,15,9,14,17,6,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step138565 : Forces 17 181 17 [1,3,0,16,0,12,8,0,10,15,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step162445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162446⟩, True.intro⟩, step162447⟩, True.intro⟩, True.intro⟩, step162448⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162449⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162450 : Forces 17 181 18 [1,3,0,0,16,12,8,0,10,15,9,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290612828f34618830c2),(4,p 0x8506b0835635aa2e5a0e290610828f34618830c2),(12,p 0x8506b0735635aa2e520e250610828f34518828c2),(8,p 0x109ad615250710830b24418820c2),(4,p 0xd6b489083891c318818c2),(2,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step162451 : Forces 17 181 18 [1,3,17,0,16,12,8,0,10,15,9,14,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step174016 : Forces 17 181 19 [1,3,0,17,16,12,8,0,10,15,9,14,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174017 : Forces 17 181 19 [1,3,18,17,16,12,8,0,10,15,9,14,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 38 ?_
  decide +kernel

theorem step174018 : Forces 17 181 19 [1,3,0,17,16,12,8,18,10,15,9,14,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 38 ?_
  decide +kernel

theorem step174019 : Forces 17 181 19 [1,3,0,17,16,12,8,0,10,15,9,14,18,6,5,2] [] Required := by
  refine collision 9 11 12 14 24 ?_
  decide +kernel

theorem step162452 : Forces 17 181 18 [1,3,0,17,16,12,8,0,10,15,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step174016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174017⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174018⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174019⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162453 : Forces 17 181 18 [1,3,0,0,16,12,8,17,10,15,9,14,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step162454 : Forces 17 181 18 [1,3,0,0,16,12,8,0,10,15,9,14,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step138566 : Forces 17 181 17 [1,3,0,0,16,12,8,0,10,15,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step162450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162451⟩, step162452⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162454⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138567 : Forces 17 181 17 [1,3,0,0,0,12,8,16,10,15,9,14,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step138568 : Forces 17 181 17 [1,3,0,0,0,12,8,0,10,15,9,14,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x64b41c520c4cf34618830c2),(4,p 0x5cb41c520c44f34618830c2),(12,p 0x5ca41c4a0c44f34518828c2),(8,p 0x54941c420c3cb24418820c2),(4,p 0x22420e3491c318818c2),(2,p 0x42102c91c318818c2)] ?_
  decide +kernel

theorem step109736 : Forces 17 181 16 [1,3,0,0,0,12,8,0,10,15,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step138563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138564⟩, step138565⟩, step138566⟩, True.intro⟩, True.intro⟩, step138567⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138568⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109737 : Forces 17 181 16 [1,3,0,0,0,12,8,0,10,0,9,14,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x36629264b41c520c4cf34618830c2),(4,p 0x3662925cb41c520c44f34618830c2),(12,p 0x3662925ca41c4a0c44f34518828c2),(8,p 0x325a9254941c420c3cb24418820c2),(4,p 0x17294922420e3491c318818c2),(2,p 0xa52842102c91c318818c2)] ?_
  decide +kernel

theorem step88480 : Forces 17 181 15 [1,3,0,0,0,12,8,0,10,0,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step109731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109732⟩, step109733⟩, step109734⟩, True.intro⟩, True.intro⟩, step109735⟩, True.intro⟩, step109736⟩, True.intro⟩, True.intro⟩, step109737⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88481 : Forces 17 181 15 [1,3,0,0,0,12,8,0,10,0,9,0,14,6,5,2] [] Required := by
  refine collision 5 7 12 14 20 ?_
  decide +kernel

theorem step71438 : Forces 17 181 14 [1,3,0,0,0,12,8,0,10,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step88474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88475⟩, step88476⟩, step88477⟩, True.intro⟩, True.intro⟩, step88478⟩, True.intro⟩, step88479⟩, True.intro⟩, step88480⟩, step88481⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52779 : Forces 17 181 13 [1,3,0,0,0,12,8,0,10,0,9,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71438
  decide +kernel

theorem step52780 : Forces 17 181 13 [1,3,0,0,0,0,8,12,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 10003 [(15,p 0x861418b366292314816a3954d134518828c2),(261,p 0x861418b326292314816a3954d134518828c2),(14,p 0x861418b326292314816a39344f2c518828c2),(479,p 0x861398b3262922d4816a39344f2c518828c2),(174,p 0x42d98c5992d4914a4133cb24418820c2),(101,p 0x216cc62cb94a4913cb24418820c2),(44,p 0x6d9318b14a50f2c91c318818c2),(297,p 0x1b318c14a50d2c91c318818c2),(44,p 0x318c14a50d2c91c318818c2)] ?_
  decide +kernel

end Pure17L181
