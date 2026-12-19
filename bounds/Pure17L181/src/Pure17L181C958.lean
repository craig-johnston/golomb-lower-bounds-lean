import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step88154 : Forces 17 181 15 [1,3,0,0,0,12,8,0,9,0,10,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41c520c4cf34618830c2),(4,p 0x861418b3662925cb41c520c44f34618830c2),(12,p 0x861398b3662925ca41c4a0c44f34518828c2),(8,p 0x85b318b325a9254941c420c3cb24418820c2),(4,p 0x36c98c597294922420e3491c318818c2),(2,p 0xd98c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step88155 : Forces 17 181 15 [1,3,14,0,0,12,8,0,9,0,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc63052942108162108)] ?_
  decide +kernel

theorem step108961 : Forces 17 181 16 [1,3,0,14,0,12,8,0,9,0,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step108962 : Forces 17 181 16 [1,3,15,14,0,12,8,0,9,0,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a508420294a)] ?_
  decide +kernel

theorem step137375 : Forces 17 181 17 [1,3,0,14,15,12,8,0,9,0,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c96838a4184a0a34618830c2),(4,p 0x10c283166cc524b96838a418420a34618830c2),(12,p 0x10c273166cc524b948389418420a34518828c2),(8,p 0x85b318b325a9254941c420c24418820c2),(4,p 0x36c98c597294922420e1c318818c2),(2,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step137376 : Forces 17 181 17 [1,3,16,14,15,12,8,0,9,0,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step137377 : Forces 17 181 17 [1,3,0,14,15,12,8,16,9,0,10,0,0,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x430a0c59b314916a40b51c528c34618830c2),(222,p 0x10b6631664b524529024418820c2),(222,p 0x6d9318b2e52921c318818c2)] ?_
  decide +kernel

theorem step137378 : Forces 17 181 17 [1,3,0,14,15,12,8,0,9,16,10,0,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 35 ?_
  decide +kernel

theorem step161405 : Forces 17 181 18 [1,3,0,14,15,12,8,0,9,0,10,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step161406 : Forces 17 181 18 [1,3,17,14,15,12,8,0,9,0,10,16,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step161407 : Forces 17 181 18 [1,3,0,14,15,12,8,17,9,0,10,16,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step161408 : Forces 17 181 18 [1,3,0,14,15,12,8,0,9,17,10,16,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step161409 : Forces 17 181 18 [1,3,0,14,15,12,8,0,9,0,10,16,17,6,5,2] [] Required := by
  refine collision 3 7 10 14 49 ?_
  decide +kernel

theorem step137379 : Forces 17 181 17 [1,3,0,14,15,12,8,0,9,0,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step161405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161407⟩, True.intro⟩, step161408⟩, True.intro⟩, True.intro⟩, step161409⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137380 : Forces 17 181 17 [1,3,0,14,15,12,8,0,9,0,10,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step108963 : Forces 17 181 16 [1,3,0,14,15,12,8,0,9,0,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step137375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137377⟩, True.intro⟩, step137378⟩, True.intro⟩, step137379⟩, step137380⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108964 : Forces 17 181 16 [1,3,0,14,0,12,8,15,9,0,10,0,0,6,5,2] [] Required := by
  refine priced 10000 [(667,p 0x10c2731664c5245a9029472239482c518828c2),(666,p 0x85b318b325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step137381 : Forces 17 181 17 [1,3,0,14,0,12,8,0,9,15,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step137382 : Forces 17 181 17 [1,3,16,14,0,12,8,0,9,15,10,0,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 34 ?_
  decide +kernel

theorem step161410 : Forces 17 181 18 [1,3,0,14,16,12,8,0,9,15,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step161411 : Forces 17 181 18 [1,3,17,14,16,12,8,0,9,15,10,0,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 34 ?_
  decide +kernel

theorem step161412 : Forces 17 181 18 [1,3,0,14,16,12,8,17,9,15,10,0,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step161413 : Forces 17 181 18 [1,3,0,14,16,12,8,0,9,15,10,17,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 42 ?_
  decide +kernel

theorem step161414 : Forces 17 181 18 [1,3,0,14,16,12,8,0,9,15,10,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step137383 : Forces 17 181 17 [1,3,0,14,16,12,8,0,9,15,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step161410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161411⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161412⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161413⟩, step161414⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137384 : Forces 17 181 17 [1,3,0,14,0,12,8,16,9,15,10,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step161415 : Forces 17 181 18 [1,3,0,14,0,12,8,0,9,15,10,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step161416 : Forces 17 181 18 [1,3,17,14,0,12,8,0,9,15,10,16,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 34 ?_
  decide +kernel

theorem step173624 : Forces 17 181 19 [1,3,0,14,17,12,8,0,9,15,10,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step177143 : Forces 17 181 20 [1,3,18,14,17,12,8,0,9,15,10,16,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a),(4,p 0x2141ac20d58d6a8b96838a418420a),(12,p 0x2141ac1cd58d6a8b948389418420a),(8,p 0x426b5854941c420c),(4,p 0x35ad22420e),(2,p 0xd6b44210)] ?_
  decide +kernel

theorem step177144 : Forces 17 181 20 [1,3,18,14,17,12,8,19,9,15,10,16,0,6,5,2] [] Required := by
  refine collision 2 7 7 12 69 ?_
  decide +kernel

theorem step177145 : Forces 17 181 20 [1,3,18,14,17,12,8,0,9,15,10,16,19,6,5,2] [] Required := by
  refine collision 2 4 12 16 32 ?_
  decide +kernel

theorem step173625 : Forces 17 181 19 [1,3,18,14,17,12,8,0,9,15,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step177143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177144⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177145⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173626 : Forces 17 181 19 [1,3,0,14,17,12,8,18,9,15,10,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step173627 : Forces 17 181 19 [1,3,0,14,17,12,8,0,9,15,10,16,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step161417 : Forces 17 181 18 [1,3,0,14,17,12,8,0,9,15,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step173624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173625⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173626⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173627⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161418 : Forces 17 181 18 [1,3,0,14,0,12,8,17,9,15,10,16,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step161419 : Forces 17 181 18 [1,3,0,14,0,12,8,0,9,15,10,16,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e290626394834618830c2),(4,p 0x2e5a0e290622394834618830c2),(12,p 0x2e520e250622394834518828c2),(8,p 0x2a4a0e21061e294824418820c2),(4,p 0x44841c314a1c318818c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step137385 : Forces 17 181 17 [1,3,0,14,0,12,8,0,9,15,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step161415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161416⟩, True.intro⟩, step161417⟩, True.intro⟩, True.intro⟩, step161418⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161419⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137386 : Forces 17 181 17 [1,3,0,14,0,12,8,0,9,15,10,0,16,6,5,2] [] Required := by
  refine priced 9999 [(769,p 0x84f62c631431892e520e25062239482c518828c2),(385,p 0x1b318b264a0e21061e314824418820c2),(128,p 0xd98c59321071a294824418820c2)] ?_
  decide +kernel

theorem step108965 : Forces 17 181 16 [1,3,0,14,0,12,8,0,9,15,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step137381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137382⟩, True.intro⟩, step137383⟩, True.intro⟩, True.intro⟩, step137384⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137385⟩, step137386⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137387 : Forces 17 181 17 [1,3,0,14,0,12,8,0,9,0,10,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step137388 : Forces 17 181 17 [1,3,16,14,0,12,8,0,9,0,10,15,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step161420 : Forces 17 181 18 [1,3,0,14,16,12,8,0,9,0,10,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step161421 : Forces 17 181 18 [1,3,17,14,16,12,8,0,9,0,10,15,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step161422 : Forces 17 181 18 [1,3,0,14,16,12,8,17,9,0,10,15,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step161423 : Forces 17 181 18 [1,3,0,14,16,12,8,0,9,17,10,15,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 42 ?_
  decide +kernel

theorem step161424 : Forces 17 181 18 [1,3,0,14,16,12,8,0,9,0,10,15,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step137389 : Forces 17 181 17 [1,3,0,14,16,12,8,0,9,0,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step161420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161421⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161422⟩, True.intro⟩, step161423⟩, True.intro⟩, True.intro⟩, step161424⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137390 : Forces 17 181 17 [1,3,0,14,0,12,8,16,9,0,10,15,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step137391 : Forces 17 181 17 [1,3,0,14,0,12,8,0,9,16,10,15,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step137392 : Forces 17 181 17 [1,3,0,14,0,12,8,0,9,0,10,15,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step108966 : Forces 17 181 16 [1,3,0,14,0,12,8,0,9,0,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step137387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137388⟩, True.intro⟩, step137389⟩, True.intro⟩, True.intro⟩, step137390⟩, True.intro⟩, step137391⟩, True.intro⟩, True.intro⟩, step137392⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108967 : Forces 17 181 16 [1,3,0,14,0,12,8,0,9,0,10,0,15,6,5,2] [] Required := by
  refine priced 10002 [(667,p 0x10a0c59931492e5a0e25062239482c518828c2),(333,p 0xd98c5972d49264a0e21061e294824418820c2),(333,p 0x6cc62cb96a49321071e294824418820c2)] ?_
  decide +kernel

theorem step88156 : Forces 17 181 15 [1,3,0,14,0,12,8,0,9,0,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step108961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108962⟩, True.intro⟩, step108963⟩, True.intro⟩, True.intro⟩, step108964⟩, True.intro⟩, step108965⟩, True.intro⟩, step108966⟩, step108967⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108968 : Forces 17 181 16 [1,3,0,0,14,12,8,0,9,0,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290612828f34618830c2),(4,p 0x430a0c59b31492e5a0e290610828f34618830c2),(12,p 0x4309cc59b31492e520e250610828f34518828c2),(8,p 0x216cc62cc96a495250710830b24418820c2),(4,p 0xdb263165ca52489083891c318818c2),(2,p 0x366318294a1084091c318818c2)] ?_
  decide +kernel

theorem step108969 : Forces 17 181 16 [1,3,15,0,14,12,8,0,9,0,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a5084202108)] ?_
  decide +kernel

theorem step137393 : Forces 17 181 17 [1,3,0,15,14,12,8,0,9,0,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c96838a4184a0a34618830c2),(4,p 0x10c283166cc524b96838a418420a34618830c2),(12,p 0x10c273166cc524b948389418420a34518828c2),(8,p 0x85b318b325a9254941c420c24418820c2),(4,p 0x36c98c597294922420e1c318818c2),(2,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step137394 : Forces 17 181 17 [1,3,16,15,14,12,8,0,9,0,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step137395 : Forces 17 181 17 [1,3,0,15,14,12,8,16,9,0,10,0,0,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x430a0c59b314916a40b51c528c34618830c2),(222,p 0x10b6631664b524529024418820c2),(222,p 0x6d9318b2e52921c318818c2)] ?_
  decide +kernel

theorem step137396 : Forces 17 181 17 [1,3,0,15,14,12,8,0,9,16,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step137397 : Forces 17 181 17 [1,3,0,15,14,12,8,0,9,0,10,16,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step137398 : Forces 17 181 17 [1,3,0,15,14,12,8,0,9,0,10,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step108970 : Forces 17 181 16 [1,3,0,15,14,12,8,0,9,0,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step137393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137394⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137395⟩, True.intro⟩, step137396⟩, True.intro⟩, step137397⟩, step137398⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108971 : Forces 17 181 16 [1,3,0,0,14,12,8,15,9,0,10,0,0,6,5,2] [] Required := by
  refine priced 73 [(2,p 0x861418b3262922d4816a38f34518828c2),(2,p 0x861398b3262922d4816a38f34518828c2),(2,p 0x861398b3262922d4816a38f2c518828c2),(4,p 0x1d64c62cb94a48b1c318818c2),(1,p 0x1b318c14a5091c318818c2)] ?_
  decide +kernel

theorem step108972 : Forces 17 181 16 [1,3,0,0,14,12,8,0,9,15,10,0,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 34 ?_
  decide +kernel

theorem step137399 : Forces 17 181 17 [1,3,0,0,14,12,8,0,9,0,10,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(4,p 0x2141ac20d59b31492e5a0e290610828f34618830c2),(12,p 0x2141ac1cd59b31492e520e250610828f34518828c2),(8,p 0x84d6b0c96a495250710830b24418820c2),(4,p 0x6b5a5ca52489083891c318818c2),(2,p 0x6b5a294a1084091c318818c2)] ?_
  decide +kernel

theorem step137400 : Forces 17 181 17 [1,3,16,0,14,12,8,0,9,0,10,15,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step161425 : Forces 17 181 18 [1,3,0,16,14,12,8,0,9,0,10,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step161426 : Forces 17 181 18 [1,3,17,16,14,12,8,0,9,0,10,15,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step161427 : Forces 17 181 18 [1,3,0,16,14,12,8,17,9,0,10,15,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step161428 : Forces 17 181 18 [1,3,0,16,14,12,8,0,9,17,10,15,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 42 ?_
  decide +kernel

theorem step161429 : Forces 17 181 18 [1,3,0,16,14,12,8,0,9,0,10,15,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step137401 : Forces 17 181 17 [1,3,0,16,14,12,8,0,9,0,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step161425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161426⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161427⟩, True.intro⟩, step161428⟩, True.intro⟩, True.intro⟩, step161429⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137402 : Forces 17 181 17 [1,3,0,0,14,12,8,16,9,0,10,15,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step137403 : Forces 17 181 17 [1,3,0,0,14,12,8,0,9,16,10,15,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step137404 : Forces 17 181 17 [1,3,0,0,14,12,8,0,9,0,10,15,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290612828f34618830c2),(4,p 0x1b31492e5a0e290610828f34618830c2),(12,p 0x1b31492e520e250610828f34518828c2),(8,p 0xc96a495250710830b24418820c2),(4,p 0x5ca52489083891c318818c2),(2,p 0x294a1084091c318818c2)] ?_
  decide +kernel

theorem step108973 : Forces 17 181 16 [1,3,0,0,14,12,8,0,9,0,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step137399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137400⟩, step137401⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137402⟩, True.intro⟩, step137403⟩, True.intro⟩, True.intro⟩, step137404⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108974 : Forces 17 181 16 [1,3,0,0,14,12,8,0,9,0,10,0,15,6,5,2] [] Required := by
  refine collision 4 6 12 15 26 ?_
  decide +kernel

theorem step88157 : Forces 17 181 15 [1,3,0,0,14,12,8,0,9,0,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step108968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108969⟩, step108970⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108971⟩, True.intro⟩, step108972⟩, True.intro⟩, step108973⟩, step108974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88158 : Forces 17 181 15 [1,3,0,0,0,12,8,14,9,0,10,0,0,6,5,2] [] Required := by
  refine priced 10001 [(225,p 0x430a0c59b314916a40b51c528c4d134618830c2),(224,p 0x430a0c599314916a40b51c528c4cf34518828c2),(675,p 0x10ba631664b52452903cd24418820c2),(224,p 0x6d9318b2e52923491c318818c2),(113,p 0x6cc63052942c91c318818c2)] ?_
  decide +kernel

theorem step108975 : Forces 17 181 16 [1,3,0,0,0,12,8,0,9,14,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41c520c4cf34618830c2),(4,p 0x430a0c58d62863125cb41c520c44f34618830c2),(12,p 0x4309cc58d62863125ca41c4a0c44f34518828c2),(8,p 0x216cc62c631454941c420c3cb24418820c2),(4,p 0x6d9318b22420e3491c318818c2),(2,p 0x6cc63042102c91c318818c2)] ?_
  decide +kernel

theorem step108976 : Forces 17 181 16 [1,3,15,0,0,12,8,0,9,14,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x3663182108162108)] ?_
  decide +kernel

theorem step137405 : Forces 17 181 17 [1,3,0,15,0,12,8,0,9,14,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step137406 : Forces 17 181 17 [1,3,16,15,0,12,8,0,9,14,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step161430 : Forces 17 181 18 [1,3,0,15,16,12,8,0,9,14,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step161431 : Forces 17 181 18 [1,3,17,15,16,12,8,0,9,14,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step161432 : Forces 17 181 18 [1,3,0,15,16,12,8,17,9,14,10,0,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x10c28316418a1cc48c620630e3c718838c2),(3,p 0x216cc62c631424418820c2)] ?_
  decide +kernel

theorem step173628 : Forces 17 181 19 [1,3,0,15,16,12,8,0,9,14,10,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step173629 : Forces 17 181 19 [1,3,18,15,16,12,8,0,9,14,10,17,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 33 ?_
  decide +kernel

theorem step173630 : Forces 17 181 19 [1,3,0,15,16,12,8,18,9,14,10,17,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 27 ?_
  decide +kernel

theorem step173631 : Forces 17 181 19 [1,3,0,15,16,12,8,0,9,14,10,17,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step161433 : Forces 17 181 18 [1,3,0,15,16,12,8,0,9,14,10,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step173628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173629⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173630⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173631⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161434 : Forces 17 181 18 [1,3,0,15,16,12,8,0,9,14,10,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step137407 : Forces 17 181 17 [1,3,0,15,16,12,8,0,9,14,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step161430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161431⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161432⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161433⟩, step161434⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137408 : Forces 17 181 17 [1,3,0,15,0,12,8,16,9,14,10,0,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step161435 : Forces 17 181 18 [1,3,0,15,0,12,8,0,9,14,10,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step161436 : Forces 17 181 18 [1,3,17,15,0,12,8,0,9,14,10,16,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step173632 : Forces 17 181 19 [1,3,0,15,17,12,8,0,9,14,10,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step173633 : Forces 17 181 19 [1,3,18,15,17,12,8,0,9,14,10,16,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 33 ?_
  decide +kernel

theorem step173634 : Forces 17 181 19 [1,3,0,15,17,12,8,18,9,14,10,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step173635 : Forces 17 181 19 [1,3,0,15,17,12,8,0,9,14,10,16,18,6,5,2] [] Required := by
  refine collision 4 6 12 15 29 ?_
  decide +kernel

theorem step161437 : Forces 17 181 18 [1,3,0,15,17,12,8,0,9,14,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step173632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173633⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173634⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173635⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161438 : Forces 17 181 18 [1,3,0,15,0,12,8,17,9,14,10,16,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step161439 : Forces 17 181 18 [1,3,0,15,0,12,8,0,9,14,10,16,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step137409 : Forces 17 181 17 [1,3,0,15,0,12,8,0,9,14,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step161435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161436⟩, True.intro⟩, step161437⟩, True.intro⟩, True.intro⟩, step161438⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161439⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137410 : Forces 17 181 17 [1,3,0,15,0,12,8,0,9,14,10,0,16,6,5,2] [] Required := by
  refine priced 9999 [(769,p 0x84f62c631431892e520e25062239482c518828c2),(385,p 0x1b318b264a0e21061e314824418820c2),(128,p 0xd98c59321071a294824418820c2)] ?_
  decide +kernel

theorem step108977 : Forces 17 181 16 [1,3,0,15,0,12,8,0,9,14,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step137405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137406⟩, True.intro⟩, step137407⟩, True.intro⟩, True.intro⟩, step137408⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137409⟩, step137410⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137411 : Forces 17 181 17 [1,3,0,0,15,12,8,0,9,14,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290612828f34618830c2),(4,p 0x2185062c6b1431892e5a0e290610828f34618830c2),(12,p 0x2184e62c6b1431892e520e250610828f34518828c2),(8,p 0x85b318b18c515250710830b24418820c2),(4,p 0x1b64c62c89083891c318818c2),(2,p 0x1b318c1084091c318818c2)] ?_
  decide +kernel

theorem step137412 : Forces 17 181 17 [1,3,16,0,15,12,8,0,9,14,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step161440 : Forces 17 181 18 [1,3,0,16,15,12,8,0,9,14,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step161441 : Forces 17 181 18 [1,3,17,16,15,12,8,0,9,14,10,0,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 33 ?_
  decide +kernel

theorem step161442 : Forces 17 181 18 [1,3,0,16,15,12,8,17,9,14,10,0,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x10c28316418a1cc48c620630e3c718838c2),(3,p 0x216cc62c631424418820c2)] ?_
  decide +kernel

theorem step161443 : Forces 17 181 18 [1,3,0,16,15,12,8,0,9,14,10,17,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step161444 : Forces 17 181 18 [1,3,0,16,15,12,8,0,9,14,10,0,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step137413 : Forces 17 181 17 [1,3,0,16,15,12,8,0,9,14,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step161440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161442⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161443⟩, step161444⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137414 : Forces 17 181 17 [1,3,0,0,15,12,8,16,9,14,10,0,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step161445 : Forces 17 181 18 [1,3,0,0,15,12,8,0,9,14,10,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290612828f34618830c2),(4,p 0x8506b0835635aa2e5a0e290610828f34618830c2),(12,p 0x8506b0735635aa2e520e250610828f34518828c2),(8,p 0x109ad615250710830b24418820c2),(4,p 0xd6b489083891c318818c2),(2,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step161446 : Forces 17 181 18 [1,3,17,0,15,12,8,0,9,14,10,16,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step173636 : Forces 17 181 19 [1,3,0,17,15,12,8,0,9,14,10,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step173637 : Forces 17 181 19 [1,3,18,17,15,12,8,0,9,14,10,16,0,6,5,2] [] Required := by
  refine collision 2 4 4 7 35 ?_
  decide +kernel

theorem step173638 : Forces 17 181 19 [1,3,0,17,15,12,8,18,9,14,10,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step173639 : Forces 17 181 19 [1,3,0,17,15,12,8,0,9,14,10,16,18,6,5,2] [] Required := by
  refine collision 9 11 12 14 24 ?_
  decide +kernel

theorem step161447 : Forces 17 181 18 [1,3,0,17,15,12,8,0,9,14,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step173636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173638⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173639⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161448 : Forces 17 181 18 [1,3,0,0,15,12,8,17,9,14,10,16,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step161449 : Forces 17 181 18 [1,3,0,0,15,12,8,0,9,14,10,16,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step137415 : Forces 17 181 17 [1,3,0,0,15,12,8,0,9,14,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step161445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161446⟩, step161447⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161448⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161449⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137416 : Forces 17 181 17 [1,3,0,0,15,12,8,0,9,14,10,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step108978 : Forces 17 181 16 [1,3,0,0,15,12,8,0,9,14,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step137411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137412⟩, step137413⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137414⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137415⟩, step137416⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108979 : Forces 17 181 16 [1,3,0,0,0,12,8,15,9,14,10,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step137417 : Forces 17 181 17 [1,3,0,0,0,12,8,0,9,14,10,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41c520c4cf34618830c2),(4,p 0x10a0d6106ac6b545cb41c520c44f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c4a0c44f34518828c2),(8,p 0x426b5854941c420c3cb24418820c2),(4,p 0x35ad22420e3491c318818c2),(2,p 0xd6b442102c91c318818c2)] ?_
  decide +kernel

theorem step137418 : Forces 17 181 17 [1,3,16,0,0,12,8,0,9,14,10,15,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step161450 : Forces 17 181 18 [1,3,0,16,0,12,8,0,9,14,10,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step161451 : Forces 17 181 18 [1,3,17,16,0,12,8,0,9,14,10,15,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 33 ?_
  decide +kernel

theorem step161452 : Forces 17 181 18 [1,3,0,16,17,12,8,0,9,14,10,15,0,6,5,2] [] Required := by
  refine collision 3 5 8 11 33 ?_
  decide +kernel

theorem step161453 : Forces 17 181 18 [1,3,0,16,0,12,8,17,9,14,10,15,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step161454 : Forces 17 181 18 [1,3,0,16,0,12,8,0,9,14,10,15,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step137419 : Forces 17 181 17 [1,3,0,16,0,12,8,0,9,14,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step161450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161451⟩, True.intro⟩, step161452⟩, True.intro⟩, True.intro⟩, step161453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161454⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161455 : Forces 17 181 18 [1,3,0,0,16,12,8,0,9,14,10,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290612828f34618830c2),(4,p 0x8506b0835635aa2e5a0e290610828f34618830c2),(12,p 0x8506b0735635aa2e520e250610828f34518828c2),(8,p 0x109ad615250710830b24418820c2),(4,p 0xd6b489083891c318818c2),(2,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step161456 : Forces 17 181 18 [1,3,17,0,16,12,8,0,9,14,10,15,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step161457 : Forces 17 181 18 [1,3,0,17,16,12,8,0,9,14,10,15,0,6,5,2] [] Required := by
  refine collision 3 5 8 11 33 ?_
  decide +kernel

theorem step161458 : Forces 17 181 18 [1,3,0,0,16,12,8,17,9,14,10,15,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step161459 : Forces 17 181 18 [1,3,0,0,16,12,8,0,9,14,10,15,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step137420 : Forces 17 181 17 [1,3,0,0,16,12,8,0,9,14,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step161455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161456⟩, step161457⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161458⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161459⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137421 : Forces 17 181 17 [1,3,0,0,0,12,8,16,9,14,10,15,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step137422 : Forces 17 181 17 [1,3,0,0,0,12,8,0,9,14,10,15,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x64b41c520c4cf34618830c2),(4,p 0x5cb41c520c44f34618830c2),(12,p 0x5ca41c4a0c44f34518828c2),(8,p 0x54941c420c3cb24418820c2),(4,p 0x22420e3491c318818c2),(2,p 0x42102c91c318818c2)] ?_
  decide +kernel

theorem step108980 : Forces 17 181 16 [1,3,0,0,0,12,8,0,9,14,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step137417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137418⟩, step137419⟩, step137420⟩, True.intro⟩, True.intro⟩, step137421⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137422⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108981 : Forces 17 181 16 [1,3,0,0,0,12,8,0,9,14,10,0,15,6,5,2] [] Required := by
  refine priced 9996 [(123,p 0x10a0c590628731264b41c5a0c5533c718838c2),(247,p 0x10a0c58f6286b1264b41c5a0c4d134618830c2),(371,p 0x19318b26420e34b1c318818c2),(1358,p 0x19318b22420e3491c318818c2)] ?_
  decide +kernel

theorem step88159 : Forces 17 181 15 [1,3,0,0,0,12,8,0,9,14,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step108975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108976⟩, step108977⟩, step108978⟩, True.intro⟩, True.intro⟩, step108979⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108980⟩, step108981⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108982 : Forces 17 181 16 [1,3,0,0,0,12,8,0,9,0,10,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41c520c4cf34618830c2),(4,p 0x42835841ab3662925cb41c520c44f34618830c2),(12,p 0x42835839ab3662925ca41c4a0c44f34518828c2),(8,p 0x2135ac325a9254941c420c3cb24418820c2),(4,p 0x1ad697294922420e3491c318818c2),(2,p 0x1ad68a52842102c91c318818c2)] ?_
  decide +kernel

theorem step108983 : Forces 17 181 16 [1,3,15,0,0,12,8,0,9,0,10,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b452942108162108)] ?_
  decide +kernel

theorem step137423 : Forces 17 181 17 [1,3,0,15,0,12,8,0,9,0,10,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step137424 : Forces 17 181 17 [1,3,16,15,0,12,8,0,9,0,10,14,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step161460 : Forces 17 181 18 [1,3,0,15,16,12,8,0,9,0,10,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step161461 : Forces 17 181 18 [1,3,17,15,16,12,8,0,9,0,10,14,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step161462 : Forces 17 181 18 [1,3,0,15,16,12,8,17,9,0,10,14,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x10a0d60e6acc98a48b520528e2c518828c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step161463 : Forces 17 181 18 [1,3,0,15,16,12,8,0,9,17,10,14,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 36 ?_
  decide +kernel

theorem step161464 : Forces 17 181 18 [1,3,0,15,16,12,8,0,9,0,10,14,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step137425 : Forces 17 181 17 [1,3,0,15,16,12,8,0,9,0,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step161460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161461⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161462⟩, True.intro⟩, step161463⟩, True.intro⟩, True.intro⟩, step161464⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137426 : Forces 17 181 17 [1,3,0,15,0,12,8,16,9,0,10,14,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step161465 : Forces 17 181 18 [1,3,0,15,0,12,8,0,9,16,10,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step161466 : Forces 17 181 18 [1,3,17,15,0,12,8,0,9,16,10,14,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 35 ?_
  decide +kernel

theorem step173640 : Forces 17 181 19 [1,3,0,15,17,12,8,0,9,16,10,14,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step173641 : Forces 17 181 19 [1,3,18,15,17,12,8,0,9,16,10,14,0,6,5,2] [] Required := by
  refine collision 0 4 4 7 37 ?_
  decide +kernel

theorem step173642 : Forces 17 181 19 [1,3,0,15,17,12,8,18,9,16,10,14,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 26 ?_
  decide +kernel

theorem step173643 : Forces 17 181 19 [1,3,0,15,17,12,8,0,9,16,10,14,18,6,5,2] [] Required := by
  refine collision 4 6 12 15 29 ?_
  decide +kernel

theorem step161467 : Forces 17 181 18 [1,3,0,15,17,12,8,0,9,16,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step173640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173643⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161468 : Forces 17 181 18 [1,3,0,15,0,12,8,17,9,16,10,14,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step161469 : Forces 17 181 18 [1,3,0,15,0,12,8,0,9,16,10,14,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e290626394834618830c2),(4,p 0x2e5a0e290622394834618830c2),(12,p 0x2e520e250622394834518828c2),(8,p 0x2a4a0e21061e294824418820c2),(4,p 0x44841c314a1c318818c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step137427 : Forces 17 181 17 [1,3,0,15,0,12,8,0,9,16,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step161465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161466⟩, True.intro⟩, step161467⟩, True.intro⟩, True.intro⟩, step161468⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161469⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137428 : Forces 17 181 17 [1,3,0,15,0,12,8,0,9,0,10,14,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step108984 : Forces 17 181 16 [1,3,0,15,0,12,8,0,9,0,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step137423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137424⟩, True.intro⟩, step137425⟩, True.intro⟩, True.intro⟩, step137426⟩, True.intro⟩, step137427⟩, True.intro⟩, True.intro⟩, step137428⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137429 : Forces 17 181 17 [1,3,0,0,15,12,8,0,9,0,10,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(4,p 0x2141ac20d59b31492e5a0e290610828f34618830c2),(12,p 0x2141ac1cd59b31492e520e250610828f34518828c2),(8,p 0x84d6b0c96a495250710830b24418820c2),(4,p 0x6b5a5ca52489083891c318818c2),(2,p 0x6b5a294a1084091c318818c2)] ?_
  decide +kernel

theorem step137430 : Forces 17 181 17 [1,3,16,0,15,12,8,0,9,0,10,14,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step161470 : Forces 17 181 18 [1,3,0,16,15,12,8,0,9,0,10,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step161471 : Forces 17 181 18 [1,3,17,16,15,12,8,0,9,0,10,14,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step161472 : Forces 17 181 18 [1,3,0,16,15,12,8,17,9,0,10,14,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x10a0d60e6acc98a48b520528e2c518828c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step161473 : Forces 17 181 18 [1,3,0,16,15,12,8,0,9,17,10,14,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 27 ?_
  decide +kernel

theorem step161474 : Forces 17 181 18 [1,3,0,16,15,12,8,0,9,0,10,14,17,6,5,2] [] Required := by
  refine collision 3 5 11 13 31 ?_
  decide +kernel

theorem step137431 : Forces 17 181 17 [1,3,0,16,15,12,8,0,9,0,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step161470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161471⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161472⟩, True.intro⟩, step161473⟩, True.intro⟩, True.intro⟩, step161474⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137432 : Forces 17 181 17 [1,3,0,0,15,12,8,16,9,0,10,14,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step137433 : Forces 17 181 17 [1,3,0,0,15,12,8,0,9,16,10,14,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 35 ?_
  decide +kernel

theorem step137434 : Forces 17 181 17 [1,3,0,0,15,12,8,0,9,0,10,14,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step108985 : Forces 17 181 16 [1,3,0,0,15,12,8,0,9,0,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step137429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137430⟩, step137431⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137432⟩, True.intro⟩, step137433⟩, True.intro⟩, True.intro⟩, step137434⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108986 : Forces 17 181 16 [1,3,0,0,0,12,8,15,9,0,10,14,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step108987 : Forces 17 181 16 [1,3,0,0,0,12,8,0,9,15,10,14,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step108988 : Forces 17 181 16 [1,3,0,0,0,12,8,0,9,0,10,14,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x36629264b41c520c4cf34618830c2),(4,p 0x3662925cb41c520c44f34618830c2),(12,p 0x3662925ca41c4a0c44f34518828c2),(8,p 0x325a9254941c420c3cb24418820c2),(4,p 0x17294922420e3491c318818c2),(2,p 0xa52842102c91c318818c2)] ?_
  decide +kernel

theorem step88160 : Forces 17 181 15 [1,3,0,0,0,12,8,0,9,0,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step108982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108983⟩, step108984⟩, step108985⟩, True.intro⟩, True.intro⟩, step108986⟩, True.intro⟩, step108987⟩, True.intro⟩, True.intro⟩, step108988⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88161 : Forces 17 181 15 [1,3,0,0,0,12,8,0,9,0,10,0,14,6,5,2] [] Required := by
  refine collision 5 7 12 14 20 ?_
  decide +kernel

theorem step71398 : Forces 17 181 14 [1,3,0,0,0,12,8,0,9,0,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step88154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88155⟩, step88156⟩, step88157⟩, True.intro⟩, True.intro⟩, step88158⟩, True.intro⟩, step88159⟩, True.intro⟩, step88160⟩, step88161⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52671 : Forces 17 181 13 [1,3,0,0,0,12,8,0,9,0,10,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71398
  decide +kernel

theorem step52672 : Forces 17 181 13 [1,3,0,0,0,0,8,12,9,0,10,0,0,6,5,2] [] Required := by
  refine priced 9999 [(952,p 0x861398b3262922d4816a39344f2c518828c2),(477,p 0x1b318c14a50d2c91c318818c2)] ?_
  decide +kernel

theorem step88162 : Forces 17 181 15 [1,3,0,0,0,0,8,0,9,12,10,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c9683954cf34618830c2),(4,p 0x861418b1ac50c624b96839544f34618830c2),(12,p 0x861398b1ac50c624b94839344f34518828c2),(8,p 0x42d98c58c628a9283913cb24418820c2),(4,p 0x1b64c62c890838f3491c318818c2),(2,p 0x1b318c10840d2c91c318818c2)] ?_
  decide +kernel

theorem step88163 : Forces 17 181 15 [1,3,14,0,0,0,8,0,9,12,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6084206962108)] ?_
  decide +kernel

theorem step108989 : Forces 17 181 16 [1,3,0,14,0,0,8,0,9,12,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41caa6394834618830c2),(4,p 0x430a0c58d62863125cb41caa2394834618830c2),(12,p 0x4309cc58d62863125ca41c9a2394834518828c2),(8,p 0x216cc62c631454941c89e294824418820c2),(4,p 0x36c98c59121071e314a1c318818c2),(2,p 0x36631821081a294a1c318818c2)] ?_
  decide +kernel

theorem step108990 : Forces 17 181 16 [1,3,15,14,0,0,8,0,9,12,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36631821081a294a)] ?_
  decide +kernel

theorem step137435 : Forces 17 181 17 [1,3,0,14,15,0,8,0,9,12,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step137436 : Forces 17 181 17 [1,3,16,14,15,0,8,0,9,12,10,0,0,6,5,2] [] Required := by
  refine priced 4 [(1,p 0x42c98c59325071e398a)] ?_
  decide +kernel

theorem step137437 : Forces 17 181 17 [1,3,0,14,15,16,8,0,9,12,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 11 31 ?_
  decide +kernel

theorem step137438 : Forces 17 181 17 [1,3,0,14,15,0,8,16,9,12,10,0,0,6,5,2] [] Required := by
  refine priced 10001 [(667,p 0x4309cc58c62863124c831439882c518828c2),(666,p 0x10b66316318a22398a24418820c2),(667,p 0xc630318c)] ?_
  decide +kernel

theorem step137439 : Forces 17 181 17 [1,3,0,14,15,0,8,0,9,12,10,16,0,6,5,2] [] Required := by
  refine priced 10000 [(333,p 0x42835839ab2e5a0e4c831439882c518828c2),(334,p 0x42835839ab2e520e4c731439882c518828c2),(666,p 0x109ad61525071e398a24418820c2)] ?_
  decide +kernel

theorem step137440 : Forces 17 181 17 [1,3,0,14,15,0,8,0,9,12,10,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step108991 : Forces 17 181 16 [1,3,0,14,15,0,8,0,9,12,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step137435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137436⟩, True.intro⟩, True.intro⟩, step137437⟩, True.intro⟩, step137438⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137439⟩, step137440⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137441 : Forces 17 181 17 [1,3,0,14,0,15,8,0,9,12,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step137442 : Forces 17 181 17 [1,3,16,14,0,15,8,0,9,12,10,0,0,6,5,2] [] Required := by
  refine priced 10000 [(1333,p 0x10b66316318a2a4a0e21061e2948),(667,p 0x42d98c59321071a2948)] ?_
  decide +kernel

theorem step137443 : Forces 17 181 17 [1,3,0,14,16,15,8,0,9,12,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 11 31 ?_
  decide +kernel

theorem step137444 : Forces 17 181 17 [1,3,0,14,0,15,8,16,9,12,10,0,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x430a0c58d628631231882239482c518828c2),(4,p 0x10b66316318a1e294824418820c2)] ?_
  decide +kernel

theorem step161475 : Forces 17 181 18 [1,3,0,14,0,15,8,0,9,12,10,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step161476 : Forces 17 181 18 [1,3,17,14,0,15,8,0,9,12,10,16,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 31 ?_
  decide +kernel

theorem step161477 : Forces 17 181 18 [1,3,0,14,17,15,8,0,9,12,10,16,0,6,5,2] [] Required := by
  refine collision 3 5 8 11 31 ?_
  decide +kernel

theorem step161478 : Forces 17 181 18 [1,3,0,14,0,15,8,17,9,12,10,16,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step161479 : Forces 17 181 18 [1,3,0,14,0,15,8,0,9,12,10,16,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step137445 : Forces 17 181 17 [1,3,0,14,0,15,8,0,9,12,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step161475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161476⟩, True.intro⟩, step161477⟩, True.intro⟩, True.intro⟩, step161478⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161479⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137446 : Forces 17 181 17 [1,3,0,14,0,15,8,0,9,12,10,0,16,6,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step108992 : Forces 17 181 16 [1,3,0,14,0,15,8,0,9,12,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step137441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137442⟩, True.intro⟩, step137443⟩, True.intro⟩, True.intro⟩, step137444⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137445⟩, step137446⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108993 : Forces 17 181 16 [1,3,0,14,0,0,8,15,9,12,10,0,0,6,5,2] [] Required := by
  refine priced 10000 [(667,p 0x861358b18c50c6249a239482c518828c2),(666,p 0x42e98c58c62889e314824418820c2)] ?_
  decide +kernel

theorem step108994 : Forces 17 181 16 [1,3,0,14,0,0,8,0,9,12,10,15,0,6,5,2] [] Required := by
  refine priced 10001 [(667,p 0x8506b073565cb41c99e39482c518828c2),(666,p 0x426b5854941c79e294824418820c2),(1334,p 0x1a294a)] ?_
  decide +kernel

theorem step108995 : Forces 17 181 16 [1,3,0,14,0,0,8,0,9,12,10,0,15,6,5,2] [] Required := by
  refine collision 8 10 12 14 21 ?_
  decide +kernel

theorem step88164 : Forces 17 181 15 [1,3,0,14,0,0,8,0,9,12,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step108989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108990⟩, True.intro⟩, step108991⟩, step108992⟩, True.intro⟩, step108993⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108994⟩, step108995⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108996 : Forces 17 181 16 [1,3,0,0,14,0,8,0,9,12,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step108997 : Forces 17 181 16 [1,3,15,0,14,0,8,0,9,12,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step137447 : Forces 17 181 17 [1,3,0,15,14,0,8,0,9,12,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step137448 : Forces 17 181 17 [1,3,16,15,14,0,8,0,9,12,10,0,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 31 ?_
  decide +kernel

theorem step161480 : Forces 17 181 18 [1,3,0,15,14,16,8,0,9,12,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step161481 : Forces 17 181 18 [1,3,17,15,14,16,8,0,9,12,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step161482 : Forces 17 181 18 [1,3,0,15,14,16,8,17,9,12,10,0,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 38 ?_
  decide +kernel

theorem step173644 : Forces 17 181 19 [1,3,0,15,14,16,8,0,9,12,10,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step173645 : Forces 17 181 19 [1,3,18,15,14,16,8,0,9,12,10,17,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 22 ?_
  decide +kernel

theorem step173646 : Forces 17 181 19 [1,3,0,15,14,16,8,18,9,12,10,17,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 27 ?_
  decide +kernel

theorem step173647 : Forces 17 181 19 [1,3,0,15,14,16,8,0,9,12,10,17,18,6,5,2] [] Required := by
  refine collision 8 11 12 16 31 ?_
  decide +kernel

theorem step161483 : Forces 17 181 18 [1,3,0,15,14,16,8,0,9,12,10,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step173644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173645⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173646⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173647⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161484 : Forces 17 181 18 [1,3,0,15,14,16,8,0,9,12,10,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step137449 : Forces 17 181 17 [1,3,0,15,14,16,8,0,9,12,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step161480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161481⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161482⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161483⟩, step161484⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137450 : Forces 17 181 17 [1,3,0,15,14,0,8,16,9,12,10,0,0,6,5,2] [] Required := by
  refine priced 10001 [(667,p 0x4309cc58c62863124c831439882c518828c2),(666,p 0x10b66316318a22398a24418820c2),(667,p 0xc630318c)] ?_
  decide +kernel

theorem step161485 : Forces 17 181 18 [1,3,0,15,14,0,8,0,9,12,10,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e549314398834618830c2),(4,p 0x8506b0835635aa2e5a0e548314398834618830c2),(12,p 0x8506b0735635aa2e520e4c8314398834518828c2),(8,p 0x109ad615250722398a24418820c2),(4,p 0x1ad69121071e318a1c318818c2),(2,p 0x1ad688420318c1c318818c2)] ?_
  decide +kernel

theorem step161486 : Forces 17 181 18 [1,3,17,15,14,0,8,0,9,12,10,16,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step161487 : Forces 17 181 18 [1,3,0,15,14,17,8,0,9,12,10,16,0,6,5,2] [] Required := by
  refine collision 4 6 8 11 31 ?_
  decide +kernel

theorem step161488 : Forces 17 181 18 [1,3,0,15,14,0,8,17,9,12,10,16,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step161489 : Forces 17 181 18 [1,3,0,15,14,0,8,0,9,12,10,16,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e549314398834618830c2),(4,p 0x2e5a0e548314398834618830c2),(12,p 0x2e520e4c8314398834518828c2),(8,p 0x15250722398a24418820c2),(4,p 0x1121071e318a1c318818c2),(2,p 0x8420318c1c318818c2)] ?_
  decide +kernel

theorem step137451 : Forces 17 181 17 [1,3,0,15,14,0,8,0,9,12,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step161485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161486⟩, True.intro⟩, True.intro⟩, step161487⟩, True.intro⟩, step161488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161489⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137452 : Forces 17 181 17 [1,3,0,15,14,0,8,0,9,12,10,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step108998 : Forces 17 181 16 [1,3,0,15,14,0,8,0,9,12,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step137447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137448⟩, True.intro⟩, True.intro⟩, step137449⟩, True.intro⟩, step137450⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137451⟩, step137452⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137453 : Forces 17 181 17 [1,3,0,0,14,15,8,0,9,12,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290612828f34618830c2),(4,p 0x2185062c6b1431892e5a0e290610828f34618830c2),(12,p 0x2184e62c6b1431892e520e250610828f34518828c2),(8,p 0x85b318b18c515250710830b24418820c2),(4,p 0x1b64c62c89083891c318818c2),(2,p 0x1b318c1084091c318818c2)] ?_
  decide +kernel

theorem step137454 : Forces 17 181 17 [1,3,16,0,14,15,8,0,9,12,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6084202108)] ?_
  decide +kernel

theorem step161490 : Forces 17 181 18 [1,3,0,16,14,15,8,0,9,12,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step161491 : Forces 17 181 18 [1,3,17,16,14,15,8,0,9,12,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step161492 : Forces 17 181 18 [1,3,0,16,14,15,8,17,9,12,10,0,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x10c28316418a1cc48c620630e3c718838c2),(3,p 0x216cc62c631424418820c2)] ?_
  decide +kernel

theorem step173648 : Forces 17 181 19 [1,3,0,16,14,15,8,0,9,12,10,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step173649 : Forces 17 181 19 [1,3,18,16,14,15,8,0,9,12,10,17,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 22 ?_
  decide +kernel

theorem step173650 : Forces 17 181 19 [1,3,0,16,14,15,8,18,9,12,10,17,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 27 ?_
  decide +kernel

theorem step173651 : Forces 17 181 19 [1,3,0,16,14,15,8,0,9,12,10,17,18,6,5,2] [] Required := by
  refine collision 8 11 12 16 31 ?_
  decide +kernel

theorem step161493 : Forces 17 181 18 [1,3,0,16,14,15,8,0,9,12,10,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step173648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173649⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173651⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161494 : Forces 17 181 18 [1,3,0,16,14,15,8,0,9,12,10,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step137455 : Forces 17 181 17 [1,3,0,16,14,15,8,0,9,12,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step161490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161492⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161493⟩, step161494⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137456 : Forces 17 181 17 [1,3,0,0,14,15,8,16,9,12,10,0,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 37 ?_
  decide +kernel

theorem step161495 : Forces 17 181 18 [1,3,0,0,14,15,8,0,9,12,10,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290612828f34618830c2),(4,p 0x8506b0835635aa2e5a0e290610828f34618830c2),(12,p 0x8506b0735635aa2e520e250610828f34518828c2),(8,p 0x109ad615250710830b24418820c2),(4,p 0xd6b489083891c318818c2),(2,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step161496 : Forces 17 181 18 [1,3,17,0,14,15,8,0,9,12,10,16,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step161497 : Forces 17 181 18 [1,3,0,17,14,15,8,0,9,12,10,16,0,6,5,2] [] Required := by
  refine collision 3 5 8 11 31 ?_
  decide +kernel

theorem step161498 : Forces 17 181 18 [1,3,0,0,14,15,8,17,9,12,10,16,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step161499 : Forces 17 181 18 [1,3,0,0,14,15,8,0,9,12,10,16,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step137457 : Forces 17 181 17 [1,3,0,0,14,15,8,0,9,12,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step161495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161496⟩, step161497⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161498⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161499⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137458 : Forces 17 181 17 [1,3,0,0,14,15,8,0,9,12,10,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step108999 : Forces 17 181 16 [1,3,0,0,14,15,8,0,9,12,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step137453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137454⟩, step137455⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137456⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137457⟩, step137458⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109000 : Forces 17 181 16 [1,3,0,0,14,0,8,15,9,12,10,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x861398b18c50c624990628f2c518828c2),(417,p 0x1f64c62c78c628b1c318818c2),(417,p 0x1b64c62c78c628b1c318818c2)] ?_
  decide +kernel

theorem step137459 : Forces 17 181 17 [1,3,0,0,14,0,8,0,9,12,10,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step137460 : Forces 17 181 17 [1,3,16,0,14,0,8,0,9,12,10,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step161500 : Forces 17 181 18 [1,3,0,16,14,0,8,0,9,12,10,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e549314398834618830c2),(4,p 0x8506b0835635aa2e5a0e548314398834618830c2),(12,p 0x8506b0735635aa2e520e4c8314398834518828c2),(8,p 0x109ad615250722398a24418820c2),(4,p 0x1ad69121071e318a1c318818c2),(2,p 0x1ad688420318c1c318818c2)] ?_
  decide +kernel

theorem step161501 : Forces 17 181 18 [1,3,17,16,14,0,8,0,9,12,10,15,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 37 ?_
  decide +kernel

theorem step161502 : Forces 17 181 18 [1,3,0,16,14,17,8,0,9,12,10,15,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step161503 : Forces 17 181 18 [1,3,0,16,14,0,8,17,9,12,10,15,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step161504 : Forces 17 181 18 [1,3,0,16,14,0,8,0,9,12,10,15,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step137461 : Forces 17 181 17 [1,3,0,16,14,0,8,0,9,12,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step161500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161501⟩, True.intro⟩, True.intro⟩, step161502⟩, True.intro⟩, step161503⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161504⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161505 : Forces 17 181 18 [1,3,0,0,14,16,8,0,9,12,10,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290612828f34618830c2),(4,p 0x8506b0835635aa2e5a0e290610828f34618830c2),(12,p 0x8506b0735635aa2e520e250610828f34518828c2),(8,p 0x109ad615250710830b24418820c2),(4,p 0xd6b489083891c318818c2),(2,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step161506 : Forces 17 181 18 [1,3,17,0,14,16,8,0,9,12,10,15,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step161507 : Forces 17 181 18 [1,3,0,17,14,16,8,0,9,12,10,15,0,6,5,2] [] Required := by
  refine collision 3 5 8 11 31 ?_
  decide +kernel

theorem step161508 : Forces 17 181 18 [1,3,0,0,14,16,8,17,9,12,10,15,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step161509 : Forces 17 181 18 [1,3,0,0,14,16,8,0,9,12,10,15,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step137462 : Forces 17 181 17 [1,3,0,0,14,16,8,0,9,12,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step161505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161506⟩, step161507⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161508⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161509⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137463 : Forces 17 181 17 [1,3,0,0,14,0,8,16,9,12,10,15,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step137464 : Forces 17 181 17 [1,3,0,0,14,0,8,0,9,12,10,15,16,6,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step109001 : Forces 17 181 16 [1,3,0,0,14,0,8,0,9,12,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step137459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137460⟩, step137461⟩, True.intro⟩, step137462⟩, True.intro⟩, step137463⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137464⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109002 : Forces 17 181 16 [1,3,0,0,14,0,8,0,9,12,10,0,15,6,5,2] [] Required := by
  refine collision 8 10 12 14 21 ?_
  decide +kernel

theorem step88165 : Forces 17 181 15 [1,3,0,0,14,0,8,0,9,12,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step108996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108997⟩, step108998⟩, True.intro⟩, step108999⟩, True.intro⟩, step109000⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109001⟩, step109002⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88166 : Forces 17 181 15 [1,3,0,0,0,14,8,0,9,12,10,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step88167 : Forces 17 181 15 [1,3,0,0,0,0,8,14,9,12,10,0,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step88168 : Forces 17 181 15 [1,3,0,0,0,0,8,0,9,12,10,14,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x2141ac20d58d6a8b96839344f2c518828c2),(666,p 0xd6b4990838f2c91c318818c2),(667,p 0x35ad10840f2c91c318818c2),(1333,p 0x6962108),(667,p 0x162108)] ?_
  decide +kernel

theorem step88169 : Forces 17 181 15 [1,3,0,0,0,0,8,0,9,12,10,0,14,6,5,2] [] Required := by
  refine priced 9999 [(256,p 0x21418b20c50d624c9683954cf2c518828c2),(513,p 0x6cc62ca92838f34b1c318818c2),(1795,p 0x64c62c890838f3491c318818c2),(257,p 0x318c10840d2c91c318818c2)] ?_
  decide +kernel

theorem step71399 : Forces 17 181 14 [1,3,0,0,0,0,8,0,9,12,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step88162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88163⟩, step88164⟩, step88165⟩, step88166⟩, True.intro⟩, step88167⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88168⟩, step88169⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52673 : Forces 17 181 13 [1,3,0,0,0,0,8,0,9,12,10,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71399
  decide +kernel

end Pure17L181
