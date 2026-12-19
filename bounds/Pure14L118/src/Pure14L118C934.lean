import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40611 : Forces 14 118 11 [1,7,0,0,9,6,0,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e610728f34518828c2),(2,p 0xdb6529255320e60e728d24418820c2),(2,p 0x1b294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step40612 : Forces 14 118 11 [1,7,10,0,9,6,0,0,4,0,0,3,2] [] Required := by
  refine priced 10003 [(114,p 0x6db354936a94730939478e41862083102),(113,p 0x6db354936a94730939478c41862083102),(114,p 0x6db35492ea94730939478c41862083102),(341,p 0x6db35492aa92730939478c41862083102),(1023,p 0x36a94a4933c73982108)] ?_
  decide +kernel

theorem step40613 : Forces 14 118 11 [1,7,0,10,9,6,0,0,4,0,0,3,2] [] Required := by
  refine priced 10002 [(455,p 0x6db354936a92730939441c834618830c2),(454,p 0x6db35492a992730839439c834518828c2),(455,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step78026 : Forces 14 118 12 [1,7,0,0,9,6,10,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step78027 : Forces 14 118 12 [1,7,11,0,9,6,10,0,4,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x36d9aa495290712830941478c41852082902),(834,p 0x36a94a4894202108)] ?_
  decide +kernel

theorem step78028 : Forces 14 118 12 [1,7,0,11,9,6,10,0,4,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x1b6cd524b9483894184a0a34518828c2),(1,p 0x1b6cd524a9283894184a0a34518828c2)] ?_
  decide +kernel

theorem step78029 : Forces 14 118 12 [1,7,0,0,9,6,10,11,4,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step78030 : Forces 14 118 12 [1,7,0,0,9,6,10,0,4,11,0,3,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step78031 : Forces 14 118 12 [1,7,0,0,9,6,10,0,4,0,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step40614 : Forces 14 118 11 [1,7,0,0,9,6,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step78026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78027⟩, step78028⟩, True.intro⟩, True.intro⟩, True.intro⟩, step78029⟩, True.intro⟩, step78030⟩, step78031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40615 : Forces 14 118 11 [1,7,0,0,9,6,0,10,4,0,0,3,2] [] Required := by
  refine priced 9997 [(127,p 0x6db35491aa41528e61272933c618830c2),(254,p 0x6db35491aa41528e612728f34618830c2),(317,p 0x6db35491aa41524e612728f34618830c2),(477,p 0x6ca52888e73091c318818c2),(63,p 0xd94a50f1ce61218c6)] ?_
  decide +kernel

theorem step40616 : Forces 14 118 11 [1,7,0,0,9,6,0,0,4,10,0,3,2] [] Required := by
  refine priced 10002 [(167,p 0x6cd5a86ad26d528e612728f34618830c2),(500,p 0x6cd5a86ad25d524e610728f34518828c2),(333,p 0x6cd5a86ad255524e60e728d2c418820c2),(333,p 0x739c18c6)] ?_
  decide +kernel

theorem step40617 : Forces 14 118 11 [1,7,0,0,9,6,0,0,4,0,10,3,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step21728 : Forces 14 118 10 [1,7,0,0,9,6,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40612⟩, step40613⟩, True.intro⟩, True.intro⟩, step40614⟩, step40615⟩, True.intro⟩, step40616⟩, step40617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40618 : Forces 14 118 11 [1,7,0,0,0,6,9,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step78032 : Forces 14 118 12 [1,7,10,0,0,6,9,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step126045 : Forces 14 118 13 [1,7,10,11,0,6,9,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step126046 : Forces 14 118 13 [1,7,10,11,12,6,9,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step126047 : Forces 14 118 13 [1,7,10,11,0,6,9,12,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step126048 : Forces 14 118 13 [1,7,10,11,0,6,9,0,4,12,0,3,2] [] Required := by
  refine priced 10001 [(556,p 0x1b356a1ab49529071483111ca40c51852882942),(555,p 0x6cd5a86ad254a41c4a0c3c72902946)] ?_
  decide +kernel

theorem step126049 : Forces 14 118 13 [1,7,10,11,0,6,9,0,4,0,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step78033 : Forces 14 118 12 [1,7,10,11,0,6,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step126045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126046⟩, True.intro⟩, True.intro⟩, step126047⟩, True.intro⟩, step126048⟩, step126049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78034 : Forces 14 118 12 [1,7,10,0,11,6,9,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step78035 : Forces 14 118 12 [1,7,10,0,0,6,9,11,4,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step78036 : Forces 14 118 12 [1,7,10,0,0,6,9,0,4,11,0,3,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step78037 : Forces 14 118 12 [1,7,10,0,0,6,9,0,4,0,11,3,2] [] Required := by
  refine priced 2 [(1,p 0xa94a4894206922106)] ?_
  decide +kernel

theorem step40619 : Forces 14 118 11 [1,7,10,0,0,6,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step78032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78033⟩, step78034⟩, True.intro⟩, True.intro⟩, step78035⟩, True.intro⟩, step78036⟩, step78037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78038 : Forces 14 118 12 [1,7,0,10,0,6,9,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step126050 : Forces 14 118 13 [1,7,11,10,0,6,9,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step126051 : Forces 14 118 13 [1,7,11,10,12,6,9,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step126052 : Forces 14 118 13 [1,7,11,10,0,6,9,12,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step126053 : Forces 14 118 13 [1,7,11,10,0,6,9,0,4,12,0,3,2] [] Required := by
  refine priced 10001 [(556,p 0x1b356a1ab49529071483111ca40c51852882942),(555,p 0x6cd5a86ad254a41c4a0c3c72902946)] ?_
  decide +kernel

theorem step126054 : Forces 14 118 13 [1,7,11,10,0,6,9,0,4,0,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step78039 : Forces 14 118 12 [1,7,11,10,0,6,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step126050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126051⟩, True.intro⟩, True.intro⟩, step126052⟩, True.intro⟩, step126053⟩, step126054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78040 : Forces 14 118 12 [1,7,0,10,11,6,9,0,4,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x1b6cd524b9483894184a0a34518828c2),(1,p 0x1b6cd524a9283894184a0a34518828c2)] ?_
  decide +kernel

theorem step78041 : Forces 14 118 12 [1,7,0,10,0,6,9,11,4,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step78042 : Forces 14 118 12 [1,7,0,10,0,6,9,0,4,11,0,3,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step126055 : Forces 14 118 13 [1,7,0,10,0,6,9,0,4,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step157357 : Forces 14 118 14 [1,7,12,10,0,6,9,0,4,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa49729071283111ca40c51852882942),(2,p 0x1b29492a4a0e21061e3148),(2,p 0x52944c841c314a)] ?_
  decide +kernel

theorem step157358 : Forces 14 118 14 [1,7,12,10,13,6,9,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step157359 : Forces 14 118 14 [1,7,12,10,0,6,9,13,4,0,11,3,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step157360 : Forces 14 118 14 [1,7,12,10,0,6,9,0,4,13,11,3,2] [] Required := by
  refine collision 1 4 9 13 29 ?_
  decide +kernel

theorem step126056 : Forces 14 118 13 [1,7,12,10,0,6,9,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step157357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157358⟩, True.intro⟩, True.intro⟩, step157359⟩, True.intro⟩, step157360⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157361 : Forces 14 118 14 [1,7,0,10,12,6,9,0,4,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step157362 : Forces 14 118 14 [1,7,13,10,12,6,9,0,4,0,11,3,2] [] Required := by
  refine priced 10 [(1,p 0x6cd524a928389418420a),(1,p 0xa5284a10)] ?_
  decide +kernel

theorem step157363 : Forces 14 118 14 [1,7,0,10,12,6,9,13,4,0,11,3,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step157364 : Forces 14 118 14 [1,7,0,10,12,6,9,0,4,13,11,3,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step126057 : Forces 14 118 13 [1,7,0,10,12,6,9,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step157361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157362⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157363⟩, True.intro⟩, step157364⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126058 : Forces 14 118 13 [1,7,0,10,0,6,9,12,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step126059 : Forces 14 118 13 [1,7,0,10,0,6,9,0,4,12,11,3,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step78043 : Forces 14 118 12 [1,7,0,10,0,6,9,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step126055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126056⟩, True.intro⟩, step126057⟩, True.intro⟩, True.intro⟩, step126058⟩, True.intro⟩, step126059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40620 : Forces 14 118 11 [1,7,0,10,0,6,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step78038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78039⟩, True.intro⟩, step78040⟩, True.intro⟩, True.intro⟩, step78041⟩, True.intro⟩, step78042⟩, step78043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78044 : Forces 14 118 12 [1,7,0,0,10,6,9,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step126060 : Forces 14 118 13 [1,7,11,0,10,6,9,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step126061 : Forces 14 118 13 [1,7,11,12,10,6,9,0,4,0,0,3,2] [] Required := by
  refine priced 10002 [(80,p 0x1b6cd524d9483894184a0a),(16,p 0x1b6cd524b9483894184a0a),(605,p 0x1b6cd524b948389418420a),(127,p 0xdb6629254941c4a0c),(159,p 0xdb25a924c941c4a0c),(32,p 0x6d52949264a0e),(255,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step126062 : Forces 14 118 13 [1,7,11,0,10,6,9,12,4,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step126063 : Forces 14 118 13 [1,7,11,0,10,6,9,0,4,12,0,3,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step126064 : Forces 14 118 13 [1,7,11,0,10,6,9,0,4,0,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step78045 : Forces 14 118 12 [1,7,11,0,10,6,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step126060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126061⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126062⟩, True.intro⟩, step126063⟩, step126064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78046 : Forces 14 118 12 [1,7,0,11,10,6,9,0,4,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x1b6cd524b9483894184a0a34518828c2),(1,p 0x1b6cd524a9283894184a0a34518828c2)] ?_
  decide +kernel

theorem step78047 : Forces 14 118 12 [1,7,0,0,10,6,9,11,4,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step78048 : Forces 14 118 12 [1,7,0,0,10,6,9,0,4,11,0,3,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step78049 : Forces 14 118 12 [1,7,0,0,10,6,9,0,4,0,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step40621 : Forces 14 118 11 [1,7,0,0,10,6,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step78044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78045⟩, step78046⟩, True.intro⟩, True.intro⟩, True.intro⟩, step78047⟩, True.intro⟩, step78048⟩, step78049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78050 : Forces 14 118 12 [1,7,0,0,0,6,9,10,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e44f34518828c2),(2,p 0x1b6ca52452903cd24418820c2),(2,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step78051 : Forces 14 118 12 [1,7,11,0,0,6,9,10,4,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step126065 : Forces 14 118 13 [1,7,0,11,0,6,9,10,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step126066 : Forces 14 118 13 [1,7,12,11,0,6,9,10,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step126067 : Forces 14 118 13 [1,7,0,11,12,6,9,10,4,0,0,3,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step126068 : Forces 14 118 13 [1,7,0,11,0,6,9,10,4,12,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step126069 : Forces 14 118 13 [1,7,0,11,0,6,9,10,4,0,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step78052 : Forces 14 118 12 [1,7,0,11,0,6,9,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step126065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126066⟩, True.intro⟩, step126067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126068⟩, step126069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78053 : Forces 14 118 12 [1,7,0,0,11,6,9,10,4,0,0,3,2] [] Required := by
  refine priced 9998 [(86,p 0x1b6cd5246a902d4714a3133c618830c2),(345,p 0x1b6cd5246a902d4714a30f34518828c2),(86,p 0x1b6cd5246a90294714a30f34518828c2),(86,p 0x6d5294914a40b24418818c2),(1035,p 0x36a94a48b24318818c2)] ?_
  decide +kernel

theorem step78054 : Forces 14 118 12 [1,7,0,0,0,6,9,10,4,11,0,3,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step78055 : Forces 14 118 12 [1,7,0,0,0,6,9,10,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step40622 : Forces 14 118 11 [1,7,0,0,0,6,9,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step78050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78051⟩, step78052⟩, step78053⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step78054⟩, step78055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40623 : Forces 14 118 11 [1,7,0,0,0,6,9,0,4,10,0,3,2] [] Required := by
  refine priced 10002 [(556,p 0x6cd5a86ad254a41c520c44f34518828c2),(555,p 0x6cd5a86ad254a41c4a0c3cd2c418820c2),(556,p 0x529418c6)] ?_
  decide +kernel

theorem step40624 : Forces 14 118 11 [1,7,0,0,0,6,9,0,4,0,10,3,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step21729 : Forces 14 118 10 [1,7,0,0,0,6,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40619⟩, step40620⟩, step40621⟩, True.intro⟩, True.intro⟩, step40622⟩, True.intro⟩, step40623⟩, step40624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40625 : Forces 14 118 11 [1,7,0,0,0,6,0,9,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step78056 : Forces 14 118 12 [1,7,10,0,0,6,0,9,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step126070 : Forces 14 118 13 [1,7,10,11,0,6,0,9,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step126071 : Forces 14 118 13 [1,7,10,11,12,6,0,9,4,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step126072 : Forces 14 118 13 [1,7,10,11,0,6,12,9,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step126073 : Forces 14 118 13 [1,7,10,11,0,6,0,9,4,12,0,3,2] [] Required := by
  refine priced 17 [(1,p 0x1b356a1ab48d5a0a9473131ca40c51862883142),(1,p 0xd98b51320e61a2948)] ?_
  decide +kernel

theorem step126074 : Forces 14 118 13 [1,7,10,11,0,6,0,9,4,0,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step78057 : Forces 14 118 12 [1,7,10,11,0,6,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step126070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126071⟩, True.intro⟩, step126072⟩, True.intro⟩, True.intro⟩, step126073⟩, step126074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78058 : Forces 14 118 12 [1,7,10,0,11,6,0,9,4,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step78059 : Forces 14 118 12 [1,7,10,0,0,6,11,9,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step78060 : Forces 14 118 12 [1,7,10,0,0,6,0,9,4,11,0,3,2] [] Required := by
  refine priced 33 [(2,p 0x366ad435691ab41528e62678c41862083102),(1,p 0xd9ab51320e61a58841842082102),(1,p 0x6ad64483986922106)] ?_
  decide +kernel

theorem step78061 : Forces 14 118 12 [1,7,10,0,0,6,0,9,4,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x52941ce7162108)] ?_
  decide +kernel

theorem step40626 : Forces 14 118 11 [1,7,10,0,0,6,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step78056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78057⟩, step78058⟩, True.intro⟩, step78059⟩, True.intro⟩, True.intro⟩, step78060⟩, step78061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78062 : Forces 14 118 12 [1,7,0,10,0,6,0,9,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step126075 : Forces 14 118 13 [1,7,11,10,0,6,0,9,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step126076 : Forces 14 118 13 [1,7,11,10,12,6,0,9,4,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step126077 : Forces 14 118 13 [1,7,11,10,0,6,12,9,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step126078 : Forces 14 118 13 [1,7,11,10,0,6,0,9,4,12,0,3,2] [] Required := by
  refine priced 17 [(1,p 0x1b356a1ab48d5a0a9473131ca40c51862883142),(1,p 0xd98b51320e61a2948)] ?_
  decide +kernel

theorem step172205 : Forces 14 118 15 [1,7,11,10,0,6,0,9,4,0,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step184505 : Forces 14 118 17 [1,7,11,10,14,6,0,9,4,0,12,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c8),(2,p 0x6ca52452904c839839ca),(2,p 0x294a2239cc)] ?_
  decide +kernel

theorem step184506 : Forces 14 118 17 [1,7,11,10,14,6,16,9,4,0,12,3,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step184507 : Forces 14 118 17 [1,7,11,10,14,6,0,9,4,16,12,3,2] [] Required := by
  refine collision 1 4 9 11 28 ?_
  decide +kernel

theorem step180114 : Forces 14 118 16 [1,7,11,10,14,6,0,9,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step184505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184506⟩, True.intro⟩, True.intro⟩, step184507⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172206 : Forces 14 118 15 [1,7,11,10,14,6,0,9,4,0,12,3,2] [] Required := by
  refine advance 10 12 ?_ step180114
  decide +kernel

theorem step172207 : Forces 14 118 15 [1,7,11,10,0,6,14,9,4,0,12,3,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step172208 : Forces 14 118 15 [1,7,11,10,0,6,0,9,4,14,12,3,2] [] Required := by
  refine collision 0 4 9 12 29 ?_
  decide +kernel

theorem step157365 : Forces 14 118 14 [1,7,11,10,0,6,0,9,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step172205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172206⟩, True.intro⟩, step172207⟩, True.intro⟩, True.intro⟩, step172208⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126079 : Forces 14 118 13 [1,7,11,10,0,6,0,9,4,0,12,3,2] [] Required := by
  refine advance 7 9 ?_ step157365
  decide +kernel

theorem step78063 : Forces 14 118 12 [1,7,11,10,0,6,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step126075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126076⟩, True.intro⟩, step126077⟩, True.intro⟩, True.intro⟩, step126078⟩, step126079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78064 : Forces 14 118 12 [1,7,0,10,11,6,0,9,4,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa48d520a92730939441c834618830c2),(1,p 0x16b58739c18c6)] ?_
  decide +kernel

theorem step126080 : Forces 14 118 13 [1,7,0,10,0,6,11,9,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step126081 : Forces 14 118 13 [1,7,12,10,0,6,11,9,4,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step126082 : Forces 14 118 13 [1,7,0,10,12,6,11,9,4,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x6db35491aa40c51c528c3c618830c2),(1,p 0xdaa529224318818c2),(1,p 0xdaa52921c318818c2)] ?_
  decide +kernel

theorem step126083 : Forces 14 118 13 [1,7,0,10,0,6,11,9,4,12,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step126084 : Forces 14 118 13 [1,7,0,10,0,6,11,9,4,0,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step78065 : Forces 14 118 12 [1,7,0,10,0,6,11,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step126080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126081⟩, True.intro⟩, step126082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126083⟩, step126084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78066 : Forces 14 118 12 [1,7,0,10,0,6,0,9,4,11,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab41528e622394834518828c2),(454,p 0x366ad4356916b41524e622394834518828c2),(455,p 0x739c18c6)] ?_
  decide +kernel

theorem step126085 : Forces 14 118 13 [1,7,0,10,0,6,0,9,4,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step180115 : Forces 14 118 16 [1,7,12,10,0,6,0,9,4,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step186268 : Forces 14 118 18 [1,7,12,10,15,6,0,9,4,0,11,3,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c8),(2,p 0x6ca52452904c839839ca),(2,p 0x294a2239cc)] ?_
  decide +kernel

theorem step186269 : Forces 14 118 18 [1,7,12,10,15,6,17,9,4,0,11,3,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step186270 : Forces 14 118 18 [1,7,12,10,15,6,0,9,4,17,11,3,2] [] Required := by
  refine collision 3 6 9 12 31 ?_
  decide +kernel

theorem step184508 : Forces 14 118 17 [1,7,12,10,15,6,0,9,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step186268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186269⟩, True.intro⟩, True.intro⟩, step186270⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180116 : Forces 14 118 16 [1,7,12,10,15,6,0,9,4,0,11,3,2] [] Required := by
  refine advance 10 13 ?_ step184508
  decide +kernel

theorem step180117 : Forces 14 118 16 [1,7,12,10,0,6,15,9,4,0,11,3,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step180118 : Forces 14 118 16 [1,7,12,10,0,6,0,9,4,15,11,3,2] [] Required := by
  refine collision 1 4 9 12 29 ?_
  decide +kernel

theorem step172209 : Forces 14 118 15 [1,7,12,10,0,6,0,9,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step180115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180116⟩, True.intro⟩, step180117⟩, True.intro⟩, True.intro⟩, step180118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157366 : Forces 14 118 14 [1,7,12,10,0,6,0,9,4,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step172209
  decide +kernel

theorem step126086 : Forces 14 118 13 [1,7,12,10,0,6,0,9,4,0,11,3,2] [] Required := by
  refine advance 7 9 ?_ step157366
  decide +kernel

theorem step126087 : Forces 14 118 13 [1,7,0,10,12,6,0,9,4,0,11,3,2] [] Required := by
  refine priced 9999 [(385,p 0xd9aa48d520a92730939439c834618830c2),(384,p 0xd9aa48d520a92730939439c834518828c2),(1539,p 0x739c18c6)] ?_
  decide +kernel

theorem step180119 : Forces 14 118 16 [1,7,0,10,0,6,12,9,4,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step180120 : Forces 14 118 16 [1,7,15,10,0,6,12,9,4,0,11,3,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step180121 : Forces 14 118 16 [1,7,0,10,15,6,12,9,4,0,11,3,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step180122 : Forces 14 118 16 [1,7,0,10,0,6,12,9,4,15,11,3,2] [] Required := by
  refine collision 5 9 9 13 31 ?_
  decide +kernel

theorem step172210 : Forces 14 118 15 [1,7,0,10,0,6,12,9,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step180119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180120⟩, True.intro⟩, step180121⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180122⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157367 : Forces 14 118 14 [1,7,0,10,0,6,12,9,4,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step172210
  decide +kernel

theorem step126088 : Forces 14 118 13 [1,7,0,10,0,6,12,9,4,0,11,3,2] [] Required := by
  refine advance 7 9 ?_ step157367
  decide +kernel

theorem step126089 : Forces 14 118 13 [1,7,0,10,0,6,0,9,4,12,11,3,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step78067 : Forces 14 118 12 [1,7,0,10,0,6,0,9,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step126085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126086⟩, True.intro⟩, step126087⟩, True.intro⟩, step126088⟩, True.intro⟩, True.intro⟩, step126089⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40627 : Forces 14 118 11 [1,7,0,10,0,6,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step78062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78063⟩, True.intro⟩, step78064⟩, True.intro⟩, step78065⟩, True.intro⟩, True.intro⟩, step78066⟩, step78067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40628 : Forces 14 118 11 [1,7,0,0,10,6,0,9,4,0,0,3,2] [] Required := by
  refine priced 9997 [(127,p 0x6db35491aa41528e61272933c618830c2),(254,p 0x6db35491aa41528e612728f34618830c2),(317,p 0x6db35491aa41524e612728f34618830c2),(477,p 0x6ca52888e73091c318818c2),(63,p 0xd94a50f1ce61218c6)] ?_
  decide +kernel

theorem step40629 : Forces 14 118 11 [1,7,0,0,0,6,10,9,4,0,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6db35491aa40a51c528c4d134518828c2),(416,p 0x1b6ca52452903cd24418820c2),(834,p 0xdaa529234b24318818c2)] ?_
  decide +kernel

theorem step40630 : Forces 14 118 11 [1,7,0,0,0,6,0,9,4,10,0,3,2] [] Required := by
  refine priced 41 [(1,p 0x6cd5a86ad235682a51cc4d134618830c2),(1,p 0x6cd5a86ad235682a51cc4cf34518828c2),(1,p 0x6cd5a86ad235682a51cc44f34518828c2),(1,p 0x1b316a2641cc34b24418820c2)] ?_
  decide +kernel

theorem step40631 : Forces 14 118 11 [1,7,0,0,0,6,0,9,4,0,10,3,2] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step21730 : Forces 14 118 10 [1,7,0,0,0,6,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40626⟩, step40627⟩, step40628⟩, True.intro⟩, step40629⟩, True.intro⟩, True.intro⟩, step40630⟩, step40631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21731 : Forces 14 118 10 [1,7,0,0,0,6,0,0,4,9,0,3,2] [] Required := by
  refine priced 9999 [(145,p 0xd9ab50d5a4caa51cc4cf34518828c2),(580,p 0xd9ab50d5a4baa49cc44f34518828c2),(289,p 0xd9ab50d5a4aaa49cc3cd2c418820c2),(145,p 0xe738529418c6)] ?_
  decide +kernel

theorem step40632 : Forces 14 118 11 [1,7,0,0,0,6,0,0,4,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step40633 : Forces 14 118 11 [1,7,10,0,0,6,0,0,4,0,9,3,2] [] Required := by
  refine priced 9999 [(588,p 0x366a9255324e61e68a41842082102),(1177,p 0xa94a4933c73986962106),(588,p 0xa94a4933c73986922106),(588,p 0x52944cf1ce61a2108),(588,p 0x52944cf1ce6162108)] ?_
  decide +kernel

theorem step78068 : Forces 14 118 12 [1,7,0,10,0,6,0,0,4,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step78069 : Forces 14 118 12 [1,7,11,10,0,6,0,0,4,0,9,3,2] [] Required := by
  refine priced 10004 [(313,p 0x1b35492a992730f1ca40c51852882942),(625,p 0x6cd524aa649cc3c62902946),(1562,p 0x14a5133c7398314a)] ?_
  decide +kernel

theorem step157368 : Forces 14 118 14 [1,7,0,10,11,6,0,0,4,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step157369 : Forces 14 118 14 [1,7,13,10,11,6,0,0,4,0,9,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step157370 : Forces 14 118 14 [1,7,0,10,11,6,13,0,4,0,9,3,2] [] Required := by
  refine priced 10000 [(741,p 0x6cd524a928389418420a34518828c2),(370,p 0x366a9254941c4a0c2c418820c2),(1482,p 0x4210)] ?_
  decide +kernel

theorem step157371 : Forces 14 118 14 [1,7,0,10,11,6,0,13,4,0,9,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step157372 : Forces 14 118 14 [1,7,0,10,11,6,0,0,4,13,9,3,2] [] Required := by
  refine collision 3 6 9 13 27 ?_
  decide +kernel

theorem step126090 : Forces 14 118 13 [1,7,0,10,11,6,0,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step157368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157369⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157370⟩, step157371⟩, True.intro⟩, step157372⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78070 : Forces 14 118 12 [1,7,0,10,11,6,0,0,4,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step126090
  decide +kernel

theorem step78071 : Forces 14 118 12 [1,7,0,10,0,6,11,0,4,0,9,3,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e25061e39482c418820c2),(2,p 0x10840529418c6)] ?_
  decide +kernel

theorem step78072 : Forces 14 118 12 [1,7,0,10,0,6,0,11,4,0,9,3,2] [] Required := by
  refine priced 10005 [(435,p 0x1b35491aa41524e622394834518828c2),(435,p 0x1b354916a41324e61e31482c418820c2),(2608,p 0xe738529418c6)] ?_
  decide +kernel

theorem step78073 : Forces 14 118 12 [1,7,0,10,0,6,0,0,4,11,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step40634 : Forces 14 118 11 [1,7,0,10,0,6,0,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step78068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78069⟩, True.intro⟩, step78070⟩, True.intro⟩, step78071⟩, step78072⟩, True.intro⟩, step78073⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78074 : Forces 14 118 12 [1,7,0,0,10,6,0,0,4,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step78075 : Forces 14 118 12 [1,7,11,0,10,6,0,0,4,0,9,3,2] [] Required := by
  refine priced 10002 [(370,p 0x1b354932a92730939478c41862083102),(371,p 0x1b35492a992730939478c41852082902),(1111,p 0xa94a4933c73982108)] ?_
  decide +kernel

theorem step78076 : Forces 14 118 12 [1,7,0,11,10,6,0,0,4,0,9,3,2] [] Required := by
  refine priced 10004 [(323,p 0x1b354936a92730939439c834618830c2),(161,p 0x1b35492a992730839439c834518828c2),(484,p 0x1b35492a992730739439c82c418820c2),(1129,p 0x44739c18c6)] ?_
  decide +kernel

theorem step78077 : Forces 14 118 12 [1,7,0,0,10,6,11,0,4,0,9,3,2] [] Required := by
  refine priced 9 [(1,p 0xd9aa495250712830d2c418820c2),(2,p 0x21081218c6)] ?_
  decide +kernel

theorem step78078 : Forces 14 118 12 [1,7,0,0,10,6,0,11,4,0,9,3,2] [] Required := by
  refine priced 10003 [(741,p 0x1b35491aa41524e612728f34518828c2),(370,p 0x294a1073891c318818c2),(1111,p 0x1ce71218c6),(371,p 0x1218c6)] ?_
  decide +kernel

theorem step78079 : Forces 14 118 12 [1,7,0,0,10,6,0,0,4,11,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e610728f34518828c2),(2,p 0x55320e60e728d24418820c2),(2,p 0x2688e73091c318818c2)] ?_
  decide +kernel

theorem step40635 : Forces 14 118 11 [1,7,0,0,10,6,0,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step78074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78075⟩, step78076⟩, True.intro⟩, True.intro⟩, step78077⟩, step78078⟩, True.intro⟩, step78079⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40636 : Forces 14 118 11 [1,7,0,0,0,6,10,0,4,0,9,3,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c3cd2c418820c2),(1,p 0x842069218c6),(1,p 0x842059218c6)] ?_
  decide +kernel

theorem step40637 : Forces 14 118 11 [1,7,0,0,0,6,0,10,4,0,9,3,2] [] Required := by
  refine collision 7 9 10 13 14 ?_
  decide +kernel

theorem step40638 : Forces 14 118 11 [1,7,0,0,0,6,0,0,4,10,9,3,2] [] Required := by
  refine collision 8 10 10 13 14 ?_
  decide +kernel

theorem step21732 : Forces 14 118 10 [1,7,0,0,0,6,0,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step40632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40633⟩, step40634⟩, step40635⟩, True.intro⟩, step40636⟩, step40637⟩, True.intro⟩, step40638⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11672 : Forces 14 118 9 [1,0,7,0,0,6,0,0,4,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa49cc44f1883162882),(2,p 0x1b6ca524aa641cc3cd1083122082),(2,p 0x1b294a2688e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step40639 : Forces 14 118 11 [1,8,7,0,0,6,0,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e62278c41852082902),(2,p 0xdb6529255320e61e68841842082102),(2,p 0x3652944d11ce61a2108)] ?_
  decide +kernel

theorem step40640 : Forces 14 118 11 [1,8,7,10,0,6,0,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492aa92730f18a40c51852882942),(834,p 0xdaa52924d31ce61a2948)] ?_
  decide +kernel

theorem step40641 : Forces 14 118 11 [1,8,7,0,10,6,0,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step40642 : Forces 14 118 11 [1,8,7,0,0,6,10,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step78080 : Forces 14 118 12 [1,8,7,0,0,6,0,10,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step126091 : Forces 14 118 13 [1,8,7,11,0,6,0,10,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step126092 : Forces 14 118 13 [1,8,7,11,12,6,0,10,4,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step126093 : Forces 14 118 13 [1,8,7,11,0,6,12,10,4,0,0,3,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step126094 : Forces 14 118 13 [1,8,7,11,0,6,0,10,4,12,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step126095 : Forces 14 118 13 [1,8,7,11,0,6,0,10,4,0,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step78081 : Forces 14 118 12 [1,8,7,11,0,6,0,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step126091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126092⟩, True.intro⟩, step126093⟩, True.intro⟩, True.intro⟩, step126094⟩, step126095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78082 : Forces 14 118 12 [1,8,7,0,11,6,0,10,4,0,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0x36d9aa48d520a94730939478c41862083102),(666,p 0xd94a5111ce6122106)] ?_
  decide +kernel

theorem step78083 : Forces 14 118 12 [1,8,7,0,0,6,11,10,4,0,0,3,2] [] Required := by
  refine priced 10001 [(667,p 0xdaa529229481e58841842082102),(2666,p 0x1b54a5246922106),(1334,p 0x152949162108)] ?_
  decide +kernel

theorem step78084 : Forces 14 118 12 [1,8,7,0,0,6,0,10,4,11,0,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step78085 : Forces 14 118 12 [1,8,7,0,0,6,0,10,4,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step40643 : Forces 14 118 11 [1,8,7,0,0,6,0,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step78080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78081⟩, step78082⟩, True.intro⟩, step78083⟩, True.intro⟩, True.intro⟩, step78084⟩, step78085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40644 : Forces 14 118 11 [1,8,7,0,0,6,0,0,4,10,0,3,2] [] Required := by
  refine priced 40 [(1,p 0x6cd5a86ad26d528e62678c41862083102),(1,p 0x6cd5a86ad25d528e62678c41862083102),(2,p 0x6cd5a86ad255324e61e68a41842082102)] ?_
  decide +kernel

theorem step40645 : Forces 14 118 11 [1,8,7,0,0,6,0,0,4,0,10,3,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step21733 : Forces 14 118 10 [1,8,7,0,0,6,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40640⟩, step40641⟩, True.intro⟩, step40642⟩, step40643⟩, True.intro⟩, step40644⟩, step40645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11673 : Forces 14 118 9 [1,8,7,0,0,6,0,0,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21733
  decide +kernel

theorem step11674 : Forces 14 118 9 [1,0,7,8,0,6,0,0,4,0,0,3,2] [] Required := by
  refine priced 100 [(2,p 0xdb66a926d528e62641481ca31a3082),(8,p 0xdb6629255324e61e314818a3122082),(1,p 0x6d5294926990730d14a4122082),(3,p 0x6d529492688e730d14a4122082)] ?_
  decide +kernel

theorem step11675 : Forces 14 118 9 [1,0,7,0,8,6,0,0,4,0,0,3,2] [] Required := by
  refine priced 9999 [(385,p 0xdb66a9265524e612728f1c831a3082),(384,p 0xdb66a9255524e612728d1883162882),(769,p 0x1b54a52499e39cc10840e1882)] ?_
  decide +kernel

theorem step21734 : Forces 14 118 10 [1,0,7,0,0,6,8,0,4,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f1883162882),(2,p 0xdb6529254941c420c3cd1083122082),(2,p 0x6ca528990838d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step78086 : Forces 14 118 12 [1,9,7,0,0,6,8,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step126096 : Forces 14 118 13 [1,9,7,11,0,6,8,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step126097 : Forces 14 118 13 [1,9,7,11,12,6,8,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step126098 : Forces 14 118 13 [1,9,7,11,0,6,8,12,4,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step126099 : Forces 14 118 13 [1,9,7,11,0,6,8,0,4,12,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step126100 : Forces 14 118 13 [1,9,7,11,0,6,8,0,4,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step78087 : Forces 14 118 12 [1,9,7,11,0,6,8,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step126096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126097⟩, True.intro⟩, True.intro⟩, step126098⟩, True.intro⟩, step126099⟩, step126100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78088 : Forces 14 118 12 [1,9,7,0,11,6,8,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step78089 : Forces 14 118 12 [1,9,7,0,0,6,8,11,4,0,0,3,2] [] Required := by
  refine priced 10001 [(667,p 0xdaa529229481e58841842082102),(2666,p 0x1b54a5246922106),(1334,p 0x152949162108)] ?_
  decide +kernel

theorem step78090 : Forces 14 118 12 [1,9,7,0,0,6,8,0,4,11,0,3,2] [] Required := by
  refine priced 21 [(1,p 0x366ad4356936520e29062678e41862083102),(1,p 0x366ad435692a4a0e25061e68a41842082102)] ?_
  decide +kernel

theorem step78091 : Forces 14 118 12 [1,9,7,0,0,6,8,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step40646 : Forces 14 118 11 [1,9,7,0,0,6,8,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step78086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78087⟩, step78088⟩, True.intro⟩, True.intro⟩, step78089⟩, True.intro⟩, step78090⟩, step78091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21735 : Forces 14 118 10 [1,9,7,0,0,6,8,0,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step40646
  decide +kernel

theorem step21736 : Forces 14 118 10 [1,0,7,9,0,6,8,0,4,0,0,3,2] [] Required := by
  refine priced 9999 [(254,p 0x6db35492a520e29062239481ca31a3082),(28,p 0x6db35492a4a0e25061e394818a3162882),(650,p 0x6db35492a4a0e25061e314818a3122082),(537,p 0x36a94a493250710830d14a4122082),(28,p 0x529421080e1882)] ?_
  decide +kernel

theorem step21737 : Forces 14 118 10 [1,0,7,0,9,6,8,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e250612828f1883162882),(417,p 0x1b54a524990838910830e1882),(417,p 0xdaa529221080e1882)] ?_
  decide +kernel

theorem step21738 : Forces 14 118 10 [1,0,7,0,0,6,8,9,4,0,0,3,2] [] Required := by
  refine priced 10003 [(64,p 0x6db35491aa40c51c528c55324831e3882),(257,p 0x36d9aa48b520528e44f1883162882),(769,p 0x1b6ca52452903cd1083122082),(641,p 0xdaa52923c910830e1882)] ?_
  decide +kernel

theorem step21739 : Forces 14 118 10 [1,0,7,0,0,6,8,0,4,9,0,3,2] [] Required := by
  refine priced 9999 [(333,p 0x6cd5a86ad254a41c520c44f1c83162882),(667,p 0x6cd5a86ad254a41c4a0c44d1883122082),(83,p 0x6cd5a86ad254941c4a0c3cd1483122082),(84,p 0x356b10840d10840e1882)] ?_
  decide +kernel

theorem step21740 : Forces 14 118 10 [1,0,7,0,0,6,8,0,4,0,9,3,2] [] Required := by
  refine collision 5 7 10 13 14 ?_
  decide +kernel

theorem step11676 : Forces 14 118 9 [1,0,7,0,0,6,8,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step21734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21735⟩, True.intro⟩, step21736⟩, step21737⟩, True.intro⟩, True.intro⟩, step21738⟩, True.intro⟩, step21739⟩, step21740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11677 : Forces 14 118 9 [1,0,7,0,0,6,0,8,4,0,0,3,2] [] Required := by
  refine priced 9998 [(533,p 0xdb66a9235482a51cc4cf18831a3082),(134,p 0xdb65a9229482649cc34d1483122082),(66,p 0xdae529229482649cc34d1083122082),(534,p 0x6d529492239cc34910830e1882),(266,p 0x1b294a2239cc34910830e1882),(134,p 0x10840a1082)] ?_
  decide +kernel

theorem step11678 : Forces 14 118 9 [1,0,7,0,0,6,0,0,4,8,0,3,2] [] Required := by
  refine priced 10001 [(182,p 0xd9ab50d5a4daa51cc4cf1c831a3082),(485,p 0xd9ab50d5a4aaa49cc44d1883162882),(363,p 0xd9ab50d5a4aaa49cc3cd1483122082),(61,p 0x356b2278e730d10840e1882),(121,p 0x89e39cc14a50e1882)] ?_
  decide +kernel

theorem step11679 : Forces 14 118 9 [1,0,7,0,0,6,0,0,4,0,8,3,2] [] Required := by
  refine priced 10000 [(114,p 0x6cd524baa49cc44f18831a3082),(57,p 0x6cd524aa649cc44f18831a3082),(115,p 0x6cd524aa649cc44f1883162882),(714,p 0x6cd524aa649cc3cd1883122082),(29,p 0xa5289a239cc34910830e1882),(714,p 0x294a2688e730d10840e1882),(28,p 0x294a2688e730b10840e1882)] ?_
  decide +kernel

theorem step4922 : Forces 14 118 8 [1,0,7,0,0,6,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step11672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11673⟩, True.intro⟩, step11674⟩, step11675⟩, True.intro⟩, step11676⟩, step11677⟩, True.intro⟩, step11678⟩, step11679⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
