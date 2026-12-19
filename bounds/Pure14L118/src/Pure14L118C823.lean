import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38590 : Forces 14 118 11 [1,6,0,0,0,4,9,0,8,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step73311 : Forces 14 118 12 [1,6,10,0,0,4,9,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step120435 : Forces 14 118 13 [1,6,10,11,0,4,9,0,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step120436 : Forces 14 118 13 [1,6,10,11,12,4,9,0,8,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step120437 : Forces 14 118 13 [1,6,10,11,0,4,9,12,8,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step170441 : Forces 14 118 15 [1,6,10,11,0,4,9,0,8,12,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step170442 : Forces 14 118 15 [1,6,10,11,14,4,9,0,8,12,0,3,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step170443 : Forces 14 118 15 [1,6,10,11,0,4,9,14,8,12,0,3,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step170444 : Forces 14 118 15 [1,6,10,11,0,4,9,0,8,12,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step154348 : Forces 14 118 14 [1,6,10,11,0,4,9,0,8,12,0,3,2] [] Required := by
  refine splitGap ?_ step170441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170442⟩, True.intro⟩, True.intro⟩, step170443⟩, True.intro⟩, True.intro⟩, step170444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120438 : Forces 14 118 13 [1,6,10,11,0,4,9,0,8,12,0,3,2] [] Required := by
  refine advance 5 7 ?_ step154348
  decide +kernel

theorem step120439 : Forces 14 118 13 [1,6,10,11,0,4,9,0,8,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step73312 : Forces 14 118 12 [1,6,10,11,0,4,9,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step120435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120436⟩, True.intro⟩, True.intro⟩, step120437⟩, True.intro⟩, step120438⟩, step120439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120440 : Forces 14 118 13 [1,6,10,0,11,4,9,0,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step120441 : Forces 14 118 13 [1,6,10,12,11,4,9,0,8,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step120442 : Forces 14 118 13 [1,6,10,0,11,4,9,12,8,0,0,3,2] [] Required := by
  refine priced 16 [(1,p 0xdb66a922d4814a38a51878e41862083102),(2,p 0x1b54a5242108)] ?_
  decide +kernel

theorem step170445 : Forces 14 118 15 [1,6,10,0,11,4,9,0,8,12,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step170446 : Forces 14 118 15 [1,6,10,14,11,4,9,0,8,12,0,3,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step170447 : Forces 14 118 15 [1,6,10,0,11,4,9,14,8,12,0,3,2] [] Required := by
  refine priced 33 [(2,p 0xd9ab50d5a478e41862083102),(5,p 0xd5ac2108)] ?_
  decide +kernel

theorem step170448 : Forces 14 118 15 [1,6,10,0,11,4,9,0,8,12,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step154349 : Forces 14 118 14 [1,6,10,0,11,4,9,0,8,12,0,3,2] [] Required := by
  refine splitGap ?_ step170445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170446⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170447⟩, True.intro⟩, True.intro⟩, step170448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120443 : Forces 14 118 13 [1,6,10,0,11,4,9,0,8,12,0,3,2] [] Required := by
  refine advance 5 7 ?_ step154349
  decide +kernel

theorem step120444 : Forces 14 118 13 [1,6,10,0,11,4,9,0,8,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step73313 : Forces 14 118 12 [1,6,10,0,11,4,9,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step120440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120441⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120442⟩, True.intro⟩, step120443⟩, step120444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120445 : Forces 14 118 13 [1,6,10,0,0,4,9,11,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a9029472278c41852082902),(2,p 0xdb6529229481e68841842082102),(2,p 0x1b294a1a2108)] ?_
  decide +kernel

theorem step120446 : Forces 14 118 13 [1,6,10,12,0,4,9,11,8,0,0,3,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step120447 : Forces 14 118 13 [1,6,10,0,12,4,9,11,8,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step120448 : Forces 14 118 13 [1,6,10,0,0,4,9,11,8,12,0,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step120449 : Forces 14 118 13 [1,6,10,0,0,4,9,11,8,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step73314 : Forces 14 118 12 [1,6,10,0,0,4,9,11,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step120445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120446⟩, step120447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120448⟩, step120449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120450 : Forces 14 118 13 [1,6,10,0,0,4,9,0,8,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step170449 : Forces 14 118 15 [1,6,10,12,0,4,9,0,8,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step170450 : Forces 14 118 15 [1,6,10,12,14,4,9,0,8,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4a9483894184a0a)] ?_
  decide +kernel

theorem step170451 : Forces 14 118 15 [1,6,10,12,0,4,9,14,8,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step170452 : Forces 14 118 15 [1,6,10,12,0,4,9,0,8,11,14,3,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step154350 : Forces 14 118 14 [1,6,10,12,0,4,9,0,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step170449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170450⟩, True.intro⟩, True.intro⟩, step170451⟩, True.intro⟩, True.intro⟩, step170452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120451 : Forces 14 118 13 [1,6,10,12,0,4,9,0,8,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step154350
  decide +kernel

theorem step120452 : Forces 14 118 13 [1,6,10,0,12,4,9,0,8,11,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step170453 : Forces 14 118 15 [1,6,10,0,0,4,9,12,8,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step170454 : Forces 14 118 15 [1,6,10,14,0,4,9,12,8,11,0,3,2] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step179041 : Forces 14 118 16 [1,6,10,0,14,4,9,12,8,11,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step179042 : Forces 14 118 16 [1,6,10,15,14,4,9,12,8,11,0,3,2] [] Required := by
  refine collision 1 4 7 10 31 ?_
  decide +kernel

theorem step179043 : Forces 14 118 16 [1,6,10,0,14,4,9,12,8,11,15,3,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step170455 : Forces 14 118 15 [1,6,10,0,14,4,9,12,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step179041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179042⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170456 : Forces 14 118 15 [1,6,10,0,0,4,9,12,8,11,14,3,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step154351 : Forces 14 118 14 [1,6,10,0,0,4,9,12,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step170453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170454⟩, step170455⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120453 : Forces 14 118 13 [1,6,10,0,0,4,9,12,8,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step154351
  decide +kernel

theorem step120454 : Forces 14 118 13 [1,6,10,0,0,4,9,0,8,11,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step73315 : Forces 14 118 12 [1,6,10,0,0,4,9,0,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step120450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120451⟩, step120452⟩, True.intro⟩, True.intro⟩, step120453⟩, True.intro⟩, True.intro⟩, step120454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73316 : Forces 14 118 12 [1,6,10,0,0,4,9,0,8,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step38591 : Forces 14 118 11 [1,6,10,0,0,4,9,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step73311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73312⟩, step73313⟩, True.intro⟩, True.intro⟩, step73314⟩, True.intro⟩, step73315⟩, step73316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73317 : Forces 14 118 12 [1,6,0,10,0,4,9,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step120455 : Forces 14 118 13 [1,6,11,10,0,4,9,0,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step120456 : Forces 14 118 13 [1,6,11,10,12,4,9,0,8,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step120457 : Forces 14 118 13 [1,6,11,10,0,4,9,12,8,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step170457 : Forces 14 118 15 [1,6,11,10,0,4,9,0,8,12,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step170458 : Forces 14 118 15 [1,6,11,10,14,4,9,0,8,12,0,3,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step170459 : Forces 14 118 15 [1,6,11,10,0,4,9,14,8,12,0,3,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step170460 : Forces 14 118 15 [1,6,11,10,0,4,9,0,8,12,14,3,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step154352 : Forces 14 118 14 [1,6,11,10,0,4,9,0,8,12,0,3,2] [] Required := by
  refine splitGap ?_ step170457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170458⟩, True.intro⟩, True.intro⟩, step170459⟩, True.intro⟩, True.intro⟩, step170460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120458 : Forces 14 118 13 [1,6,11,10,0,4,9,0,8,12,0,3,2] [] Required := by
  refine advance 5 7 ?_ step154352
  decide +kernel

theorem step120459 : Forces 14 118 13 [1,6,11,10,0,4,9,0,8,0,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step73318 : Forces 14 118 12 [1,6,11,10,0,4,9,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step120455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120456⟩, True.intro⟩, True.intro⟩, step120457⟩, True.intro⟩, step120458⟩, step120459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73319 : Forces 14 118 12 [1,6,0,10,11,4,9,0,8,0,0,3,2] [] Required := by
  refine priced 10002 [(455,p 0x36d9aa497290714830941442083c618830c2),(151,p 0x1b6cd524a928389418420a34518828c2),(303,p 0x1b6cd524a928389418420a2c418820c2),(455,p 0xd94a50842018c6)] ?_
  decide +kernel

theorem step120460 : Forces 14 118 13 [1,6,0,10,0,4,9,11,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step120461 : Forces 14 118 13 [1,6,12,10,0,4,9,11,8,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step120462 : Forces 14 118 13 [1,6,0,10,12,4,9,11,8,0,0,3,2] [] Required := by
  refine priced 25 [(1,p 0x6db35491aa40a51c528c3c618830c2),(1,p 0x36d9aa48b520528e34618830c2)] ?_
  decide +kernel

theorem step120463 : Forces 14 118 13 [1,6,0,10,0,4,9,11,8,12,0,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step170461 : Forces 14 118 15 [1,6,0,10,0,4,9,11,8,0,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step170462 : Forces 14 118 15 [1,6,14,10,0,4,9,11,8,0,12,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step170463 : Forces 14 118 15 [1,6,0,10,14,4,9,11,8,0,12,3,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step170464 : Forces 14 118 15 [1,6,0,10,0,4,9,11,8,14,12,3,2] [] Required := by
  refine priced 7 [(1,p 0x1e39482c418820c2)] ?_
  decide +kernel

theorem step154353 : Forces 14 118 14 [1,6,0,10,0,4,9,11,8,0,12,3,2] [] Required := by
  refine splitGap ?_ step170461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170462⟩, True.intro⟩, step170463⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170464⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120464 : Forces 14 118 13 [1,6,0,10,0,4,9,11,8,0,12,3,2] [] Required := by
  refine advance 5 7 ?_ step154353
  decide +kernel

theorem step73320 : Forces 14 118 12 [1,6,0,10,0,4,9,11,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step120460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120461⟩, True.intro⟩, step120462⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120463⟩, step120464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120465 : Forces 14 118 13 [1,6,0,10,0,4,9,0,8,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step120466 : Forces 14 118 13 [1,6,12,10,0,4,9,0,8,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step120467 : Forces 14 118 13 [1,6,0,10,12,4,9,0,8,11,0,3,2] [] Required := by
  refine priced 5001 [(95,p 0x1b356a1ab49b2907148309414420834618830c2),(143,p 0xd9ab50d5a4a948389418420a34518828c2),(143,p 0xd9ab50d5a4a928389418420a34518828c2),(143,p 0xd9ab50d5a4a928389418420a2c418820c2)] ?_
  decide +kernel

theorem step170465 : Forces 14 118 15 [1,6,0,10,0,4,9,12,8,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step170466 : Forces 14 118 15 [1,6,14,10,0,4,9,12,8,11,0,3,2] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step170467 : Forces 14 118 15 [1,6,0,10,14,4,9,12,8,11,0,3,2] [] Required := by
  refine priced 100 [(1,p 0xd9ab50d5a462d034618830c2),(4,p 0xd9ab50d5a45ad034518828c2),(1,p 0x6cd5a86ad234518828c2),(1,p 0x6cd5a86ad22c418820c2),(1,p 0x6cd5a85ad22c418820c2),(3,p 0x366ad424418820c2),(1,p 0x366ad424318818c2),(2,p 0x18c6)] ?_
  decide +kernel

theorem step170468 : Forces 14 118 15 [1,6,0,10,0,4,9,12,8,11,14,3,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step154354 : Forces 14 118 14 [1,6,0,10,0,4,9,12,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step170465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170466⟩, True.intro⟩, step170467⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120468 : Forces 14 118 13 [1,6,0,10,0,4,9,12,8,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step154354
  decide +kernel

theorem step120469 : Forces 14 118 13 [1,6,0,10,0,4,9,0,8,11,12,3,2] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step73321 : Forces 14 118 12 [1,6,0,10,0,4,9,0,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step120465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120466⟩, True.intro⟩, step120467⟩, True.intro⟩, True.intro⟩, step120468⟩, True.intro⟩, True.intro⟩, step120469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120470 : Forces 14 118 13 [1,6,0,10,0,4,9,0,8,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step120471 : Forces 14 118 13 [1,6,12,10,0,4,9,0,8,0,11,3,2] [] Required := by
  refine priced 5 [(1,p 0x1b2949264a0e21061e3148)] ?_
  decide +kernel

theorem step120472 : Forces 14 118 13 [1,6,0,10,12,4,9,0,8,0,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step179044 : Forces 14 118 16 [1,6,0,10,0,4,9,12,8,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step179045 : Forces 14 118 16 [1,6,15,10,0,4,9,12,8,0,11,3,2] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step179046 : Forces 14 118 16 [1,6,0,10,15,4,9,12,8,0,11,3,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step179047 : Forces 14 118 16 [1,6,0,10,0,4,9,12,8,15,11,3,2] [] Required := by
  refine collision 6 9 9 12 29 ?_
  decide +kernel

theorem step170469 : Forces 14 118 15 [1,6,0,10,0,4,9,12,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step179044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179045⟩, True.intro⟩, step179046⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179047⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154355 : Forces 14 118 14 [1,6,0,10,0,4,9,12,8,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step170469
  decide +kernel

theorem step120473 : Forces 14 118 13 [1,6,0,10,0,4,9,12,8,0,11,3,2] [] Required := by
  refine advance 5 7 ?_ step154355
  decide +kernel

theorem step120474 : Forces 14 118 13 [1,6,0,10,0,4,9,0,8,12,11,3,2] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step73322 : Forces 14 118 12 [1,6,0,10,0,4,9,0,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step120470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120471⟩, True.intro⟩, step120472⟩, True.intro⟩, True.intro⟩, step120473⟩, True.intro⟩, step120474⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38592 : Forces 14 118 11 [1,6,0,10,0,4,9,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step73317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73318⟩, True.intro⟩, step73319⟩, True.intro⟩, True.intro⟩, step73320⟩, True.intro⟩, step73321⟩, step73322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73323 : Forces 14 118 12 [1,6,0,0,10,4,9,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step120475 : Forces 14 118 13 [1,6,11,0,10,4,9,0,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step120476 : Forces 14 118 13 [1,6,11,12,10,4,9,0,8,0,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step120477 : Forces 14 118 13 [1,6,11,0,10,4,9,12,8,0,0,3,2] [] Required := by
  refine priced 16 [(1,p 0xdb66a922d4814a38a51878e41862083102),(2,p 0x1b54a5242108)] ?_
  decide +kernel

theorem step179048 : Forces 14 118 16 [1,6,11,0,10,4,9,0,8,12,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step179049 : Forces 14 118 16 [1,6,11,15,10,4,9,0,8,12,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4a9483894184a0a)] ?_
  decide +kernel

theorem step179050 : Forces 14 118 16 [1,6,11,0,10,4,9,15,8,12,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step179051 : Forces 14 118 16 [1,6,11,0,10,4,9,0,8,12,15,3,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step170470 : Forces 14 118 15 [1,6,11,0,10,4,9,0,8,12,0,3,2] [] Required := by
  refine splitGap ?_ step179048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179049⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179050⟩, True.intro⟩, True.intro⟩, step179051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154356 : Forces 14 118 14 [1,6,11,0,10,4,9,0,8,12,0,3,2] [] Required := by
  refine advance 4 6 ?_ step170470
  decide +kernel

theorem step120478 : Forces 14 118 13 [1,6,11,0,10,4,9,0,8,12,0,3,2] [] Required := by
  refine advance 5 7 ?_ step154356
  decide +kernel

theorem step120479 : Forces 14 118 13 [1,6,11,0,10,4,9,0,8,0,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step73324 : Forces 14 118 12 [1,6,11,0,10,4,9,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step120475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120476⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120477⟩, True.intro⟩, step120478⟩, step120479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73325 : Forces 14 118 12 [1,6,0,11,10,4,9,0,8,0,0,3,2] [] Required := by
  refine priced 10002 [(455,p 0x36d9aa497290714830941442083c618830c2),(151,p 0x1b6cd524a928389418420a34518828c2),(303,p 0x1b6cd524a928389418420a2c418820c2),(455,p 0xd94a50842018c6)] ?_
  decide +kernel

theorem step73326 : Forces 14 118 12 [1,6,0,0,10,4,9,11,8,0,0,3,2] [] Required := by
  refine priced 9997 [(286,p 0x36d9aa48d5205a8e294614a2913c618830c2),(285,p 0xdb66a922d4814a39134518828c2),(1143,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step120480 : Forces 14 118 13 [1,6,0,0,10,4,9,0,8,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step120481 : Forces 14 118 13 [1,6,12,0,10,4,9,0,8,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step120482 : Forces 14 118 13 [1,6,0,12,10,4,9,0,8,11,0,3,2] [] Required := by
  refine priced 5001 [(95,p 0x1b356a1ab49b2907148309414420834618830c2),(143,p 0xd9ab50d5a4a948389418420a34518828c2),(143,p 0xd9ab50d5a4a928389418420a34518828c2),(143,p 0xd9ab50d5a4a928389418420a2c418820c2)] ?_
  decide +kernel

theorem step120483 : Forces 14 118 13 [1,6,0,0,10,4,9,12,8,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step120484 : Forces 14 118 13 [1,6,0,0,10,4,9,0,8,11,12,3,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step73327 : Forces 14 118 12 [1,6,0,0,10,4,9,0,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step120480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120481⟩, step120482⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120483⟩, True.intro⟩, True.intro⟩, step120484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73328 : Forces 14 118 12 [1,6,0,0,10,4,9,0,8,0,11,3,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step38593 : Forces 14 118 11 [1,6,0,0,10,4,9,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step73323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73324⟩, step73325⟩, True.intro⟩, True.intro⟩, True.intro⟩, step73326⟩, True.intro⟩, step73327⟩, step73328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73329 : Forces 14 118 12 [1,6,0,0,0,4,9,10,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e44f34518828c2),(2,p 0x1b6ca52452903cd24418820c2),(2,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step73330 : Forces 14 118 12 [1,6,11,0,0,4,9,10,8,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step120485 : Forces 14 118 13 [1,6,0,11,0,4,9,10,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step120486 : Forces 14 118 13 [1,6,12,11,0,4,9,10,8,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step120487 : Forces 14 118 13 [1,6,0,11,12,4,9,10,8,0,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step120488 : Forces 14 118 13 [1,6,0,11,0,4,9,10,8,12,0,3,2] [] Required := by
  refine priced 10002 [(238,p 0x6cd5a86ad235682649483c618830c2),(48,p 0x6cd5a86ad235682641482c418820c2),(1095,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step170471 : Forces 14 118 15 [1,6,0,11,0,4,9,10,8,0,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step170472 : Forces 14 118 15 [1,6,14,11,0,4,9,10,8,0,12,3,2] [] Required := by
  refine collision 1 4 5 9 31 ?_
  decide +kernel

theorem step170473 : Forces 14 118 15 [1,6,0,11,14,4,9,10,8,0,12,3,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step170474 : Forces 14 118 15 [1,6,0,11,0,4,9,10,8,14,12,3,2] [] Required := by
  refine collision 5 9 9 13 31 ?_
  decide +kernel

theorem step154357 : Forces 14 118 14 [1,6,0,11,0,4,9,10,8,0,12,3,2] [] Required := by
  refine splitGap ?_ step170471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170472⟩, True.intro⟩, step170473⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170474⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120489 : Forces 14 118 13 [1,6,0,11,0,4,9,10,8,0,12,3,2] [] Required := by
  refine advance 5 7 ?_ step154357
  decide +kernel

theorem step73331 : Forces 14 118 12 [1,6,0,11,0,4,9,10,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step120485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120486⟩, True.intro⟩, step120487⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120488⟩, step120489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73332 : Forces 14 118 12 [1,6,0,0,11,4,9,10,8,0,0,3,2] [] Required := by
  refine priced 9997 [(282,p 0x36d9aa48d520528e294614a2913c618830c2),(113,p 0x1b6cd5246290294714a3113c618830c2),(735,p 0x36c94a48d24318818c2),(565,p 0x36a94a48b1c318818c2),(226,p 0xa52818c6)] ?_
  decide +kernel

theorem step73333 : Forces 14 118 12 [1,6,0,0,0,4,9,10,8,11,0,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step73334 : Forces 14 118 12 [1,6,0,0,0,4,9,10,8,0,11,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x6ca52452903cd24418820c2),(1428,p 0xa52869218c6)] ?_
  decide +kernel

theorem step38594 : Forces 14 118 11 [1,6,0,0,0,4,9,10,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step73329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73330⟩, step73331⟩, step73332⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step73333⟩, step73334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73335 : Forces 14 118 12 [1,6,0,0,0,4,9,0,8,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step73336 : Forces 14 118 12 [1,6,11,0,0,4,9,0,8,10,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step120490 : Forces 14 118 13 [1,6,0,11,0,4,9,0,8,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step120491 : Forces 14 118 13 [1,6,12,11,0,4,9,0,8,10,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step120492 : Forces 14 118 13 [1,6,0,11,12,4,9,0,8,10,0,3,2] [] Required := by
  refine priced 5001 [(95,p 0x1b356a1ab49b2907148309414420834618830c2),(143,p 0xd9ab50d5a4a948389418420a34518828c2),(143,p 0xd9ab50d5a4a928389418420a34518828c2),(143,p 0xd9ab50d5a4a928389418420a2c418820c2)] ?_
  decide +kernel

theorem step120493 : Forces 14 118 13 [1,6,0,11,0,4,9,12,8,10,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad4356922394834418820c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step120494 : Forces 14 118 13 [1,6,0,11,0,4,9,0,8,10,12,3,2] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step73337 : Forces 14 118 12 [1,6,0,11,0,4,9,0,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step120490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120491⟩, True.intro⟩, step120492⟩, True.intro⟩, True.intro⟩, step120493⟩, True.intro⟩, True.intro⟩, step120494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120495 : Forces 14 118 13 [1,6,0,0,11,4,9,0,8,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step120496 : Forces 14 118 13 [1,6,12,0,11,4,9,0,8,10,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step120497 : Forces 14 118 13 [1,6,0,12,11,4,9,0,8,10,0,3,2] [] Required := by
  refine priced 5001 [(95,p 0x1b356a1ab49b2907148309414420834618830c2),(143,p 0xd9ab50d5a4a948389418420a34518828c2),(143,p 0xd9ab50d5a4a928389418420a34518828c2),(143,p 0xd9ab50d5a4a928389418420a2c418820c2)] ?_
  decide +kernel

theorem step120498 : Forces 14 118 13 [1,6,0,0,11,4,9,12,8,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step120499 : Forces 14 118 13 [1,6,0,0,11,4,9,0,8,10,12,3,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step73338 : Forces 14 118 12 [1,6,0,0,11,4,9,0,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step120495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120496⟩, step120497⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120498⟩, True.intro⟩, True.intro⟩, step120499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73339 : Forces 14 118 12 [1,6,0,0,0,4,9,11,8,10,0,3,2] [] Required := by
  refine priced 10000 [(278,p 0x6cd5a86ad24cf34518828c2),(833,p 0x6cd5a86ad244f2c418820c2),(278,p 0x1218c6)] ?_
  decide +kernel

theorem step73340 : Forces 14 118 12 [1,6,0,0,0,4,9,0,8,10,11,3,2] [] Required := by
  refine priced 6 [(1,p 0x54941c420c3cd24418820c2)] ?_
  decide +kernel

theorem step38595 : Forces 14 118 11 [1,6,0,0,0,4,9,0,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step73335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73336⟩, step73337⟩, step73338⟩, True.intro⟩, True.intro⟩, step73339⟩, True.intro⟩, True.intro⟩, step73340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38596 : Forces 14 118 11 [1,6,0,0,0,4,9,0,8,0,10,3,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step20741 : Forces 14 118 10 [1,6,0,0,0,4,9,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step38590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38591⟩, step38592⟩, step38593⟩, True.intro⟩, True.intro⟩, step38594⟩, True.intro⟩, step38595⟩, step38596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38597 : Forces 14 118 11 [1,6,0,0,0,4,0,9,8,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step38598 : Forces 14 118 11 [1,6,10,0,0,4,0,9,8,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step73341 : Forces 14 118 12 [1,6,0,10,0,4,0,9,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step73342 : Forces 14 118 12 [1,6,11,10,0,4,0,9,8,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step73343 : Forces 14 118 12 [1,6,0,10,11,4,0,9,8,0,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x36d9aa48d520a94730939441c834618830c2),(416,p 0x36d9aa48b520992730939441c834618830c2)] ?_
  decide +kernel

theorem step120500 : Forces 14 118 13 [1,6,0,10,0,4,11,9,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step120501 : Forces 14 118 13 [1,6,12,10,0,4,11,9,8,0,0,3,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step120502 : Forces 14 118 13 [1,6,0,10,12,4,11,9,8,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa48d520528e3c618830c2)] ?_
  decide +kernel

theorem step120503 : Forces 14 118 13 [1,6,0,10,0,4,11,9,8,12,0,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step120504 : Forces 14 118 13 [1,6,0,10,0,4,11,9,8,0,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step73344 : Forces 14 118 12 [1,6,0,10,0,4,11,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step120500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120501⟩, True.intro⟩, step120502⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120503⟩, step120504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120505 : Forces 14 118 13 [1,6,0,10,0,4,0,9,8,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step120506 : Forces 14 118 13 [1,6,12,10,0,4,0,9,8,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step120507 : Forces 14 118 13 [1,6,0,10,12,4,0,9,8,11,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x1b356a1ab48d5a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step120508 : Forces 14 118 13 [1,6,0,10,0,4,12,9,8,11,0,3,2] [] Required := by
  refine priced 9996 [(333,p 0x6cd5a86ad2356826414834618830c2),(1000,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step120509 : Forces 14 118 13 [1,6,0,10,0,4,0,9,8,11,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step73345 : Forces 14 118 12 [1,6,0,10,0,4,0,9,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step120505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120506⟩, True.intro⟩, step120507⟩, True.intro⟩, step120508⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120510 : Forces 14 118 13 [1,6,0,10,0,4,0,9,8,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step154358 : Forces 14 118 14 [1,6,12,10,0,4,0,9,8,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step154359 : Forces 14 118 14 [1,6,12,10,13,4,0,9,8,0,11,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step154360 : Forces 14 118 14 [1,6,12,10,0,4,13,9,8,0,11,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step154361 : Forces 14 118 14 [1,6,12,10,0,4,0,9,8,13,11,3,2] [] Required := by
  refine collision 0 4 9 13 29 ?_
  decide +kernel

theorem step120511 : Forces 14 118 13 [1,6,12,10,0,4,0,9,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step154358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154359⟩, True.intro⟩, step154360⟩, True.intro⟩, True.intro⟩, step154361⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120512 : Forces 14 118 13 [1,6,0,10,12,4,0,9,8,0,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step120513 : Forces 14 118 13 [1,6,0,10,0,4,12,9,8,0,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step120514 : Forces 14 118 13 [1,6,0,10,0,4,0,9,8,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step73346 : Forces 14 118 12 [1,6,0,10,0,4,0,9,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step120510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120511⟩, True.intro⟩, step120512⟩, True.intro⟩, step120513⟩, True.intro⟩, True.intro⟩, step120514⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38599 : Forces 14 118 11 [1,6,0,10,0,4,0,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step73341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73342⟩, True.intro⟩, step73343⟩, True.intro⟩, step73344⟩, True.intro⟩, True.intro⟩, step73345⟩, step73346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73347 : Forces 14 118 12 [1,6,0,0,10,4,0,9,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step73348 : Forces 14 118 12 [1,6,11,0,10,4,0,9,8,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step73349 : Forces 14 118 12 [1,6,0,11,10,4,0,9,8,0,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x36d9aa48d520a94730939441c834618830c2),(416,p 0x36d9aa48b520992730939441c834618830c2)] ?_
  decide +kernel

theorem step73350 : Forces 14 118 12 [1,6,0,0,10,4,11,9,8,0,0,3,2] [] Required := by
  refine priced 9997 [(286,p 0x36d9aa48d5205a8e294614a2913c618830c2),(285,p 0xdb66a922d4814a39134518828c2),(1143,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step73351 : Forces 14 118 12 [1,6,0,0,10,4,0,9,8,11,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41528e612728f34618830c2),(185,p 0xd9ab5111ce60e728b1c318818c2),(370,p 0x739c18c6)] ?_
  decide +kernel

theorem step73352 : Forces 14 118 12 [1,6,0,0,10,4,0,9,8,0,11,3,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step38600 : Forces 14 118 11 [1,6,0,0,10,4,0,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step73347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73348⟩, step73349⟩, True.intro⟩, True.intro⟩, step73350⟩, True.intro⟩, True.intro⟩, step73351⟩, step73352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73353 : Forces 14 118 12 [1,6,0,0,0,4,10,9,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e44f34518828c2),(2,p 0x1b6ca52452903cd24418820c2),(2,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step73354 : Forces 14 118 12 [1,6,11,0,0,4,10,9,8,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step120515 : Forces 14 118 13 [1,6,0,11,0,4,10,9,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step120516 : Forces 14 118 13 [1,6,12,11,0,4,10,9,8,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step120517 : Forces 14 118 13 [1,6,0,11,12,4,10,9,8,0,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step120518 : Forces 14 118 13 [1,6,0,11,0,4,10,9,8,12,0,3,2] [] Required := by
  refine priced 10002 [(238,p 0x6cd5a86ad235682649483c618830c2),(48,p 0x6cd5a86ad235682641482c418820c2),(1095,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step120519 : Forces 14 118 13 [1,6,0,11,0,4,10,9,8,0,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step73355 : Forces 14 118 12 [1,6,0,11,0,4,10,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step120515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120516⟩, True.intro⟩, step120517⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120518⟩, step120519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73356 : Forces 14 118 12 [1,6,0,0,11,4,10,9,8,0,0,3,2] [] Required := by
  refine priced 9997 [(286,p 0x36d9aa48d5205a8e294614a2913c618830c2),(285,p 0xdb66a922d4814a39134518828c2),(1143,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step73357 : Forces 14 118 12 [1,6,0,0,0,4,10,9,8,11,0,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step73358 : Forces 14 118 12 [1,6,0,0,0,4,10,9,8,0,11,3,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step38601 : Forces 14 118 11 [1,6,0,0,0,4,10,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step73353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73354⟩, step73355⟩, step73356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step73357⟩, step73358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73359 : Forces 14 118 12 [1,6,0,0,0,4,0,9,8,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a49cc44f34518828c2),(2,p 0x1b356a2641cc3cd24418820c2),(2,p 0x356b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step73360 : Forces 14 118 12 [1,6,11,0,0,4,0,9,8,10,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step120520 : Forces 14 118 13 [1,6,0,11,0,4,0,9,8,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step120521 : Forces 14 118 13 [1,6,12,11,0,4,0,9,8,10,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step120522 : Forces 14 118 13 [1,6,0,11,12,4,0,9,8,10,0,3,2] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step120523 : Forces 14 118 13 [1,6,0,11,0,4,12,9,8,10,0,3,2] [] Required := by
  refine priced 9996 [(333,p 0x6cd5a86ad2356826414834618830c2),(1000,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step120524 : Forces 14 118 13 [1,6,0,11,0,4,0,9,8,10,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step73361 : Forces 14 118 12 [1,6,0,11,0,4,0,9,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step120520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120521⟩, True.intro⟩, step120522⟩, True.intro⟩, step120523⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73362 : Forces 14 118 12 [1,6,0,0,11,4,0,9,8,10,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41528e612728f34618830c2),(185,p 0xd9ab5111ce60e728b1c318818c2),(370,p 0x739c18c6)] ?_
  decide +kernel

theorem step73363 : Forces 14 118 12 [1,6,0,0,0,4,11,9,8,10,0,3,2] [] Required := by
  refine priced 5002 [(213,p 0xd9ab50d5a46ad04d134618830c2),(106,p 0x6cd5a86ad244d2c418820c2),(213,p 0x6cd5a85ad23cd24418820c2)] ?_
  decide +kernel

theorem step73364 : Forces 14 118 12 [1,6,0,0,0,4,0,9,8,10,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step38602 : Forces 14 118 11 [1,6,0,0,0,4,0,9,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step73359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73360⟩, step73361⟩, step73362⟩, True.intro⟩, step73363⟩, True.intro⟩, True.intro⟩, True.intro⟩, step73364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73365 : Forces 14 118 12 [1,6,0,0,0,4,0,9,8,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step73366 : Forces 14 118 12 [1,6,11,0,0,4,0,9,8,0,10,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step120525 : Forces 14 118 13 [1,6,0,11,0,4,0,9,8,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step170475 : Forces 14 118 15 [1,6,12,11,0,4,0,9,8,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step170476 : Forces 14 118 15 [1,6,12,11,14,4,0,9,8,0,10,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step170477 : Forces 14 118 15 [1,6,12,11,0,4,14,9,8,0,10,3,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step170478 : Forces 14 118 15 [1,6,12,11,0,4,0,9,8,14,10,3,2] [] Required := by
  refine collision 1 4 9 13 29 ?_
  decide +kernel

theorem step154362 : Forces 14 118 14 [1,6,12,11,0,4,0,9,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step170475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170476⟩, True.intro⟩, step170477⟩, True.intro⟩, True.intro⟩, step170478⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120526 : Forces 14 118 13 [1,6,12,11,0,4,0,9,8,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step154362
  decide +kernel

theorem step170479 : Forces 14 118 15 [1,6,0,11,12,4,0,9,8,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step186636 : Forces 14 118 19 [1,6,14,11,12,4,0,9,8,0,10,3,2] [18] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c8),(2,p 0x6ca52452904c839839ca),(2,p 0x294a2239cc)] ?_
  decide +kernel

theorem step186637 : Forces 14 118 19 [1,6,14,11,12,4,18,9,8,0,10,3,2] [] Required := by
  refine collision 3 6 6 8 27 ?_
  decide +kernel

theorem step186638 : Forces 14 118 19 [1,6,14,11,12,4,0,9,8,18,10,3,2] [] Required := by
  refine collision 1 4 9 12 31 ?_
  decide +kernel

theorem step186036 : Forces 14 118 18 [1,6,14,11,12,4,0,9,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step186636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186637⟩, True.intro⟩, True.intro⟩, step186638⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184037 : Forces 14 118 17 [1,6,14,11,12,4,0,9,8,0,10,3,2] [] Required := by
  refine advance 7 9 ?_ step186036
  decide +kernel

theorem step179052 : Forces 14 118 16 [1,6,14,11,12,4,0,9,8,0,10,3,2] [] Required := by
  refine advance 4 6 ?_ step184037
  decide +kernel

theorem step170480 : Forces 14 118 15 [1,6,14,11,12,4,0,9,8,0,10,3,2] [] Required := by
  refine advance 10 13 ?_ step179052
  decide +kernel

theorem step170481 : Forces 14 118 15 [1,6,0,11,12,4,14,9,8,0,10,3,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step170482 : Forces 14 118 15 [1,6,0,11,12,4,0,9,8,14,10,3,2] [] Required := by
  refine collision 3 6 9 12 27 ?_
  decide +kernel

theorem step154363 : Forces 14 118 14 [1,6,0,11,12,4,0,9,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step170479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170480⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170481⟩, True.intro⟩, True.intro⟩, step170482⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120527 : Forces 14 118 13 [1,6,0,11,12,4,0,9,8,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step154363
  decide +kernel

theorem step170483 : Forces 14 118 15 [1,6,0,11,0,4,12,9,8,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step170484 : Forces 14 118 15 [1,6,14,11,0,4,12,9,8,0,10,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step170485 : Forces 14 118 15 [1,6,0,11,14,4,12,9,8,0,10,3,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step170486 : Forces 14 118 15 [1,6,0,11,0,4,12,9,8,14,10,3,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step154364 : Forces 14 118 14 [1,6,0,11,0,4,12,9,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step170483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170484⟩, True.intro⟩, step170485⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170486⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120528 : Forces 14 118 13 [1,6,0,11,0,4,12,9,8,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step154364
  decide +kernel

theorem step120529 : Forces 14 118 13 [1,6,0,11,0,4,0,9,8,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step73367 : Forces 14 118 12 [1,6,0,11,0,4,0,9,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step120525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120526⟩, True.intro⟩, step120527⟩, True.intro⟩, step120528⟩, True.intro⟩, True.intro⟩, step120529⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73368 : Forces 14 118 12 [1,6,0,0,11,4,0,9,8,0,10,3,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step73369 : Forces 14 118 12 [1,6,0,0,0,4,11,9,8,0,10,3,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step73370 : Forces 14 118 12 [1,6,0,0,0,4,0,9,8,11,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step38603 : Forces 14 118 11 [1,6,0,0,0,4,0,9,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step73365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73366⟩, step73367⟩, step73368⟩, True.intro⟩, step73369⟩, True.intro⟩, True.intro⟩, step73370⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20742 : Forces 14 118 10 [1,6,0,0,0,4,0,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step38597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38598⟩, step38599⟩, step38600⟩, True.intro⟩, step38601⟩, True.intro⟩, True.intro⟩, step38602⟩, step38603⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
