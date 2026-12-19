import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32358 : Forces 14 118 11 [1,3,0,0,0,8,6,0,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step32359 : Forces 14 118 11 [1,3,10,0,0,8,6,0,9,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step60660 : Forces 14 118 12 [1,3,0,10,0,8,6,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step60661 : Forces 14 118 12 [1,3,11,10,0,8,6,0,9,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step104642 : Forces 14 118 13 [1,3,0,10,11,8,6,0,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step104643 : Forces 14 118 13 [1,3,12,10,11,8,6,0,9,0,0,5,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step104644 : Forces 14 118 13 [1,3,0,10,11,8,6,12,9,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step104645 : Forces 14 118 13 [1,3,0,10,11,8,6,0,9,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step104646 : Forces 14 118 13 [1,3,0,10,11,8,6,0,9,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step60662 : Forces 14 118 12 [1,3,0,10,11,8,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step104642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104643⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104644⟩, True.intro⟩, step104645⟩, step104646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104647 : Forces 14 118 13 [1,3,0,10,0,8,6,11,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step104648 : Forces 14 118 13 [1,3,12,10,0,8,6,11,9,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step104649 : Forces 14 118 13 [1,3,0,10,12,8,6,11,9,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step144512 : Forces 14 118 14 [1,3,0,10,0,8,6,11,9,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step144513 : Forces 14 118 14 [1,3,13,10,0,8,6,11,9,12,0,5,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step144514 : Forces 14 118 14 [1,3,0,10,13,8,6,11,9,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step144515 : Forces 14 118 14 [1,3,0,10,0,8,6,11,9,12,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step104650 : Forces 14 118 13 [1,3,0,10,0,8,6,11,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step144512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144513⟩, True.intro⟩, step144514⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104651 : Forces 14 118 13 [1,3,0,10,0,8,6,11,9,0,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step60663 : Forces 14 118 12 [1,3,0,10,0,8,6,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step104647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104648⟩, True.intro⟩, step104649⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104650⟩, step104651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104652 : Forces 14 118 13 [1,3,0,10,0,8,6,0,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step144516 : Forces 14 118 14 [1,3,12,10,0,8,6,0,9,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step144517 : Forces 14 118 14 [1,3,12,10,13,8,6,0,9,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4a94838a418420a)] ?_
  decide +kernel

theorem step144518 : Forces 14 118 14 [1,3,12,10,0,8,6,13,9,11,0,5,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step144519 : Forces 14 118 14 [1,3,12,10,0,8,6,0,9,11,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step104653 : Forces 14 118 13 [1,3,12,10,0,8,6,0,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step144516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144517⟩, True.intro⟩, True.intro⟩, step144518⟩, True.intro⟩, True.intro⟩, step144519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104654 : Forces 14 118 13 [1,3,0,10,12,8,6,0,9,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step144520 : Forces 14 118 14 [1,3,0,10,0,8,6,12,9,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step144521 : Forces 14 118 14 [1,3,13,10,0,8,6,12,9,11,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step144522 : Forces 14 118 14 [1,3,0,10,13,8,6,12,9,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step144523 : Forces 14 118 14 [1,3,0,10,0,8,6,12,9,11,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step104655 : Forces 14 118 13 [1,3,0,10,0,8,6,12,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step144520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144521⟩, True.intro⟩, step144522⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104656 : Forces 14 118 13 [1,3,0,10,0,8,6,0,9,11,12,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step60664 : Forces 14 118 12 [1,3,0,10,0,8,6,0,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step104652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104653⟩, True.intro⟩, step104654⟩, True.intro⟩, True.intro⟩, step104655⟩, True.intro⟩, True.intro⟩, step104656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104657 : Forces 14 118 13 [1,3,0,10,0,8,6,0,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step104658 : Forces 14 118 13 [1,3,12,10,0,8,6,0,9,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step144524 : Forces 14 118 14 [1,3,0,10,12,8,6,0,9,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step144525 : Forces 14 118 14 [1,3,13,10,12,8,6,0,9,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step144526 : Forces 14 118 14 [1,3,0,10,12,8,6,13,9,0,11,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step144527 : Forces 14 118 14 [1,3,0,10,12,8,6,0,9,13,11,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step104659 : Forces 14 118 13 [1,3,0,10,12,8,6,0,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step144524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144525⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144526⟩, True.intro⟩, step144527⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104660 : Forces 14 118 13 [1,3,0,10,0,8,6,12,9,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step104661 : Forces 14 118 13 [1,3,0,10,0,8,6,0,9,12,11,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step60665 : Forces 14 118 12 [1,3,0,10,0,8,6,0,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step104657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104658⟩, True.intro⟩, step104659⟩, True.intro⟩, True.intro⟩, step104660⟩, True.intro⟩, step104661⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32360 : Forces 14 118 11 [1,3,0,10,0,8,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step60660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60661⟩, True.intro⟩, step60662⟩, True.intro⟩, True.intro⟩, step60663⟩, True.intro⟩, step60664⟩, step60665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60666 : Forces 14 118 12 [1,3,0,0,10,8,6,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step60667 : Forces 14 118 12 [1,3,11,0,10,8,6,0,9,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step104662 : Forces 14 118 13 [1,3,0,11,10,8,6,0,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step104663 : Forces 14 118 13 [1,3,12,11,10,8,6,0,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step104664 : Forces 14 118 13 [1,3,0,11,10,8,6,12,9,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step104665 : Forces 14 118 13 [1,3,0,11,10,8,6,0,9,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step144528 : Forces 14 118 14 [1,3,0,11,10,8,6,0,9,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step144529 : Forces 14 118 14 [1,3,13,11,10,8,6,0,9,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step144530 : Forces 14 118 14 [1,3,0,11,10,8,6,13,9,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step176564 : Forces 14 118 16 [1,3,0,11,10,8,6,0,9,13,12,5,2] [15] Required := by
  refine priced 58 [(4,p 0xb948389418420a34518828c2),(2,p 0x54941c420c24418820c2),(2,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step176565 : Forces 14 118 16 [1,3,15,11,10,8,6,0,9,13,12,5,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step176566 : Forces 14 118 16 [1,3,0,11,10,8,6,15,9,13,12,5,2] [] Required := by
  refine collision 6 9 9 12 30 ?_
  decide +kernel

theorem step166299 : Forces 14 118 15 [1,3,0,11,10,8,6,0,9,13,12,5,2] [] Required := by
  refine splitGap ?_ step176564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176565⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176566⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144531 : Forces 14 118 14 [1,3,0,11,10,8,6,0,9,13,12,5,2] [] Required := by
  refine advance 5 7 ?_ step166299
  decide +kernel

theorem step104666 : Forces 14 118 13 [1,3,0,11,10,8,6,0,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step144528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144529⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144530⟩, True.intro⟩, step144531⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60668 : Forces 14 118 12 [1,3,0,11,10,8,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step104662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104663⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104664⟩, True.intro⟩, step104665⟩, step104666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104667 : Forces 14 118 13 [1,3,0,0,10,8,6,11,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step104668 : Forces 14 118 13 [1,3,12,0,10,8,6,11,9,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ca5282108)] ?_
  decide +kernel

theorem step144532 : Forces 14 118 14 [1,3,0,12,10,8,6,11,9,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step144533 : Forces 14 118 14 [1,3,13,12,10,8,6,11,9,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step144534 : Forces 14 118 14 [1,3,0,12,10,8,6,11,9,13,0,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step144535 : Forces 14 118 14 [1,3,0,12,10,8,6,11,9,0,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step104669 : Forces 14 118 13 [1,3,0,12,10,8,6,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step144532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144533⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144534⟩, step144535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144536 : Forces 14 118 14 [1,3,0,0,10,8,6,11,9,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step144537 : Forces 14 118 14 [1,3,13,0,10,8,6,11,9,12,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step144538 : Forces 14 118 14 [1,3,0,13,10,8,6,11,9,12,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step144539 : Forces 14 118 14 [1,3,0,0,10,8,6,11,9,12,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step104670 : Forces 14 118 13 [1,3,0,0,10,8,6,11,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step144536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144537⟩, step144538⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104671 : Forces 14 118 13 [1,3,0,0,10,8,6,11,9,0,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step60669 : Forces 14 118 12 [1,3,0,0,10,8,6,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step104667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104668⟩, step104669⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104670⟩, step104671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104672 : Forces 14 118 13 [1,3,0,0,10,8,6,0,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step144540 : Forces 14 118 14 [1,3,12,0,10,8,6,0,9,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step144541 : Forces 14 118 14 [1,3,12,13,10,8,6,0,9,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4a94838a418420a)] ?_
  decide +kernel

theorem step144542 : Forces 14 118 14 [1,3,12,0,10,8,6,13,9,11,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac2108)] ?_
  decide +kernel

theorem step144543 : Forces 14 118 14 [1,3,12,0,10,8,6,0,9,11,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step104673 : Forces 14 118 13 [1,3,12,0,10,8,6,0,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step144540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144541⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144542⟩, True.intro⟩, True.intro⟩, step144543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144544 : Forces 14 118 14 [1,3,0,12,10,8,6,0,9,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step144545 : Forces 14 118 14 [1,3,13,12,10,8,6,0,9,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4a94838a418420a)] ?_
  decide +kernel

theorem step144546 : Forces 14 118 14 [1,3,0,12,10,8,6,13,9,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step144547 : Forces 14 118 14 [1,3,0,12,10,8,6,0,9,11,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step104674 : Forces 14 118 13 [1,3,0,12,10,8,6,0,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step144544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144546⟩, True.intro⟩, True.intro⟩, step144547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104675 : Forces 14 118 13 [1,3,0,0,10,8,6,12,9,11,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step144548 : Forces 14 118 14 [1,3,0,0,10,8,6,0,9,11,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step144549 : Forces 14 118 14 [1,3,13,0,10,8,6,0,9,11,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step144550 : Forces 14 118 14 [1,3,0,13,10,8,6,0,9,11,12,5,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step144551 : Forces 14 118 14 [1,3,0,0,10,8,6,13,9,11,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step104676 : Forces 14 118 13 [1,3,0,0,10,8,6,0,9,11,12,5,2] [] Required := by
  refine splitGap ?_ step144548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144549⟩, step144550⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144551⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60670 : Forces 14 118 12 [1,3,0,0,10,8,6,0,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step104672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104673⟩, step104674⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104675⟩, True.intro⟩, True.intro⟩, step104676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60671 : Forces 14 118 12 [1,3,0,0,10,8,6,0,9,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step32361 : Forces 14 118 11 [1,3,0,0,10,8,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step60666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60667⟩, step60668⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60669⟩, True.intro⟩, step60670⟩, step60671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60672 : Forces 14 118 12 [1,3,0,0,0,8,6,10,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e44f34518828c2),(2,p 0x1b6ca52452903cd24418820c2),(2,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step60673 : Forces 14 118 12 [1,3,11,0,0,8,6,10,9,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step104677 : Forces 14 118 13 [1,3,0,11,0,8,6,10,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step104678 : Forces 14 118 13 [1,3,12,11,0,8,6,10,9,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step144552 : Forces 14 118 14 [1,3,0,11,12,8,6,10,9,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step144553 : Forces 14 118 14 [1,3,13,11,12,8,6,10,9,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step144554 : Forces 14 118 14 [1,3,0,11,12,8,6,10,9,13,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step144555 : Forces 14 118 14 [1,3,0,11,12,8,6,10,9,0,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step104679 : Forces 14 118 13 [1,3,0,11,12,8,6,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step144552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144553⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144554⟩, step144555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144556 : Forces 14 118 14 [1,3,0,11,0,8,6,10,9,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step144557 : Forces 14 118 14 [1,3,13,11,0,8,6,10,9,12,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step144558 : Forces 14 118 14 [1,3,0,11,13,8,6,10,9,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step144559 : Forces 14 118 14 [1,3,0,11,0,8,6,10,9,12,13,5,2] [] Required := by
  refine collision 6 9 9 11 25 ?_
  decide +kernel

theorem step104680 : Forces 14 118 13 [1,3,0,11,0,8,6,10,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step144556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144557⟩, True.intro⟩, step144558⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104681 : Forces 14 118 13 [1,3,0,11,0,8,6,10,9,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step60674 : Forces 14 118 12 [1,3,0,11,0,8,6,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step104677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104678⟩, True.intro⟩, step104679⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104680⟩, step104681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60675 : Forces 14 118 12 [1,3,0,0,11,8,6,10,9,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step104682 : Forces 14 118 13 [1,3,0,0,0,8,6,10,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step104683 : Forces 14 118 13 [1,3,12,0,0,8,6,10,9,11,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step144560 : Forces 14 118 14 [1,3,0,12,0,8,6,10,9,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step144561 : Forces 14 118 14 [1,3,13,12,0,8,6,10,9,11,0,5,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step144562 : Forces 14 118 14 [1,3,0,12,13,8,6,10,9,11,0,5,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step144563 : Forces 14 118 14 [1,3,0,12,0,8,6,10,9,11,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step104684 : Forces 14 118 13 [1,3,0,12,0,8,6,10,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step144560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144561⟩, True.intro⟩, step144562⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104685 : Forces 14 118 13 [1,3,0,0,12,8,6,10,9,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step104686 : Forces 14 118 13 [1,3,0,0,0,8,6,10,9,11,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step60676 : Forces 14 118 12 [1,3,0,0,0,8,6,10,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step104682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104683⟩, step104684⟩, step104685⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60677 : Forces 14 118 12 [1,3,0,0,0,8,6,10,9,0,11,5,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step32362 : Forces 14 118 11 [1,3,0,0,0,8,6,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step60672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60673⟩, step60674⟩, step60675⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60676⟩, step60677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60678 : Forces 14 118 12 [1,3,0,0,0,8,6,0,9,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step60679 : Forces 14 118 12 [1,3,11,0,0,8,6,0,9,10,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step104687 : Forces 14 118 13 [1,3,0,11,0,8,6,0,9,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step144564 : Forces 14 118 14 [1,3,12,11,0,8,6,0,9,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step144565 : Forces 14 118 14 [1,3,12,11,13,8,6,0,9,10,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step144566 : Forces 14 118 14 [1,3,12,11,0,8,6,13,9,10,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step144567 : Forces 14 118 14 [1,3,12,11,0,8,6,0,9,10,13,5,2] [] Required := by
  refine collision 2 4 9 11 23 ?_
  decide +kernel

theorem step104688 : Forces 14 118 13 [1,3,12,11,0,8,6,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step144564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144565⟩, True.intro⟩, True.intro⟩, step144566⟩, True.intro⟩, True.intro⟩, step144567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144568 : Forces 14 118 14 [1,3,0,11,12,8,6,0,9,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step144569 : Forces 14 118 14 [1,3,13,11,12,8,6,0,9,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step144570 : Forces 14 118 14 [1,3,0,11,12,8,6,13,9,10,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step144571 : Forces 14 118 14 [1,3,0,11,12,8,6,0,9,10,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step104689 : Forces 14 118 13 [1,3,0,11,12,8,6,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step144568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144569⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144570⟩, True.intro⟩, True.intro⟩, step144571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144572 : Forces 14 118 14 [1,3,0,11,0,8,6,12,9,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step144573 : Forces 14 118 14 [1,3,13,11,0,8,6,12,9,10,0,5,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step144574 : Forces 14 118 14 [1,3,0,11,13,8,6,12,9,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step144575 : Forces 14 118 14 [1,3,0,11,0,8,6,12,9,10,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step104690 : Forces 14 118 13 [1,3,0,11,0,8,6,12,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step144572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144573⟩, True.intro⟩, step144574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104691 : Forces 14 118 13 [1,3,0,11,0,8,6,0,9,10,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step60680 : Forces 14 118 12 [1,3,0,11,0,8,6,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step104687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104688⟩, True.intro⟩, step104689⟩, True.intro⟩, True.intro⟩, step104690⟩, True.intro⟩, True.intro⟩, step104691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60681 : Forces 14 118 12 [1,3,0,0,11,8,6,0,9,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step104692 : Forces 14 118 13 [1,3,0,0,0,8,6,11,9,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step104693 : Forces 14 118 13 [1,3,12,0,0,8,6,11,9,10,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b162108)] ?_
  decide +kernel

theorem step144576 : Forces 14 118 14 [1,3,0,12,0,8,6,11,9,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step144577 : Forces 14 118 14 [1,3,13,12,0,8,6,11,9,10,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step144578 : Forces 14 118 14 [1,3,0,12,13,8,6,11,9,10,0,5,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step144579 : Forces 14 118 14 [1,3,0,12,0,8,6,11,9,10,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step104694 : Forces 14 118 13 [1,3,0,12,0,8,6,11,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step144576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144577⟩, True.intro⟩, step144578⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104695 : Forces 14 118 13 [1,3,0,0,12,8,6,11,9,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step104696 : Forces 14 118 13 [1,3,0,0,0,8,6,11,9,10,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step60682 : Forces 14 118 12 [1,3,0,0,0,8,6,11,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step104692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104693⟩, step104694⟩, step104695⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60683 : Forces 14 118 12 [1,3,0,0,0,8,6,0,9,10,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x54941c420c3cd24418820c2)] ?_
  decide +kernel

theorem step32363 : Forces 14 118 11 [1,3,0,0,0,8,6,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step60678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60679⟩, step60680⟩, step60681⟩, True.intro⟩, True.intro⟩, step60682⟩, True.intro⟩, True.intro⟩, step60683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60684 : Forces 14 118 12 [1,3,0,0,0,8,6,0,9,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step60685 : Forces 14 118 12 [1,3,11,0,0,8,6,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step104697 : Forces 14 118 13 [1,3,0,11,0,8,6,0,9,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step104698 : Forces 14 118 13 [1,3,12,11,0,8,6,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step144580 : Forces 14 118 14 [1,3,0,11,12,8,6,0,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step144581 : Forces 14 118 14 [1,3,13,11,12,8,6,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step182494 : Forces 14 118 17 [1,3,0,11,12,8,6,13,9,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182495 : Forces 14 118 17 [1,3,16,11,12,8,6,13,9,0,10,5,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step182496 : Forces 14 118 17 [1,3,0,11,12,8,6,13,9,16,10,5,2] [] Required := by
  refine collision 3 6 9 12 31 ?_
  decide +kernel

theorem step176567 : Forces 14 118 16 [1,3,0,11,12,8,6,13,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step182494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182495⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182496⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166300 : Forces 14 118 15 [1,3,0,11,12,8,6,13,9,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step176567
  decide +kernel

theorem step144582 : Forces 14 118 14 [1,3,0,11,12,8,6,13,9,0,10,5,2] [] Required := by
  refine advance 5 7 ?_ step166300
  decide +kernel

theorem step144583 : Forces 14 118 14 [1,3,0,11,12,8,6,0,9,13,10,5,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step104699 : Forces 14 118 13 [1,3,0,11,12,8,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step144580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144582⟩, True.intro⟩, step144583⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144584 : Forces 14 118 14 [1,3,0,11,0,8,6,12,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step144585 : Forces 14 118 14 [1,3,13,11,0,8,6,12,9,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step144586 : Forces 14 118 14 [1,3,0,11,13,8,6,12,9,0,10,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step144587 : Forces 14 118 14 [1,3,0,11,0,8,6,12,9,13,10,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step104700 : Forces 14 118 13 [1,3,0,11,0,8,6,12,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step144584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144585⟩, True.intro⟩, step144586⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144587⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104701 : Forces 14 118 13 [1,3,0,11,0,8,6,0,9,12,10,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step60686 : Forces 14 118 12 [1,3,0,11,0,8,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step104697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104698⟩, True.intro⟩, step104699⟩, True.intro⟩, True.intro⟩, step104700⟩, True.intro⟩, step104701⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104702 : Forces 14 118 13 [1,3,0,0,11,8,6,0,9,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step104703 : Forces 14 118 13 [1,3,12,0,11,8,6,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step144588 : Forces 14 118 14 [1,3,0,12,11,8,6,0,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step144589 : Forces 14 118 14 [1,3,13,12,11,8,6,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step144590 : Forces 14 118 14 [1,3,0,12,11,8,6,13,9,0,10,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step144591 : Forces 14 118 14 [1,3,0,12,11,8,6,0,9,13,10,5,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step104704 : Forces 14 118 13 [1,3,0,12,11,8,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step144588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144590⟩, True.intro⟩, step144591⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104705 : Forces 14 118 13 [1,3,0,0,11,8,6,12,9,0,10,5,2] [] Required := by
  refine priced 3 [(1,p 0xb94a48b1c318818c2)] ?_
  decide +kernel

theorem step144592 : Forces 14 118 14 [1,3,0,0,11,8,6,0,9,12,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step144593 : Forces 14 118 14 [1,3,13,0,11,8,6,0,9,12,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step144594 : Forces 14 118 14 [1,3,0,13,11,8,6,0,9,12,10,5,2] [] Required := by
  refine collision 3 7 8 13 38 ?_
  decide +kernel

theorem step144595 : Forces 14 118 14 [1,3,0,0,11,8,6,13,9,12,10,5,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step104706 : Forces 14 118 13 [1,3,0,0,11,8,6,0,9,12,10,5,2] [] Required := by
  refine splitGap ?_ step144592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144593⟩, step144594⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144595⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60687 : Forces 14 118 12 [1,3,0,0,11,8,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step104702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104703⟩, step104704⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104705⟩, True.intro⟩, step104706⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60688 : Forces 14 118 12 [1,3,0,0,0,8,6,11,9,0,10,5,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step60689 : Forces 14 118 12 [1,3,0,0,0,8,6,0,9,11,10,5,2] [] Required := by
  refine priced 6 [(1,p 0x54941c420c3cd24418820c2)] ?_
  decide +kernel

theorem step32364 : Forces 14 118 11 [1,3,0,0,0,8,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step60684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60685⟩, step60686⟩, step60687⟩, True.intro⟩, True.intro⟩, step60688⟩, True.intro⟩, step60689⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17445 : Forces 14 118 10 [1,3,0,0,0,8,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step32358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32359⟩, step32360⟩, step32361⟩, True.intro⟩, True.intro⟩, step32362⟩, True.intro⟩, step32363⟩, step32364⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
