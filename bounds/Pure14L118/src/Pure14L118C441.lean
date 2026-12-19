import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32071 : Forces 14 118 11 [1,3,0,0,0,6,8,0,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step32072 : Forces 14 118 11 [1,3,10,0,0,6,8,0,9,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step59652 : Forces 14 118 12 [1,3,0,10,0,6,8,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step59653 : Forces 14 118 12 [1,3,11,10,0,6,8,0,9,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step102539 : Forces 14 118 13 [1,3,0,10,11,6,8,0,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step102540 : Forces 14 118 13 [1,3,12,10,11,6,8,0,9,0,0,5,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step102541 : Forces 14 118 13 [1,3,0,10,11,6,8,12,9,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step102542 : Forces 14 118 13 [1,3,0,10,11,6,8,0,9,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step102543 : Forces 14 118 13 [1,3,0,10,11,6,8,0,9,0,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step59654 : Forces 14 118 12 [1,3,0,10,11,6,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step102539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102540⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102541⟩, True.intro⟩, step102542⟩, step102543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102544 : Forces 14 118 13 [1,3,0,10,0,6,8,11,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step102545 : Forces 14 118 13 [1,3,12,10,0,6,8,11,9,0,0,5,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step102546 : Forces 14 118 13 [1,3,0,10,12,6,8,11,9,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step142817 : Forces 14 118 14 [1,3,0,10,0,6,8,11,9,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step142818 : Forces 14 118 14 [1,3,13,10,0,6,8,11,9,12,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1e3148),(1,p 0x1b2d6a1e3148)] ?_
  decide +kernel

theorem step142819 : Forces 14 118 14 [1,3,0,10,13,6,8,11,9,12,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step142820 : Forces 14 118 14 [1,3,0,10,0,6,8,11,9,12,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step102547 : Forces 14 118 13 [1,3,0,10,0,6,8,11,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step142817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142818⟩, True.intro⟩, step142819⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102548 : Forces 14 118 13 [1,3,0,10,0,6,8,11,9,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step59655 : Forces 14 118 12 [1,3,0,10,0,6,8,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step102544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102545⟩, True.intro⟩, step102546⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102547⟩, step102548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102549 : Forces 14 118 13 [1,3,0,10,0,6,8,0,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step142821 : Forces 14 118 14 [1,3,12,10,0,6,8,0,9,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step142822 : Forces 14 118 14 [1,3,12,10,13,6,8,0,9,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step142823 : Forces 14 118 14 [1,3,12,10,0,6,8,13,9,11,0,5,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step142824 : Forces 14 118 14 [1,3,12,10,0,6,8,0,9,11,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step102550 : Forces 14 118 13 [1,3,12,10,0,6,8,0,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step142821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142822⟩, True.intro⟩, True.intro⟩, step142823⟩, True.intro⟩, True.intro⟩, step142824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142825 : Forces 14 118 14 [1,3,0,10,12,6,8,0,9,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step142826 : Forces 14 118 14 [1,3,13,10,12,6,8,0,9,11,0,5,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step142827 : Forces 14 118 14 [1,3,0,10,12,6,8,13,9,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step142828 : Forces 14 118 14 [1,3,0,10,12,6,8,0,9,11,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step102551 : Forces 14 118 13 [1,3,0,10,12,6,8,0,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step142825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142826⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142827⟩, True.intro⟩, True.intro⟩, step142828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102552 : Forces 14 118 13 [1,3,0,10,0,6,8,12,9,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step102553 : Forces 14 118 13 [1,3,0,10,0,6,8,0,9,11,12,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step59656 : Forces 14 118 12 [1,3,0,10,0,6,8,0,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step102549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102550⟩, True.intro⟩, step102551⟩, True.intro⟩, True.intro⟩, step102552⟩, True.intro⟩, True.intro⟩, step102553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102554 : Forces 14 118 13 [1,3,0,10,0,6,8,0,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step102555 : Forces 14 118 13 [1,3,12,10,0,6,8,0,9,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step102556 : Forces 14 118 13 [1,3,0,10,12,6,8,0,9,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step142829 : Forces 14 118 14 [1,3,0,10,0,6,8,12,9,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step142830 : Forces 14 118 14 [1,3,13,10,0,6,8,12,9,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step142831 : Forces 14 118 14 [1,3,0,10,13,6,8,12,9,0,11,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step142832 : Forces 14 118 14 [1,3,0,10,0,6,8,12,9,13,11,5,2] [] Required := by
  refine collision 6 9 9 12 29 ?_
  decide +kernel

theorem step102557 : Forces 14 118 13 [1,3,0,10,0,6,8,12,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step142829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142830⟩, True.intro⟩, step142831⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142832⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102558 : Forces 14 118 13 [1,3,0,10,0,6,8,0,9,12,11,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step59657 : Forces 14 118 12 [1,3,0,10,0,6,8,0,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step102554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102555⟩, True.intro⟩, step102556⟩, True.intro⟩, True.intro⟩, step102557⟩, True.intro⟩, step102558⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32073 : Forces 14 118 11 [1,3,0,10,0,6,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step59652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59653⟩, True.intro⟩, step59654⟩, True.intro⟩, True.intro⟩, step59655⟩, True.intro⟩, step59656⟩, step59657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59658 : Forces 14 118 12 [1,3,0,0,10,6,8,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step59659 : Forces 14 118 12 [1,3,11,0,10,6,8,0,9,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step102559 : Forces 14 118 13 [1,3,0,11,10,6,8,0,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step102560 : Forces 14 118 13 [1,3,12,11,10,6,8,0,9,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step102561 : Forces 14 118 13 [1,3,0,11,10,6,8,12,9,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step102562 : Forces 14 118 13 [1,3,0,11,10,6,8,0,9,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step142833 : Forces 14 118 14 [1,3,0,11,10,6,8,0,9,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step142834 : Forces 14 118 14 [1,3,13,11,10,6,8,0,9,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step142835 : Forces 14 118 14 [1,3,0,11,10,6,8,13,9,0,12,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step176268 : Forces 14 118 16 [1,3,0,11,10,6,8,0,9,13,12,5,2] [15] Required := by
  refine priced 58 [(4,p 0xb948389418420a34518828c2),(2,p 0x54941c420c24418820c2),(2,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step176269 : Forces 14 118 16 [1,3,15,11,10,6,8,0,9,13,12,5,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step176270 : Forces 14 118 16 [1,3,0,11,10,6,8,15,9,13,12,5,2] [] Required := by
  refine collision 6 9 9 13 32 ?_
  decide +kernel

theorem step165956 : Forces 14 118 15 [1,3,0,11,10,6,8,0,9,13,12,5,2] [] Required := by
  refine splitGap ?_ step176268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176269⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176270⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142836 : Forces 14 118 14 [1,3,0,11,10,6,8,0,9,13,12,5,2] [] Required := by
  refine advance 5 7 ?_ step165956
  decide +kernel

theorem step102563 : Forces 14 118 13 [1,3,0,11,10,6,8,0,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step142833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142834⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142835⟩, True.intro⟩, step142836⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59660 : Forces 14 118 12 [1,3,0,11,10,6,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step102559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102560⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102561⟩, True.intro⟩, step102562⟩, step102563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102564 : Forces 14 118 13 [1,3,0,0,10,6,8,11,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step102565 : Forces 14 118 13 [1,3,12,0,10,6,8,11,9,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step102566 : Forces 14 118 13 [1,3,0,12,10,6,8,11,9,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step142837 : Forces 14 118 14 [1,3,0,0,10,6,8,11,9,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step142838 : Forces 14 118 14 [1,3,13,0,10,6,8,11,9,12,0,5,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step142839 : Forces 14 118 14 [1,3,0,13,10,6,8,11,9,12,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step142840 : Forces 14 118 14 [1,3,0,0,10,6,8,11,9,12,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step102567 : Forces 14 118 13 [1,3,0,0,10,6,8,11,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step142837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142838⟩, step142839⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102568 : Forces 14 118 13 [1,3,0,0,10,6,8,11,9,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step59661 : Forces 14 118 12 [1,3,0,0,10,6,8,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step102564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102565⟩, step102566⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102567⟩, step102568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102569 : Forces 14 118 13 [1,3,0,0,10,6,8,0,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step102570 : Forces 14 118 13 [1,3,12,0,10,6,8,0,9,11,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step142841 : Forces 14 118 14 [1,3,0,12,10,6,8,0,9,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step142842 : Forces 14 118 14 [1,3,13,12,10,6,8,0,9,11,0,5,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step142843 : Forces 14 118 14 [1,3,0,12,10,6,8,13,9,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step142844 : Forces 14 118 14 [1,3,0,12,10,6,8,0,9,11,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step102571 : Forces 14 118 13 [1,3,0,12,10,6,8,0,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step142841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142842⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142843⟩, True.intro⟩, True.intro⟩, step142844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102572 : Forces 14 118 13 [1,3,0,0,10,6,8,12,9,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step142845 : Forces 14 118 14 [1,3,0,0,10,6,8,0,9,11,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step142846 : Forces 14 118 14 [1,3,13,0,10,6,8,0,9,11,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step142847 : Forces 14 118 14 [1,3,0,13,10,6,8,0,9,11,12,5,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step142848 : Forces 14 118 14 [1,3,0,0,10,6,8,13,9,11,12,5,2] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step102573 : Forces 14 118 13 [1,3,0,0,10,6,8,0,9,11,12,5,2] [] Required := by
  refine splitGap ?_ step142845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142846⟩, step142847⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142848⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59662 : Forces 14 118 12 [1,3,0,0,10,6,8,0,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step102569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102570⟩, step102571⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102572⟩, True.intro⟩, True.intro⟩, step102573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59663 : Forces 14 118 12 [1,3,0,0,10,6,8,0,9,0,11,5,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step32074 : Forces 14 118 11 [1,3,0,0,10,6,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step59658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59659⟩, step59660⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59661⟩, True.intro⟩, step59662⟩, step59663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59664 : Forces 14 118 12 [1,3,0,0,0,6,8,10,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e44f34518828c2),(2,p 0x1b6ca52452903cd24418820c2),(2,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step59665 : Forces 14 118 12 [1,3,11,0,0,6,8,10,9,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step102574 : Forces 14 118 13 [1,3,0,11,0,6,8,10,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step102575 : Forces 14 118 13 [1,3,12,11,0,6,8,10,9,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step102576 : Forces 14 118 13 [1,3,0,11,12,6,8,10,9,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step142849 : Forces 14 118 14 [1,3,0,11,0,6,8,10,9,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step142850 : Forces 14 118 14 [1,3,13,11,0,6,8,10,9,12,0,5,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step142851 : Forces 14 118 14 [1,3,0,11,13,6,8,10,9,12,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step142852 : Forces 14 118 14 [1,3,0,11,0,6,8,10,9,12,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step102577 : Forces 14 118 13 [1,3,0,11,0,6,8,10,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step142849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142850⟩, True.intro⟩, step142851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102578 : Forces 14 118 13 [1,3,0,11,0,6,8,10,9,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step59666 : Forces 14 118 12 [1,3,0,11,0,6,8,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step102574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102575⟩, True.intro⟩, step102576⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102577⟩, step102578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102579 : Forces 14 118 13 [1,3,0,0,11,6,8,10,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step102580 : Forces 14 118 13 [1,3,12,0,11,6,8,10,9,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ca5282108)] ?_
  decide +kernel

theorem step142853 : Forces 14 118 14 [1,3,0,12,11,6,8,10,9,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step142854 : Forces 14 118 14 [1,3,13,12,11,6,8,10,9,0,0,5,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step142855 : Forces 14 118 14 [1,3,0,12,11,6,8,10,9,13,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step142856 : Forces 14 118 14 [1,3,0,12,11,6,8,10,9,0,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step102581 : Forces 14 118 13 [1,3,0,12,11,6,8,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step142853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142854⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142855⟩, step142856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142857 : Forces 14 118 14 [1,3,0,0,11,6,8,10,9,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step142858 : Forces 14 118 14 [1,3,13,0,11,6,8,10,9,12,0,5,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step142859 : Forces 14 118 14 [1,3,0,13,11,6,8,10,9,12,0,5,2] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step142860 : Forces 14 118 14 [1,3,0,0,11,6,8,10,9,12,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step102582 : Forces 14 118 13 [1,3,0,0,11,6,8,10,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step142857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142858⟩, step142859⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102583 : Forces 14 118 13 [1,3,0,0,11,6,8,10,9,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step59667 : Forces 14 118 12 [1,3,0,0,11,6,8,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step102579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102580⟩, step102581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102582⟩, step102583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102584 : Forces 14 118 13 [1,3,0,0,0,6,8,10,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step102585 : Forces 14 118 13 [1,3,12,0,0,6,8,10,9,11,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b162108)] ?_
  decide +kernel

theorem step142861 : Forces 14 118 14 [1,3,0,12,0,6,8,10,9,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step142862 : Forces 14 118 14 [1,3,13,12,0,6,8,10,9,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1e3148),(1,p 0x1b2d6a1e3148)] ?_
  decide +kernel

theorem step142863 : Forces 14 118 14 [1,3,0,12,13,6,8,10,9,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step142864 : Forces 14 118 14 [1,3,0,12,0,6,8,10,9,11,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step102586 : Forces 14 118 13 [1,3,0,12,0,6,8,10,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step142861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142862⟩, True.intro⟩, step142863⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102587 : Forces 14 118 13 [1,3,0,0,12,6,8,10,9,11,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step102588 : Forces 14 118 13 [1,3,0,0,0,6,8,10,9,11,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step59668 : Forces 14 118 12 [1,3,0,0,0,6,8,10,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step102584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102585⟩, step102586⟩, step102587⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59669 : Forces 14 118 12 [1,3,0,0,0,6,8,10,9,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step32075 : Forces 14 118 11 [1,3,0,0,0,6,8,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step59664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59665⟩, step59666⟩, step59667⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59668⟩, step59669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59670 : Forces 14 118 12 [1,3,0,0,0,6,8,0,9,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step59671 : Forces 14 118 12 [1,3,11,0,0,6,8,0,9,10,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step102589 : Forces 14 118 13 [1,3,0,11,0,6,8,0,9,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step142865 : Forces 14 118 14 [1,3,12,11,0,6,8,0,9,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step142866 : Forces 14 118 14 [1,3,12,11,13,6,8,0,9,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step142867 : Forces 14 118 14 [1,3,12,11,0,6,8,13,9,10,0,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step142868 : Forces 14 118 14 [1,3,12,11,0,6,8,0,9,10,13,5,2] [] Required := by
  refine collision 2 4 9 11 23 ?_
  decide +kernel

theorem step102590 : Forces 14 118 13 [1,3,12,11,0,6,8,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step142865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142866⟩, True.intro⟩, True.intro⟩, step142867⟩, True.intro⟩, True.intro⟩, step142868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142869 : Forces 14 118 14 [1,3,0,11,12,6,8,0,9,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step142870 : Forces 14 118 14 [1,3,13,11,12,6,8,0,9,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4a94838a418420a)] ?_
  decide +kernel

theorem step142871 : Forces 14 118 14 [1,3,0,11,12,6,8,13,9,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad034518828c2)] ?_
  decide +kernel

theorem step142872 : Forces 14 118 14 [1,3,0,11,12,6,8,0,9,10,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step102591 : Forces 14 118 13 [1,3,0,11,12,6,8,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step142869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142870⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142871⟩, True.intro⟩, True.intro⟩, step142872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142873 : Forces 14 118 14 [1,3,0,11,0,6,8,12,9,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step176271 : Forces 14 118 16 [1,3,13,11,0,6,8,12,9,10,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step176272 : Forces 14 118 16 [1,3,13,11,15,6,8,12,9,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step176273 : Forces 14 118 16 [1,3,13,11,0,6,8,12,9,10,15,5,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step165957 : Forces 14 118 15 [1,3,13,11,0,6,8,12,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step176271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176272⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142874 : Forces 14 118 14 [1,3,13,11,0,6,8,12,9,10,0,5,2] [] Required := by
  refine advance 5 7 ?_ step165957
  decide +kernel

theorem step142875 : Forces 14 118 14 [1,3,0,11,13,6,8,12,9,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step142876 : Forces 14 118 14 [1,3,0,11,0,6,8,12,9,10,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step102592 : Forces 14 118 13 [1,3,0,11,0,6,8,12,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step142873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142874⟩, True.intro⟩, step142875⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102593 : Forces 14 118 13 [1,3,0,11,0,6,8,0,9,10,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step59672 : Forces 14 118 12 [1,3,0,11,0,6,8,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step102589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102590⟩, True.intro⟩, step102591⟩, True.intro⟩, True.intro⟩, step102592⟩, True.intro⟩, True.intro⟩, step102593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102594 : Forces 14 118 13 [1,3,0,0,11,6,8,0,9,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step102595 : Forces 14 118 13 [1,3,12,0,11,6,8,0,9,10,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step142877 : Forces 14 118 14 [1,3,0,12,11,6,8,0,9,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step142878 : Forces 14 118 14 [1,3,13,12,11,6,8,0,9,10,0,5,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step142879 : Forces 14 118 14 [1,3,0,12,11,6,8,13,9,10,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step142880 : Forces 14 118 14 [1,3,0,12,11,6,8,0,9,10,13,5,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step102596 : Forces 14 118 13 [1,3,0,12,11,6,8,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step142877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142878⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142879⟩, True.intro⟩, True.intro⟩, step142880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142881 : Forces 14 118 14 [1,3,0,0,11,6,8,12,9,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step142882 : Forces 14 118 14 [1,3,13,0,11,6,8,12,9,10,0,5,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step142883 : Forces 14 118 14 [1,3,0,13,11,6,8,12,9,10,0,5,2] [] Required := by
  refine priced 10002 [(417,p 0xd9ab50d5a45ad034618830c2),(833,p 0x6cd5a85ad224418820c2)] ?_
  decide +kernel

theorem step142884 : Forces 14 118 14 [1,3,0,0,11,6,8,12,9,10,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step102597 : Forces 14 118 13 [1,3,0,0,11,6,8,12,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step142881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142882⟩, step142883⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102598 : Forces 14 118 13 [1,3,0,0,11,6,8,0,9,10,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step59673 : Forces 14 118 12 [1,3,0,0,11,6,8,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step102594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102595⟩, step102596⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102597⟩, True.intro⟩, True.intro⟩, step102598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59674 : Forces 14 118 12 [1,3,0,0,0,6,8,11,9,10,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step59675 : Forces 14 118 12 [1,3,0,0,0,6,8,0,9,10,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x54941c420c3cd24418820c2)] ?_
  decide +kernel

theorem step32076 : Forces 14 118 11 [1,3,0,0,0,6,8,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step59670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59671⟩, step59672⟩, step59673⟩, True.intro⟩, True.intro⟩, step59674⟩, True.intro⟩, True.intro⟩, step59675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59676 : Forces 14 118 12 [1,3,0,0,0,6,8,0,9,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step59677 : Forces 14 118 12 [1,3,11,0,0,6,8,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step102599 : Forces 14 118 13 [1,3,0,11,0,6,8,0,9,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step102600 : Forces 14 118 13 [1,3,12,11,0,6,8,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step142885 : Forces 14 118 14 [1,3,0,11,12,6,8,0,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step142886 : Forces 14 118 14 [1,3,13,11,12,6,8,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step182333 : Forces 14 118 17 [1,3,0,11,12,6,8,13,9,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182334 : Forces 14 118 17 [1,3,16,11,12,6,8,13,9,0,10,5,2] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step182335 : Forces 14 118 17 [1,3,0,11,12,6,8,13,9,16,10,5,2] [] Required := by
  refine collision 4 7 9 11 26 ?_
  decide +kernel

theorem step176274 : Forces 14 118 16 [1,3,0,11,12,6,8,13,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step182333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182334⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182335⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165958 : Forces 14 118 15 [1,3,0,11,12,6,8,13,9,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step176274
  decide +kernel

theorem step142887 : Forces 14 118 14 [1,3,0,11,12,6,8,13,9,0,10,5,2] [] Required := by
  refine advance 5 7 ?_ step165958
  decide +kernel

theorem step142888 : Forces 14 118 14 [1,3,0,11,12,6,8,0,9,13,10,5,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step102601 : Forces 14 118 13 [1,3,0,11,12,6,8,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step142885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142886⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142887⟩, True.intro⟩, step142888⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142889 : Forces 14 118 14 [1,3,0,11,0,6,8,12,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step142890 : Forces 14 118 14 [1,3,13,11,0,6,8,12,9,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step182336 : Forces 14 118 17 [1,3,0,11,13,6,8,12,9,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182337 : Forces 14 118 17 [1,3,16,11,13,6,8,12,9,0,10,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step182338 : Forces 14 118 17 [1,3,0,11,13,6,8,12,9,16,10,5,2] [] Required := by
  refine collision 5 8 9 11 26 ?_
  decide +kernel

theorem step176275 : Forces 14 118 16 [1,3,0,11,13,6,8,12,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step182336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182337⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182338⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165959 : Forces 14 118 15 [1,3,0,11,13,6,8,12,9,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step176275
  decide +kernel

theorem step142891 : Forces 14 118 14 [1,3,0,11,13,6,8,12,9,0,10,5,2] [] Required := by
  refine advance 5 7 ?_ step165959
  decide +kernel

theorem step142892 : Forces 14 118 14 [1,3,0,11,0,6,8,12,9,13,10,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step102602 : Forces 14 118 13 [1,3,0,11,0,6,8,12,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step142889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142890⟩, True.intro⟩, step142891⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142892⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102603 : Forces 14 118 13 [1,3,0,11,0,6,8,0,9,12,10,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step59678 : Forces 14 118 12 [1,3,0,11,0,6,8,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step102599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102600⟩, True.intro⟩, step102601⟩, True.intro⟩, True.intro⟩, step102602⟩, True.intro⟩, step102603⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59679 : Forces 14 118 12 [1,3,0,0,11,6,8,0,9,0,10,5,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step102604 : Forces 14 118 13 [1,3,0,0,0,6,8,11,9,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e44f34518828c2),(2,p 0x6ca52452903cd24418820c2),(2,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step102605 : Forces 14 118 13 [1,3,12,0,0,6,8,11,9,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step142893 : Forces 14 118 14 [1,3,0,12,0,6,8,11,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step142894 : Forces 14 118 14 [1,3,13,12,0,6,8,11,9,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step142895 : Forces 14 118 14 [1,3,0,12,13,6,8,11,9,0,10,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step142896 : Forces 14 118 14 [1,3,0,12,0,6,8,11,9,13,10,5,2] [] Required := by
  refine collision 6 9 9 12 28 ?_
  decide +kernel

theorem step102606 : Forces 14 118 13 [1,3,0,12,0,6,8,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step142893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142894⟩, True.intro⟩, step142895⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142896⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142897 : Forces 14 118 14 [1,3,0,0,12,6,8,11,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step142898 : Forces 14 118 14 [1,3,13,0,12,6,8,11,9,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step142899 : Forces 14 118 14 [1,3,0,13,12,6,8,11,9,0,10,5,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step142900 : Forces 14 118 14 [1,3,0,0,12,6,8,11,9,13,10,5,2] [] Required := by
  refine collision 6 9 9 12 28 ?_
  decide +kernel

theorem step102607 : Forces 14 118 13 [1,3,0,0,12,6,8,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step142897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142898⟩, step142899⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142900⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102608 : Forces 14 118 13 [1,3,0,0,0,6,8,11,9,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x44f34518828c2),(2,p 0x3cd24418820c2),(2,p 0x3491c318818c2)] ?_
  decide +kernel

theorem step59680 : Forces 14 118 12 [1,3,0,0,0,6,8,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step102604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102605⟩, step102606⟩, step102607⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102608⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59681 : Forces 14 118 12 [1,3,0,0,0,6,8,0,9,11,10,5,2] [] Required := by
  refine priced 6 [(1,p 0x54941c420c3cd24418820c2)] ?_
  decide +kernel

theorem step32077 : Forces 14 118 11 [1,3,0,0,0,6,8,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step59676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59677⟩, step59678⟩, step59679⟩, True.intro⟩, True.intro⟩, step59680⟩, True.intro⟩, step59681⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17389 : Forces 14 118 10 [1,3,0,0,0,6,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step32071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32072⟩, step32073⟩, step32074⟩, True.intro⟩, True.intro⟩, step32075⟩, True.intro⟩, step32076⟩, step32077⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
