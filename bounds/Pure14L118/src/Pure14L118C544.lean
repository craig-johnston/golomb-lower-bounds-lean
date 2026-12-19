import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step17632 : Forces 14 118 10 [1,3,0,0,0,0,0,0,8,6,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49755344f34518828c2),(2,p 0xd9ab5154d13cd24418820c2),(2,p 0x1ab59344f3491c318818c2)] ?_
  decide +kernel

theorem step17633 : Forces 14 118 10 [1,3,9,0,0,0,0,0,8,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4aaa99e68a41852082902),(1,p 0xb5ac99e6962108),(1,p 0x79a294a)] ?_
  decide +kernel

theorem step17634 : Forces 14 118 10 [1,3,0,9,0,0,0,0,8,6,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0xd9ab50d5a4baaaa2394834518828c2),(527,p 0xd9ab50d5a4aaa99e31482c518828c2)] ?_
  decide +kernel

theorem step33254 : Forces 14 118 11 [1,3,0,0,9,0,0,0,8,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4baa990628f34518828c2),(2,p 0x6cd5a8aa688e628d24418820c2),(2,p 0xd5ac9a278c62891c318818c2)] ?_
  decide +kernel

theorem step33255 : Forces 14 118 11 [1,3,10,0,9,0,0,0,8,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step33256 : Forces 14 118 11 [1,3,0,10,9,0,0,0,8,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25d54c8314398834518828c2)] ?_
  decide +kernel

theorem step63696 : Forces 14 118 12 [1,3,0,0,9,10,0,0,8,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step63697 : Forces 14 118 12 [1,3,11,0,9,10,0,0,8,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step63698 : Forces 14 118 12 [1,3,0,11,9,10,0,0,8,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step110753 : Forces 14 118 13 [1,3,0,0,9,10,11,0,8,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step149471 : Forces 14 118 14 [1,3,12,0,9,10,11,0,8,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step149472 : Forces 14 118 14 [1,3,12,13,9,10,11,0,8,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step149473 : Forces 14 118 14 [1,3,12,0,9,10,11,13,8,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step149474 : Forces 14 118 14 [1,3,12,0,9,10,11,0,8,6,13,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step110754 : Forces 14 118 13 [1,3,12,0,9,10,11,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step149471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149472⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149473⟩, True.intro⟩, True.intro⟩, step149474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110755 : Forces 14 118 13 [1,3,0,12,9,10,11,0,8,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step149475 : Forces 14 118 14 [1,3,0,0,9,10,11,12,8,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step177388 : Forces 14 118 16 [1,3,13,0,9,10,11,12,8,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step177389 : Forces 14 118 16 [1,3,13,15,9,10,11,12,8,6,0,5,2] [] Required := by
  refine collision 2 5 6 10 37 ?_
  decide +kernel

theorem step177390 : Forces 14 118 16 [1,3,13,0,9,10,11,12,8,6,15,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step167618 : Forces 14 118 15 [1,3,13,0,9,10,11,12,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step177388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177389⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149476 : Forces 14 118 14 [1,3,13,0,9,10,11,12,8,6,0,5,2] [] Required := by
  refine advance 8 10 ?_ step167618
  decide +kernel

theorem step149477 : Forces 14 118 14 [1,3,0,13,9,10,11,12,8,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad22c518828c2)] ?_
  decide +kernel

theorem step149478 : Forces 14 118 14 [1,3,0,0,9,10,11,12,8,6,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step110756 : Forces 14 118 13 [1,3,0,0,9,10,11,12,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step149475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149476⟩, step149477⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110757 : Forces 14 118 13 [1,3,0,0,9,10,11,0,8,6,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step63699 : Forces 14 118 12 [1,3,0,0,9,10,11,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step110753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110754⟩, step110755⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110756⟩, True.intro⟩, True.intro⟩, step110757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63700 : Forces 14 118 12 [1,3,0,0,9,10,0,11,8,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step63701 : Forces 14 118 12 [1,3,0,0,9,10,0,0,8,6,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e610728f34518828c2),(2,p 0x55320e60e728d24418820c2),(2,p 0x2688e73091c318818c2)] ?_
  decide +kernel

theorem step33257 : Forces 14 118 11 [1,3,0,0,9,10,0,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step63696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63697⟩, step63698⟩, True.intro⟩, True.intro⟩, step63699⟩, step63700⟩, True.intro⟩, True.intro⟩, step63701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63702 : Forces 14 118 12 [1,3,0,0,9,0,10,0,8,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step63703 : Forces 14 118 12 [1,3,11,0,9,0,10,0,8,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step63704 : Forces 14 118 12 [1,3,0,11,9,0,10,0,8,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step110758 : Forces 14 118 13 [1,3,0,0,9,11,10,0,8,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step149479 : Forces 14 118 14 [1,3,12,0,9,11,10,0,8,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step149480 : Forces 14 118 14 [1,3,12,13,9,11,10,0,8,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step149481 : Forces 14 118 14 [1,3,12,0,9,11,10,13,8,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step149482 : Forces 14 118 14 [1,3,12,0,9,11,10,0,8,6,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step110759 : Forces 14 118 13 [1,3,12,0,9,11,10,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step149479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149480⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149481⟩, True.intro⟩, True.intro⟩, step149482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110760 : Forces 14 118 13 [1,3,0,12,9,11,10,0,8,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step110761 : Forces 14 118 13 [1,3,0,0,9,11,10,12,8,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step110762 : Forces 14 118 13 [1,3,0,0,9,11,10,0,8,6,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step63705 : Forces 14 118 12 [1,3,0,0,9,11,10,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step110758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110759⟩, step110760⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110761⟩, True.intro⟩, True.intro⟩, step110762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63706 : Forces 14 118 12 [1,3,0,0,9,0,10,11,8,6,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x1b356a1ab48b5a0a90628f2c518828c2),(527,p 0xd9ab50d5a4990628d2c518828c2),(526,p 0x631818c6)] ?_
  decide +kernel

theorem step63707 : Forces 14 118 12 [1,3,0,0,9,0,10,0,8,6,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step33258 : Forces 14 118 11 [1,3,0,0,9,0,10,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step63702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63703⟩, step63704⟩, True.intro⟩, step63705⟩, True.intro⟩, step63706⟩, True.intro⟩, True.intro⟩, step63707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33259 : Forces 14 118 11 [1,3,0,0,9,0,0,10,8,6,0,5,2] [] Required := by
  refine priced 10001 [(395,p 0x6cd5a86ad235682aa92628f34618830c2),(526,p 0x6cd5a86ad22d682a990628d2c518828c2),(132,p 0x78c63091c318818c2),(131,p 0x3c631818c6)] ?_
  decide +kernel

theorem step33260 : Forces 14 118 11 [1,3,0,0,9,0,0,0,8,6,10,5,2] [] Required := by
  refine priced 58 [(4,p 0xbaa990628f34518828c2),(2,p 0xaa688e628d24418820c2),(2,p 0x9a278c62891c318818c2)] ?_
  decide +kernel

theorem step17635 : Forces 14 118 10 [1,3,0,0,9,0,0,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step33254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33255⟩, step33256⟩, True.intro⟩, step33257⟩, step33258⟩, step33259⟩, True.intro⟩, True.intro⟩, step33260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33261 : Forces 14 118 11 [1,3,0,0,0,9,0,0,8,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4baa49cc44f34518828c2),(2,p 0x6cd5a8aa641cc3cd24418820c2),(2,p 0xd5ac9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step33262 : Forces 14 118 11 [1,3,10,0,0,9,0,0,8,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step63708 : Forces 14 118 12 [1,3,0,10,0,9,0,0,8,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e622394834518828c2),(2,p 0x366ad455320e61e314824418820c2),(2,p 0x1ab593447398314a1c318818c2)] ?_
  decide +kernel

theorem step63709 : Forces 14 118 12 [1,3,11,10,0,9,0,0,8,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step63710 : Forces 14 118 12 [1,3,0,10,11,9,0,0,8,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step110763 : Forces 14 118 13 [1,3,0,10,0,9,11,0,8,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step110764 : Forces 14 118 13 [1,3,12,10,0,9,11,0,8,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1b356a1ab495290712830f18a40a51852882942),(1,p 0x8420294a)] ?_
  decide +kernel

theorem step110765 : Forces 14 118 13 [1,3,0,10,12,9,11,0,8,6,0,5,2] [] Required := by
  refine priced 10000 [(270,p 0xd9ab50d5a4b94838a418420a34518828c2),(271,p 0xd9ab50d5a4a94838a418420a2c518828c2),(540,p 0x6cd5a86ad254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step110766 : Forces 14 118 13 [1,3,0,10,0,9,11,12,8,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step110767 : Forces 14 118 13 [1,3,0,10,0,9,11,0,8,6,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step63711 : Forces 14 118 12 [1,3,0,10,0,9,11,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step110763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110764⟩, True.intro⟩, step110765⟩, True.intro⟩, True.intro⟩, step110766⟩, True.intro⟩, True.intro⟩, step110767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110768 : Forces 14 118 13 [1,3,0,10,0,9,0,11,8,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step110769 : Forces 14 118 13 [1,3,12,10,0,9,0,11,8,6,0,5,2] [] Required := by
  refine collision 1 4 7 10 25 ?_
  decide +kernel

theorem step110770 : Forces 14 118 13 [1,3,0,10,12,9,0,11,8,6,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step149483 : Forces 14 118 14 [1,3,0,10,0,9,12,11,8,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step149484 : Forces 14 118 14 [1,3,13,10,0,9,12,11,8,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step149485 : Forces 14 118 14 [1,3,0,10,13,9,12,11,8,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step149486 : Forces 14 118 14 [1,3,0,10,0,9,12,11,8,6,13,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step110771 : Forces 14 118 13 [1,3,0,10,0,9,12,11,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step149483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149484⟩, True.intro⟩, step149485⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110772 : Forces 14 118 13 [1,3,0,10,0,9,0,11,8,6,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step63712 : Forces 14 118 12 [1,3,0,10,0,9,0,11,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step110768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110769⟩, True.intro⟩, step110770⟩, True.intro⟩, step110771⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63713 : Forces 14 118 12 [1,3,0,10,0,9,0,0,8,6,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step33263 : Forces 14 118 11 [1,3,0,10,0,9,0,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step63708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63709⟩, True.intro⟩, step63710⟩, True.intro⟩, step63711⟩, step63712⟩, True.intro⟩, True.intro⟩, step63713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63714 : Forces 14 118 12 [1,3,0,0,10,9,0,0,8,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step63715 : Forces 14 118 12 [1,3,11,0,10,9,0,0,8,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step63716 : Forces 14 118 12 [1,3,0,11,10,9,0,0,8,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step110773 : Forces 14 118 13 [1,3,0,0,10,9,11,0,8,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step149487 : Forces 14 118 14 [1,3,12,0,10,9,11,0,8,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step149488 : Forces 14 118 14 [1,3,12,13,10,9,11,0,8,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step185668 : Forces 14 118 18 [1,3,12,0,10,9,11,13,8,6,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185669 : Forces 14 118 18 [1,3,12,17,10,9,11,13,8,6,0,5,2] [] Required := by
  refine collision 3 5 7 10 27 ?_
  decide +kernel

theorem step185670 : Forces 14 118 18 [1,3,12,0,10,9,11,13,8,6,17,5,2] [] Required := by
  refine collision 6 8 10 13 24 ?_
  decide +kernel

theorem step183100 : Forces 14 118 17 [1,3,12,0,10,9,11,13,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step185668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185669⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177391 : Forces 14 118 16 [1,3,12,0,10,9,11,13,8,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step183100
  decide +kernel

theorem step167619 : Forces 14 118 15 [1,3,12,0,10,9,11,13,8,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step177391
  decide +kernel

theorem step149489 : Forces 14 118 14 [1,3,12,0,10,9,11,13,8,6,0,5,2] [] Required := by
  refine advance 8 10 ?_ step167619
  decide +kernel

theorem step149490 : Forces 14 118 14 [1,3,12,0,10,9,11,0,8,6,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step110774 : Forces 14 118 13 [1,3,12,0,10,9,11,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step149487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149488⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149489⟩, True.intro⟩, True.intro⟩, step149490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110775 : Forces 14 118 13 [1,3,0,12,10,9,11,0,8,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step110776 : Forces 14 118 13 [1,3,0,0,10,9,11,12,8,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step110777 : Forces 14 118 13 [1,3,0,0,10,9,11,0,8,6,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step63717 : Forces 14 118 12 [1,3,0,0,10,9,11,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step110773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110774⟩, step110775⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110776⟩, True.intro⟩, True.intro⟩, step110777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63718 : Forces 14 118 12 [1,3,0,0,10,9,0,11,8,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step63719 : Forces 14 118 12 [1,3,0,0,10,9,0,0,8,6,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e610728f34518828c2),(2,p 0x55320e60e728d24418820c2),(2,p 0x2688e73091c318818c2)] ?_
  decide +kernel

theorem step33264 : Forces 14 118 11 [1,3,0,0,10,9,0,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step63714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63715⟩, step63716⟩, True.intro⟩, True.intro⟩, step63717⟩, step63718⟩, True.intro⟩, True.intro⟩, step63719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63720 : Forces 14 118 12 [1,3,0,0,0,9,10,0,8,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step63721 : Forces 14 118 12 [1,3,11,0,0,9,10,0,8,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step110778 : Forces 14 118 13 [1,3,0,11,0,9,10,0,8,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step110779 : Forces 14 118 13 [1,3,12,11,0,9,10,0,8,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1b356a1ab495290712830f18a40a51852882942),(1,p 0x8420294a)] ?_
  decide +kernel

theorem step110780 : Forces 14 118 13 [1,3,0,11,12,9,10,0,8,6,0,5,2] [] Required := by
  refine priced 10000 [(270,p 0xd9ab50d5a4b94838a418420a34518828c2),(271,p 0xd9ab50d5a4a94838a418420a2c518828c2),(540,p 0x6cd5a86ad254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step149491 : Forces 14 118 14 [1,3,0,11,0,9,10,12,8,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step177392 : Forces 14 118 16 [1,3,13,11,0,9,10,12,8,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step177393 : Forces 14 118 16 [1,3,13,11,15,9,10,12,8,6,0,5,2] [] Required := by
  refine collision 3 5 7 10 26 ?_
  decide +kernel

theorem step177394 : Forces 14 118 16 [1,3,13,11,0,9,10,12,8,6,15,5,2] [] Required := by
  refine collision 6 8 10 13 22 ?_
  decide +kernel

theorem step167620 : Forces 14 118 15 [1,3,13,11,0,9,10,12,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step177392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149492 : Forces 14 118 14 [1,3,13,11,0,9,10,12,8,6,0,5,2] [] Required := by
  refine advance 8 10 ?_ step167620
  decide +kernel

theorem step149493 : Forces 14 118 14 [1,3,0,11,13,9,10,12,8,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step149494 : Forces 14 118 14 [1,3,0,11,0,9,10,12,8,6,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step110781 : Forces 14 118 13 [1,3,0,11,0,9,10,12,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step149491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149492⟩, True.intro⟩, step149493⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110782 : Forces 14 118 13 [1,3,0,11,0,9,10,0,8,6,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step63722 : Forces 14 118 12 [1,3,0,11,0,9,10,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step110778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110779⟩, True.intro⟩, step110780⟩, True.intro⟩, True.intro⟩, step110781⟩, True.intro⟩, True.intro⟩, step110782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110783 : Forces 14 118 13 [1,3,0,0,11,9,10,0,8,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step149495 : Forces 14 118 14 [1,3,12,0,11,9,10,0,8,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step149496 : Forces 14 118 14 [1,3,12,13,11,9,10,0,8,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step185671 : Forces 14 118 18 [1,3,12,0,11,9,10,13,8,6,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185672 : Forces 14 118 18 [1,3,12,17,11,9,10,13,8,6,0,5,2] [] Required := by
  refine collision 3 6 6 10 37 ?_
  decide +kernel

theorem step185673 : Forces 14 118 18 [1,3,12,0,11,9,10,13,8,6,17,5,2] [] Required := by
  refine collision 4 7 9 13 30 ?_
  decide +kernel

theorem step183101 : Forces 14 118 17 [1,3,12,0,11,9,10,13,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step185671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177395 : Forces 14 118 16 [1,3,12,0,11,9,10,13,8,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step183101
  decide +kernel

theorem step167621 : Forces 14 118 15 [1,3,12,0,11,9,10,13,8,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step177395
  decide +kernel

theorem step149497 : Forces 14 118 14 [1,3,12,0,11,9,10,13,8,6,0,5,2] [] Required := by
  refine advance 8 10 ?_ step167621
  decide +kernel

theorem step149498 : Forces 14 118 14 [1,3,12,0,11,9,10,0,8,6,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step110784 : Forces 14 118 13 [1,3,12,0,11,9,10,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step149495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149496⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149497⟩, True.intro⟩, True.intro⟩, step149498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110785 : Forces 14 118 13 [1,3,0,12,11,9,10,0,8,6,0,5,2] [] Required := by
  refine priced 10000 [(270,p 0xd9ab50d5a4b94838a418420a34518828c2),(271,p 0xd9ab50d5a4a94838a418420a2c518828c2),(540,p 0x6cd5a86ad254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step110786 : Forces 14 118 13 [1,3,0,0,11,9,10,12,8,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step110787 : Forces 14 118 13 [1,3,0,0,11,9,10,0,8,6,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step63723 : Forces 14 118 12 [1,3,0,0,11,9,10,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step110783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110784⟩, step110785⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110786⟩, True.intro⟩, True.intro⟩, step110787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63724 : Forces 14 118 12 [1,3,0,0,0,9,10,11,8,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step63725 : Forces 14 118 12 [1,3,0,0,0,9,10,0,8,6,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step33265 : Forces 14 118 11 [1,3,0,0,0,9,10,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step63720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63721⟩, step63722⟩, step63723⟩, True.intro⟩, True.intro⟩, step63724⟩, True.intro⟩, True.intro⟩, step63725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63726 : Forces 14 118 12 [1,3,0,0,0,9,0,10,8,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a49cc44f34518828c2),(2,p 0x1b356a2641cc3cd24418820c2),(2,p 0x356b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step63727 : Forces 14 118 12 [1,3,11,0,0,9,0,10,8,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step110788 : Forces 14 118 13 [1,3,0,11,0,9,0,10,8,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step110789 : Forces 14 118 13 [1,3,12,11,0,9,0,10,8,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0a92730f18a40a51852882942),(2,p 0x739c294a)] ?_
  decide +kernel

theorem step110790 : Forces 14 118 13 [1,3,0,11,12,9,0,10,8,6,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step149499 : Forces 14 118 14 [1,3,0,11,0,9,12,10,8,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step149500 : Forces 14 118 14 [1,3,13,11,0,9,12,10,8,6,0,5,2] [] Required := by
  refine collision 2 4 7 10 24 ?_
  decide +kernel

theorem step149501 : Forces 14 118 14 [1,3,0,11,13,9,12,10,8,6,0,5,2] [] Required := by
  refine collision 3 5 7 10 24 ?_
  decide +kernel

theorem step149502 : Forces 14 118 14 [1,3,0,11,0,9,12,10,8,6,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step110791 : Forces 14 118 13 [1,3,0,11,0,9,12,10,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step149499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149500⟩, True.intro⟩, step149501⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110792 : Forces 14 118 13 [1,3,0,11,0,9,0,10,8,6,12,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step63728 : Forces 14 118 12 [1,3,0,11,0,9,0,10,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step110788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110789⟩, True.intro⟩, step110790⟩, True.intro⟩, step110791⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63729 : Forces 14 118 12 [1,3,0,0,11,9,0,10,8,6,0,5,2] [] Required := by
  refine priced 10001 [(455,p 0x366ad435691ab41528e612728f34618830c2),(454,p 0x366ad4356916b41524e610728d2c518828c2),(455,p 0x739c18c6)] ?_
  decide +kernel

theorem step63730 : Forces 14 118 12 [1,3,0,0,0,9,11,10,8,6,0,5,2] [] Required := by
  refine priced 50 [(2,p 0xd9ab50d5a45ad044f34518828c2),(3,p 0xd9ab50d5a45ad044d2c518828c2),(1,p 0x2c91c318818c2)] ?_
  decide +kernel

theorem step63731 : Forces 14 118 12 [1,3,0,0,0,9,0,10,8,6,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step33266 : Forces 14 118 11 [1,3,0,0,0,9,0,10,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step63726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63727⟩, step63728⟩, step63729⟩, True.intro⟩, step63730⟩, True.intro⟩, True.intro⟩, True.intro⟩, step63731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33267 : Forces 14 118 11 [1,3,0,0,0,9,0,0,8,6,10,5,2] [] Required := by
  refine priced 58 [(4,p 0xbaa49cc44f34518828c2),(2,p 0xaa641cc3cd24418820c2),(2,p 0x9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step17636 : Forces 14 118 10 [1,3,0,0,0,9,0,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step33261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33262⟩, step33263⟩, step33264⟩, True.intro⟩, step33265⟩, step33266⟩, True.intro⟩, True.intro⟩, step33267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33268 : Forces 14 118 11 [1,3,0,0,0,0,9,0,8,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b94839344f34518828c2),(2,p 0x6cd5a8a9283913cd24418820c2),(2,p 0xd5ac990838f3491c318818c2)] ?_
  decide +kernel

theorem step33269 : Forces 14 118 11 [1,3,10,0,0,0,9,0,8,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step33270 : Forces 14 118 11 [1,3,0,10,0,0,9,0,8,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c99e39482c518828c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step63732 : Forces 14 118 12 [1,3,0,0,10,0,9,0,8,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step63733 : Forces 14 118 12 [1,3,11,0,10,0,9,0,8,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step63734 : Forces 14 118 12 [1,3,0,11,10,0,9,0,8,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step110793 : Forces 14 118 13 [1,3,0,0,10,11,9,0,8,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step149503 : Forces 14 118 14 [1,3,12,0,10,11,9,0,8,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step149504 : Forces 14 118 14 [1,3,12,13,10,11,9,0,8,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step149505 : Forces 14 118 14 [1,3,12,0,10,11,9,13,8,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step149506 : Forces 14 118 14 [1,3,12,0,10,11,9,0,8,6,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step110794 : Forces 14 118 13 [1,3,12,0,10,11,9,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step149503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149504⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149505⟩, True.intro⟩, True.intro⟩, step149506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110795 : Forces 14 118 13 [1,3,0,12,10,11,9,0,8,6,0,5,2] [] Required := by
  refine priced 10000 [(270,p 0xd9ab50d5a4b94838a418420a34518828c2),(271,p 0xd9ab50d5a4a94838a418420a2c518828c2),(540,p 0x6cd5a86ad254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step110796 : Forces 14 118 13 [1,3,0,0,10,11,9,12,8,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step110797 : Forces 14 118 13 [1,3,0,0,10,11,9,0,8,6,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step63735 : Forces 14 118 12 [1,3,0,0,10,11,9,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step110793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110794⟩, step110795⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110796⟩, True.intro⟩, True.intro⟩, step110797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63736 : Forces 14 118 12 [1,3,0,0,10,0,9,11,8,6,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x1b356a1ab48b5a0a90628f2c518828c2),(527,p 0xd9ab50d5a4990628d2c518828c2),(526,p 0x631818c6)] ?_
  decide +kernel

theorem step63737 : Forces 14 118 12 [1,3,0,0,10,0,9,0,8,6,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step33271 : Forces 14 118 11 [1,3,0,0,10,0,9,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step63732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63733⟩, step63734⟩, True.intro⟩, step63735⟩, True.intro⟩, step63736⟩, True.intro⟩, True.intro⟩, step63737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63738 : Forces 14 118 12 [1,3,0,0,0,10,9,0,8,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step63739 : Forces 14 118 12 [1,3,11,0,0,10,9,0,8,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step110798 : Forces 14 118 13 [1,3,0,11,0,10,9,0,8,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step110799 : Forces 14 118 13 [1,3,12,11,0,10,9,0,8,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1b356a1ab495290712830f18a40a51852882942),(1,p 0x8420294a)] ?_
  decide +kernel

theorem step110800 : Forces 14 118 13 [1,3,0,11,12,10,9,0,8,6,0,5,2] [] Required := by
  refine priced 10000 [(270,p 0xd9ab50d5a4b94838a418420a34518828c2),(271,p 0xd9ab50d5a4a94838a418420a2c518828c2),(540,p 0x6cd5a86ad254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step110801 : Forces 14 118 13 [1,3,0,11,0,10,9,12,8,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad22d682239482c518828c2)] ?_
  decide +kernel

theorem step110802 : Forces 14 118 13 [1,3,0,11,0,10,9,0,8,6,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step63740 : Forces 14 118 12 [1,3,0,11,0,10,9,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step110798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110799⟩, True.intro⟩, step110800⟩, True.intro⟩, True.intro⟩, step110801⟩, True.intro⟩, True.intro⟩, step110802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110803 : Forces 14 118 13 [1,3,0,0,11,10,9,0,8,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step149507 : Forces 14 118 14 [1,3,12,0,11,10,9,0,8,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step149508 : Forces 14 118 14 [1,3,12,13,11,10,9,0,8,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step149509 : Forces 14 118 14 [1,3,12,0,11,10,9,13,8,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step149510 : Forces 14 118 14 [1,3,12,0,11,10,9,0,8,6,13,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step110804 : Forces 14 118 13 [1,3,12,0,11,10,9,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step149507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149508⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149509⟩, True.intro⟩, True.intro⟩, step149510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110805 : Forces 14 118 13 [1,3,0,12,11,10,9,0,8,6,0,5,2] [] Required := by
  refine priced 10000 [(270,p 0xd9ab50d5a4b94838a418420a34518828c2),(271,p 0xd9ab50d5a4a94838a418420a2c518828c2),(540,p 0x6cd5a86ad254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step110806 : Forces 14 118 13 [1,3,0,0,11,10,9,12,8,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step110807 : Forces 14 118 13 [1,3,0,0,11,10,9,0,8,6,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step63741 : Forces 14 118 12 [1,3,0,0,11,10,9,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step110803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110804⟩, step110805⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110806⟩, True.intro⟩, True.intro⟩, step110807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63742 : Forces 14 118 12 [1,3,0,0,0,10,9,11,8,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step63743 : Forces 14 118 12 [1,3,0,0,0,10,9,0,8,6,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step33272 : Forces 14 118 11 [1,3,0,0,0,10,9,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step63738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63739⟩, step63740⟩, step63741⟩, True.intro⟩, True.intro⟩, step63742⟩, True.intro⟩, True.intro⟩, step63743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33273 : Forces 14 118 11 [1,3,0,0,0,0,9,10,8,6,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x366ad4356916b41544f2c518828c2),(333,p 0x366ad4356916b41544d2c518828c2),(333,p 0xd2c91c318818c2)] ?_
  decide +kernel

theorem step33274 : Forces 14 118 11 [1,3,0,0,0,0,9,0,8,6,10,5,2] [] Required := by
  refine priced 58 [(4,p 0xb94839344f34518828c2),(2,p 0xa9283913cd24418820c2),(2,p 0x990838f3491c318818c2)] ?_
  decide +kernel

theorem step17637 : Forces 14 118 10 [1,3,0,0,0,0,9,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step33268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33269⟩, step33270⟩, step33271⟩, step33272⟩, True.intro⟩, step33273⟩, True.intro⟩, True.intro⟩, step33274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17638 : Forces 14 118 10 [1,3,0,0,0,0,0,9,8,6,0,5,2] [] Required := by
  refine priced 9996 [(288,p 0xd9ab50d5a46ad05554cf34618830c2),(65,p 0xd9ab50d5a46ad055544d2c518828c2),(512,p 0xd9ab50d5a45ad055544d2c518828c2),(64,p 0xd9ab50d5a45ad05533cd2c518828c2),(257,p 0x3cd2c91c318818c2)] ?_
  decide +kernel

theorem step17639 : Forces 14 118 10 [1,3,0,0,0,0,0,0,8,6,9,5,2] [] Required := by
  refine collision 8 10 10 12 14 ?_
  decide +kernel

theorem step8422 : Forces 14 118 9 [1,3,0,0,0,0,0,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step17632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17633⟩, step17634⟩, step17635⟩, step17636⟩, step17637⟩, step17638⟩, True.intro⟩, True.intro⟩, step17639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8423 : Forces 14 118 9 [1,3,0,0,0,0,0,0,0,6,8,5,2] [] Required := by
  refine priced 10000 [(476,p 0x6db55144f2c518828c2),(1429,p 0x55344f34b24318818c2),(476,p 0x111ce7162108)] ?_
  decide +kernel

theorem step1539 : Forces 14 118 7 [1,3,0,0,0,0,0,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x2a9a279a59218c6)] ?_
  decide +kernel

theorem step325 : Forces 14 118 5 [1,0,3,0,0,0,0,0,0,0,0,0,2] [4] Required := by
  refine priced 58 [(4,p 0x1b6db6d755344f1883162882),(2,p 0x1b6db5554d13cd1083122082),(2,p 0x6db5534d13cd10840e1882),(3,p 0x358c0a1082)] ?_
  decide +kernel

theorem step326 : Forces 14 118 5 [1,4,3,0,0,0,0,0,0,0,0,0,2] [] Required := by
  refine priced 10004 [(76,p 0xdb6db6baaaa678e41862083102),(76,p 0xdb6db6baa9a268c41862083102),(113,p 0xdb6daeaa69a268c41852082902),(114,p 0xdb6daeaa689e68a41852082902),(757,p 0xdb6caeaa689e58a41842082102),(38,p 0xdb6baaaa689e58841842082102),(228,p 0xdb6baa9a279a58841842082102),(1287,p 0x36baa9a279a294a)] ?_
  decide +kernel

theorem step327 : Forces 14 118 5 [1,0,3,4,0,0,0,0,0,0,0,0,2] [] Required := by
  refine priced 9998 [(28,p 0xdb6db6baa9a239481ca31a3082),(411,p 0xdb6db6baa9a2394818a3162882),(28,p 0xdb6db6aa699e394818a3162882),(369,p 0xdb6daeaa689e314818a3122082),(14,p 0xdb6daaaa689e314814a3122082),(184,p 0xdb6caaaa689a314814a3122082),(14,p 0x6db65555344d18a4122082),(170,p 0x6db6554d344d18a4122082),(198,p 0x6db5554d344b14a4122082),(85,p 0x1b6d55513cf14a5122082)] ?_
  decide +kernel

end Pure14L118
