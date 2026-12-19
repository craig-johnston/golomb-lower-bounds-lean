import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28376 : Forces 14 118 11 [1,3,0,0,0,5,0,0,9,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step28377 : Forces 14 118 11 [1,3,10,0,0,5,0,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step52449 : Forces 14 118 12 [1,3,0,10,0,5,0,0,9,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step52450 : Forces 14 118 12 [1,3,11,10,0,5,0,0,9,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step91633 : Forces 14 118 13 [1,3,0,10,11,5,0,0,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step91634 : Forces 14 118 13 [1,3,12,10,11,5,0,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step162004 : Forces 14 118 15 [1,3,0,10,11,5,12,0,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step162005 : Forces 14 118 15 [1,3,14,10,11,5,12,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step162006 : Forces 14 118 15 [1,3,0,10,11,5,12,14,9,0,7,6,2] [] Required := by
  refine collision 3 6 6 8 26 ?_
  decide +kernel

theorem step162007 : Forces 14 118 15 [1,3,0,10,11,5,12,0,9,14,7,6,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step135341 : Forces 14 118 14 [1,3,0,10,11,5,12,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step162004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162005⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162006⟩, True.intro⟩, step162007⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91635 : Forces 14 118 13 [1,3,0,10,11,5,12,0,9,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step135341
  decide +kernel

theorem step91636 : Forces 14 118 13 [1,3,0,10,11,5,0,12,9,0,7,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step91637 : Forces 14 118 13 [1,3,0,10,11,5,0,0,9,12,7,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step52451 : Forces 14 118 12 [1,3,0,10,11,5,0,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step91633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91634⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91635⟩, step91636⟩, True.intro⟩, step91637⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91638 : Forces 14 118 13 [1,3,0,10,0,5,11,0,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step91639 : Forces 14 118 13 [1,3,12,10,0,5,11,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step162008 : Forces 14 118 15 [1,3,0,10,12,5,11,0,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step162009 : Forces 14 118 15 [1,3,14,10,12,5,11,0,9,0,7,6,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step186464 : Forces 14 118 19 [1,3,0,10,12,5,11,14,9,0,7,6,2] [18] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step186465 : Forces 14 118 19 [1,3,18,10,12,5,11,14,9,0,7,6,2] [] Required := by
  refine collision 2 4 4 7 28 ?_
  decide +kernel

theorem step186466 : Forces 14 118 19 [1,3,0,10,12,5,11,14,9,18,7,6,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step185069 : Forces 14 118 18 [1,3,0,10,12,5,11,14,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step186464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186465⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186466⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181097 : Forces 14 118 17 [1,3,0,10,12,5,11,14,9,0,7,6,2] [] Required := by
  refine advance 4 6 ?_ step185069
  decide +kernel

theorem step174260 : Forces 14 118 16 [1,3,0,10,12,5,11,14,9,0,7,6,2] [] Required := by
  refine advance 5 7 ?_ step181097
  decide +kernel

theorem step162010 : Forces 14 118 15 [1,3,0,10,12,5,11,14,9,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174260
  decide +kernel

theorem step162011 : Forces 14 118 15 [1,3,0,10,12,5,11,0,9,14,7,6,2] [] Required := by
  refine collision 3 6 9 12 27 ?_
  decide +kernel

theorem step135342 : Forces 14 118 14 [1,3,0,10,12,5,11,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step162008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162009⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162010⟩, True.intro⟩, step162011⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91640 : Forces 14 118 13 [1,3,0,10,12,5,11,0,9,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step135342
  decide +kernel

theorem step162012 : Forces 14 118 15 [1,3,0,10,0,5,11,12,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step162013 : Forces 14 118 15 [1,3,14,10,0,5,11,12,9,0,7,6,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step185070 : Forces 14 118 18 [1,3,0,10,14,5,11,12,9,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185071 : Forces 14 118 18 [1,3,17,10,14,5,11,12,9,0,7,6,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step185072 : Forces 14 118 18 [1,3,0,10,14,5,11,12,9,17,7,6,2] [] Required := by
  refine collision 6 9 9 13 32 ?_
  decide +kernel

theorem step181098 : Forces 14 118 17 [1,3,0,10,14,5,11,12,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step185070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185072⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174261 : Forces 14 118 16 [1,3,0,10,14,5,11,12,9,0,7,6,2] [] Required := by
  refine advance 5 7 ?_ step181098
  decide +kernel

theorem step162014 : Forces 14 118 15 [1,3,0,10,14,5,11,12,9,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174261
  decide +kernel

theorem step162015 : Forces 14 118 15 [1,3,0,10,0,5,11,12,9,14,7,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step135343 : Forces 14 118 14 [1,3,0,10,0,5,11,12,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step162012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162013⟩, True.intro⟩, step162014⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162015⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91641 : Forces 14 118 13 [1,3,0,10,0,5,11,12,9,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step135343
  decide +kernel

theorem step91642 : Forces 14 118 13 [1,3,0,10,0,5,11,0,9,12,7,6,2] [] Required := by
  refine priced 9999 [(690,p 0x2a4a0e25061e39482c418820c2),(689,p 0x2a4a0e25061e314824418820c2),(345,p 0x8420314a1c318818c2)] ?_
  decide +kernel

theorem step52452 : Forces 14 118 12 [1,3,0,10,0,5,11,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step91638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91639⟩, True.intro⟩, step91640⟩, True.intro⟩, True.intro⟩, step91641⟩, True.intro⟩, step91642⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91643 : Forces 14 118 13 [1,3,0,10,0,5,0,11,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step91644 : Forces 14 118 13 [1,3,12,10,0,5,0,11,9,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step162016 : Forces 14 118 15 [1,3,0,10,12,5,0,11,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step162017 : Forces 14 118 15 [1,3,14,10,12,5,0,11,9,0,7,6,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step181099 : Forces 14 118 17 [1,3,0,10,12,5,14,11,9,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181100 : Forces 14 118 17 [1,3,16,10,12,5,14,11,9,0,7,6,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step181101 : Forces 14 118 17 [1,3,0,10,12,5,14,11,9,16,7,6,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step174262 : Forces 14 118 16 [1,3,0,10,12,5,14,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step181099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181100⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181101⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162018 : Forces 14 118 15 [1,3,0,10,12,5,14,11,9,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174262
  decide +kernel

theorem step162019 : Forces 14 118 15 [1,3,0,10,12,5,0,11,9,14,7,6,2] [] Required := by
  refine collision 3 6 9 12 27 ?_
  decide +kernel

theorem step135344 : Forces 14 118 14 [1,3,0,10,12,5,0,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step162016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162017⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162018⟩, True.intro⟩, True.intro⟩, step162019⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91645 : Forces 14 118 13 [1,3,0,10,12,5,0,11,9,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step135344
  decide +kernel

theorem step162020 : Forces 14 118 15 [1,3,0,10,0,5,12,11,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step162021 : Forces 14 118 15 [1,3,14,10,0,5,12,11,9,0,7,6,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step181102 : Forces 14 118 17 [1,3,0,10,14,5,12,11,9,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181103 : Forces 14 118 17 [1,3,16,10,14,5,12,11,9,0,7,6,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step181104 : Forces 14 118 17 [1,3,0,10,14,5,12,11,9,16,7,6,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step174263 : Forces 14 118 16 [1,3,0,10,14,5,12,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step181102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181103⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181104⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162022 : Forces 14 118 15 [1,3,0,10,14,5,12,11,9,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174263
  decide +kernel

theorem step162023 : Forces 14 118 15 [1,3,0,10,0,5,12,11,9,14,7,6,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step135345 : Forces 14 118 14 [1,3,0,10,0,5,12,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step162020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162021⟩, True.intro⟩, step162022⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162023⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91646 : Forces 14 118 13 [1,3,0,10,0,5,12,11,9,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step135345
  decide +kernel

theorem step91647 : Forces 14 118 13 [1,3,0,10,0,5,0,11,9,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step52453 : Forces 14 118 12 [1,3,0,10,0,5,0,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step91643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91644⟩, True.intro⟩, step91645⟩, True.intro⟩, step91646⟩, True.intro⟩, True.intro⟩, step91647⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52454 : Forces 14 118 12 [1,3,0,10,0,5,0,0,9,11,7,6,2] [] Required := by
  refine priced 6 [(1,p 0x55320e61e314824418820c2)] ?_
  decide +kernel

theorem step28378 : Forces 14 118 11 [1,3,0,10,0,5,0,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step52449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52450⟩, True.intro⟩, step52451⟩, True.intro⟩, step52452⟩, step52453⟩, True.intro⟩, step52454⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28379 : Forces 14 118 11 [1,3,0,0,10,5,0,0,9,0,7,6,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step28380 : Forces 14 118 11 [1,3,0,0,0,5,10,0,9,0,7,6,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step52455 : Forces 14 118 12 [1,3,0,0,0,5,0,10,9,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step52456 : Forces 14 118 12 [1,3,11,0,0,5,0,10,9,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step91648 : Forces 14 118 13 [1,3,0,11,0,5,0,10,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step91649 : Forces 14 118 13 [1,3,12,11,0,5,0,10,9,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step162024 : Forces 14 118 15 [1,3,0,11,12,5,0,10,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step162025 : Forces 14 118 15 [1,3,14,11,12,5,0,10,9,0,7,6,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step162026 : Forces 14 118 15 [1,3,0,11,12,5,14,10,9,0,7,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step162027 : Forces 14 118 15 [1,3,0,11,12,5,0,10,9,14,7,6,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step135346 : Forces 14 118 14 [1,3,0,11,12,5,0,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step162024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162025⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162026⟩, True.intro⟩, True.intro⟩, step162027⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91650 : Forces 14 118 13 [1,3,0,11,12,5,0,10,9,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step135346
  decide +kernel

theorem step162028 : Forces 14 118 15 [1,3,0,11,0,5,12,10,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step162029 : Forces 14 118 15 [1,3,14,11,0,5,12,10,9,0,7,6,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step162030 : Forces 14 118 15 [1,3,0,11,14,5,12,10,9,0,7,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step162031 : Forces 14 118 15 [1,3,0,11,0,5,12,10,9,14,7,6,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step135347 : Forces 14 118 14 [1,3,0,11,0,5,12,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step162028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162029⟩, True.intro⟩, step162030⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162031⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91651 : Forces 14 118 13 [1,3,0,11,0,5,12,10,9,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step135347
  decide +kernel

theorem step91652 : Forces 14 118 13 [1,3,0,11,0,5,0,10,9,12,7,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step52457 : Forces 14 118 12 [1,3,0,11,0,5,0,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step91648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91649⟩, True.intro⟩, step91650⟩, True.intro⟩, step91651⟩, True.intro⟩, True.intro⟩, step91652⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91653 : Forces 14 118 13 [1,3,0,0,11,5,0,10,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step91654 : Forces 14 118 13 [1,3,12,0,11,5,0,10,9,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step162032 : Forces 14 118 15 [1,3,0,12,11,5,0,10,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step162033 : Forces 14 118 15 [1,3,14,12,11,5,0,10,9,0,7,6,2] [] Required := by
  refine priced 10004 [(667,p 0xd9aa48d520992730839439c8),(2000,p 0x294a1e39cc)] ?_
  decide +kernel

theorem step162034 : Forces 14 118 15 [1,3,0,12,11,5,14,10,9,0,7,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step162035 : Forces 14 118 15 [1,3,0,12,11,5,0,10,9,14,7,6,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step135348 : Forces 14 118 14 [1,3,0,12,11,5,0,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step162032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162033⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162034⟩, True.intro⟩, True.intro⟩, step162035⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91655 : Forces 14 118 13 [1,3,0,12,11,5,0,10,9,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step135348
  decide +kernel

theorem step91656 : Forces 14 118 13 [1,3,0,0,11,5,12,10,9,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x294a1218c6)] ?_
  decide +kernel

theorem step91657 : Forces 14 118 13 [1,3,0,0,11,5,0,10,9,12,7,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step52458 : Forces 14 118 12 [1,3,0,0,11,5,0,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step91653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91654⟩, step91655⟩, True.intro⟩, True.intro⟩, step91656⟩, True.intro⟩, True.intro⟩, step91657⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91658 : Forces 14 118 13 [1,3,0,0,0,5,11,10,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e44f34518828c2),(2,p 0x6ca52452903cd24418820c2),(2,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step91659 : Forces 14 118 13 [1,3,12,0,0,5,11,10,9,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step162036 : Forces 14 118 15 [1,3,0,12,0,5,11,10,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step162037 : Forces 14 118 15 [1,3,14,12,0,5,11,10,9,0,7,6,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step162038 : Forces 14 118 15 [1,3,0,12,14,5,11,10,9,0,7,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step162039 : Forces 14 118 15 [1,3,0,12,0,5,11,10,9,14,7,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step135349 : Forces 14 118 14 [1,3,0,12,0,5,11,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step162036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162037⟩, True.intro⟩, step162038⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91660 : Forces 14 118 13 [1,3,0,12,0,5,11,10,9,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step135349
  decide +kernel

theorem step91661 : Forces 14 118 13 [1,3,0,0,12,5,11,10,9,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x294a1218c6)] ?_
  decide +kernel

theorem step91662 : Forces 14 118 13 [1,3,0,0,0,5,11,10,9,12,7,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step52459 : Forces 14 118 12 [1,3,0,0,0,5,11,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step91658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91659⟩, step91660⟩, step91661⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91662⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52460 : Forces 14 118 12 [1,3,0,0,0,5,0,10,9,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step28381 : Forces 14 118 11 [1,3,0,0,0,5,0,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step52455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52456⟩, step52457⟩, step52458⟩, True.intro⟩, step52459⟩, True.intro⟩, True.intro⟩, step52460⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28382 : Forces 14 118 11 [1,3,0,0,0,5,0,0,9,10,7,6,2] [] Required := by
  refine priced 58 [(4,p 0xbaa49cc44f34518828c2),(2,p 0xaa641cc3cd24418820c2),(2,p 0x9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step14966 : Forces 14 118 10 [1,3,0,0,0,5,0,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step28376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28377⟩, step28378⟩, step28379⟩, True.intro⟩, step28380⟩, step28381⟩, True.intro⟩, step28382⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14967 : Forces 14 118 10 [1,3,0,0,0,5,0,0,0,9,7,6,2] [] Required := by
  refine priced 100 [(2,p 0x36aa641cc3cd24418820c2),(3,p 0x36aa241cc3cd24418820c2),(2,p 0x2eaa241cc3cd24418820c2),(1,p 0x2e9a241cc3cd24418820c2),(8,p 0x2e9a241cc3cd24318818c2),(3,p 0x2e9a241cc34d24318818c2),(1,p 0x2a9a241cc34d24318818c2),(1,p 0x2a89e39cc34d24318818c2)] ?_
  decide +kernel

theorem step1480 : Forces 14 118 7 [1,3,0,0,0,0,5,0,0,0,0,0,2] [6] Required := by
  refine priced 58 [(4,p 0xdb6db6b94839344f34518828c2),(2,p 0xdb6daaa9283913cd24418820c2),(2,p 0xdb6aa6990838f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step1481 : Forces 14 118 7 [1,3,6,0,0,0,5,0,0,0,0,0,2] [] Required := by
  refine priced 10000 [(208,p 0x6db6db5ca41c9a278c41852082902),(209,p 0x6db6d754a41c9a258a41852082902),(416,p 0x6db6d754941c89e58a41852082902),(417,p 0x6db5d74c941c89e58841842082102),(625,p 0x1b5d54c84207962108),(208,p 0x6d755321081e294a),(625,p 0x6d755321081a294a)] ?_
  decide +kernel

theorem step3147 : Forces 14 118 8 [1,3,0,6,0,0,5,0,0,0,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db6db5ca41c9a2394834518828c2),(2,p 0x6db6d554941c89e314824418820c2),(2,p 0x1b6d54d321071e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step3148 : Forces 14 118 8 [1,3,7,6,0,0,5,0,0,0,0,0,2] [] Required := by
  refine priced 10001 [(376,p 0x36db6dae520e4d11ca40a51852882942),(422,p 0x36db6caa520e4d11ca40a51852882942),(94,p 0x6db6d74c941c89e3148),(235,p 0x6db6554c941c89e2948),(141,p 0x1b6d7553210722394a),(47,p 0x1b6d54d321071e314a),(93,p 0x6db55321081e294a),(47,p 0xc96b5894a4318c),(1127,p 0x6318)] ?_
  decide +kernel

theorem step3149 : Forces 14 118 8 [1,3,0,6,7,0,5,0,0,0,0,0,2] [] Required := by
  refine priced 49 [(1,p 0x36db6dae520e4c8314418834518828c2),(3,p 0x36db6dae520e4c8314398834518828c2),(1,p 0x36db6aa64a0e44831439882c518828c2),(1,p 0x1b2d6b264210)] ?_
  decide +kernel

theorem step3150 : Forces 14 118 8 [1,3,0,6,0,7,5,0,0,0,0,0,2] [] Required := by
  refine priced 10002 [(59,p 0x36db6dae520e29062239483c618830c2),(119,p 0x36db6daa4a0e25062239483c618830c2),(59,p 0x36db6daa4a0e250622394834518828c2),(946,p 0x36db6baa4a0e25061e394824418820c2),(119,p 0x36db6aaa4a0e21061e314824418820c2),(118,p 0x36daeaa64a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step7195 : Forces 14 118 9 [1,3,0,6,0,0,5,7,0,0,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36db6d96940a49c9a2394834518828c2),(2,p 0x36db6a94940949c89e314824418820c2),(2,p 0x6db55325281e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step7196 : Forces 14 118 9 [1,3,8,6,0,0,5,7,0,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step7197 : Forces 14 118 9 [1,3,0,6,8,0,5,7,0,0,0,0,2] [] Required := by
  refine priced 10002 [(170,p 0x1b6db6cb4a0524e4c8314418834518828c2),(625,p 0x1b6db6cb4a0524e4c8314398834518828c2),(171,p 0x1b6db54a4a04a4e4c831439882c518828c2),(57,p 0x1b6d95494a04a4e44731431882c518828c2)] ?_
  decide +kernel

theorem step7198 : Forces 14 118 9 [1,3,0,6,0,8,5,7,0,0,0,0,2] [] Required := by
  refine priced 9999 [(122,p 0x1b6db6cb4a0524e292622414834518828c2),(488,p 0x1b6db5ca4a04a4e252622394824418820c2),(244,p 0x1b6db54a4a04a4e25261e394824418820c2),(487,p 0xdb6daa525025271e314824418820c2),(244,p 0xdb6baa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step7199 : Forces 14 118 9 [1,3,0,6,0,0,5,7,8,0,0,0,2] [] Required := by
  refine priced 10004 [(76,p 0x1b6db354916a40b51c9a641482c518828c2),(606,p 0x1b6db354916a40a51c9a641482c518828c2),(76,p 0x1b6db354916a40a51c9a239482c518828c2),(530,p 0x6db5ca524896294824418820c2),(227,p 0x6cb5ac318c)] ?_
  decide +kernel

theorem step7200 : Forces 14 118 9 [1,3,0,6,0,0,5,7,0,8,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x1b6cd5a8d96940a49c9a2394834518828c2),(1,p 0x1b6cd5a8a94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step7201 : Forces 14 118 9 [1,3,0,6,0,0,5,7,0,0,8,0,2] [] Required := by
  refine priced 10001 [(167,p 0x1b358b36d96940b49c9a241482c518828c2),(500,p 0x1b358b36c96940a49c9a241482c518828c2),(333,p 0x1b358b36a94940949c89e314824418820c2),(333,p 0x1b358b2ea92940949c89a294824418820c2)] ?_
  decide +kernel

theorem step14968 : Forces 14 118 10 [1,3,0,6,0,0,5,7,0,0,0,8,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step14969 : Forces 14 118 10 [1,3,9,6,0,0,5,7,0,0,0,8,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step14970 : Forces 14 118 10 [1,3,0,6,9,0,5,7,0,0,0,8,2] [] Required := by
  refine priced 9999 [(370,p 0x6db6cb4a0524e4c831441882c518828c2),(371,p 0x6db6ca4a04a4e4c831439882c518828c2),(370,p 0x6db5ca4a04a4e44831439882c518828c2),(370,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step14971 : Forces 14 118 10 [1,3,0,6,0,9,5,7,0,0,0,8,2] [] Required := by
  refine priced 10002 [(521,p 0x6db5ca4a0524e252622394824418820c2),(312,p 0x6db54a4a04a4e252622394824418820c2),(105,p 0x6db54a4a04a4e25261e314824418820c2),(312,p 0x36daa525025271e314824418820c2),(104,p 0x36caa525025271e314824418820c2),(313,p 0x36baa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step14972 : Forces 14 118 10 [1,3,0,6,0,0,5,7,9,0,0,8,2] [] Required := by
  refine priced 9999 [(769,p 0x6db354916a40a51c9a241482c518828c2),(513,p 0x1b5ca52489a294824418820c2),(256,p 0xb5ac318c)] ?_
  decide +kernel

theorem step14973 : Forces 14 118 10 [1,3,0,6,0,0,5,7,0,9,0,8,2] [] Required := by
  refine priced 10000 [(270,p 0x6cd5a8d96940b49c9a241482c518828c2),(271,p 0x6cd5a8b94940a49c9a239482c518828c2),(270,p 0x6cd5a8b94940a49c89e31482c418820c2),(540,p 0x6cd5a8a94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step52461 : Forces 14 118 12 [1,3,0,6,0,0,5,7,0,0,9,8,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step52462 : Forces 14 118 12 [1,3,11,6,0,0,5,7,0,0,9,8,2] [] Required := by
  refine collision 2 4 10 12 17 ?_
  decide +kernel

theorem step52463 : Forces 14 118 12 [1,3,0,6,11,0,5,7,0,0,9,8,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step52464 : Forces 14 118 12 [1,3,0,6,0,11,5,7,0,0,9,8,2] [] Required := by
  refine priced 10002 [(833,p 0x1b5ca4a04a4e252622394824418820c2),(417,p 0x1b54a4a04a4e25261e314824418820c2),(417,p 0xcaa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step52465 : Forces 14 118 12 [1,3,0,6,0,0,5,7,11,0,9,8,2] [] Required := by
  refine priced 9999 [(769,p 0x1b354916a40a51c9a241482c518828c2),(513,p 0x5ca52489a294824418820c2)] ?_
  decide +kernel

theorem step52466 : Forces 14 118 12 [1,3,0,6,0,0,5,7,0,11,9,8,2] [] Required := by
  refine priced 10003 [(278,p 0xd96940b49c9a241482c518828c2),(278,p 0xc96940a49c8a239482c518828c2),(833,p 0xa94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step28383 : Forces 14 118 11 [1,3,0,6,0,0,5,7,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step52461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52462⟩, True.intro⟩, step52463⟩, step52464⟩, True.intro⟩, True.intro⟩, step52465⟩, step52466⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14974 : Forces 14 118 10 [1,3,0,6,0,0,5,7,0,0,9,8,2] [] Required := by
  refine advance 11 13 ?_ step28383
  decide +kernel

theorem step7202 : Forces 14 118 9 [1,3,0,6,0,0,5,7,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step14968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14969⟩, True.intro⟩, step14970⟩, step14971⟩, True.intro⟩, True.intro⟩, step14972⟩, step14973⟩, step14974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3151 : Forces 14 118 8 [1,3,0,6,0,0,5,7,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step7195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7196⟩, True.intro⟩, step7197⟩, step7198⟩, True.intro⟩, True.intro⟩, step7199⟩, step7200⟩, step7201⟩, step7202⟩, True.intro⟩
  decide +kernel

theorem step7203 : Forces 14 118 9 [1,3,0,6,0,0,5,0,7,0,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36db66a925ca41c9a2394834518828c2),(2,p 0x36db6529254941c89e314824418820c2),(2,p 0x36d94a51321071e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step7204 : Forces 14 118 9 [1,3,8,6,0,0,5,0,7,0,0,0,2] [] Required := by
  refine priced 10001 [(376,p 0x1b6db35492e520e4d11ca40a51852882942),(422,p 0x1b6db31492a520e4d11ca40a51852882942),(94,p 0x36db65a924c941c89e3148),(235,p 0x36db252924c941c89e2948),(141,p 0xdb6b94a493210722394a),(47,p 0x36d94a51321071e314a),(93,p 0xdb6529421081e294a),(47,p 0x64b5ac318c),(1127,p 0x6318)] ?_
  decide +kernel

theorem step7205 : Forces 14 118 9 [1,3,0,6,8,0,5,0,7,0,0,0,2] [] Required := by
  refine priced 10005 [(118,p 0x1b6db35492e520e4c931441883c718838c2),(788,p 0x1b6db35492e520e4c8314398834518828c2),(39,p 0x36d94a51325071e318a2c518828c2)] ?_
  decide +kernel

theorem step7206 : Forces 14 118 9 [1,3,0,6,0,8,5,0,7,0,0,0,2] [] Required := by
  refine priced 7 [(1,p 0x1b6db2d492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step7207 : Forces 14 118 9 [1,3,0,6,0,0,5,8,7,0,0,0,2] [] Required := by
  refine priced 10004 [(76,p 0x1b6db354916a40b51c9a641482c518828c2),(606,p 0x1b6db354916a40a51c9a641482c518828c2),(76,p 0x1b6db354916a40a51c9a239482c518828c2),(530,p 0x6db5ca524896294824418820c2),(227,p 0x6cb5ac318c)] ?_
  decide +kernel

theorem step7208 : Forces 14 118 9 [1,3,0,6,0,0,5,0,7,8,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x1b6cd5a86ad25ca41c9a2394834518828c2),(1,p 0xdb66ad454941c89e314824418820c2)] ?_
  decide +kernel

theorem step14975 : Forces 14 118 10 [1,3,0,6,0,0,5,0,7,0,8,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a925ca41c9a2394834518828c2),(2,p 0x1b358b36529254941c89e314824418820c2),(2,p 0x1b358b14a51321071e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step14976 : Forces 14 118 10 [1,3,9,6,0,0,5,0,7,0,8,0,2] [] Required := by
  refine priced 10001 [(376,p 0xd9ac59b35492e520e4d11ca40a51852882942),(422,p 0xd9ac59b31492a520e4d11ca40a51852882942),(94,p 0x1b358b365a924c941c89e3148),(235,p 0x1b358b3252924c941c89e2948),(141,p 0x6cd62cb94a493210722394a),(47,p 0x1b358b14a51321071e314a),(93,p 0x6cd62c529421081e294a),(47,p 0xc630318c),(1127,p 0x6318)] ?_
  decide +kernel

theorem step14977 : Forces 14 118 10 [1,3,0,6,9,0,5,0,7,0,8,0,2] [] Required := by
  refine priced 10001 [(56,p 0xd9ac59b35492e520e4c931441883c718838c2),(56,p 0xd9ac59b35492e520e4c831439883c618830c2),(731,p 0xd9ac59b35492e520e4c8314398834518828c2),(56,p 0xd9ac59b35492a4a0e4c8314398834518828c2),(56,p 0xd9ac5972d49264a0e447314398834518828c2)] ?_
  decide +kernel

theorem step14978 : Forces 14 118 10 [1,3,0,6,0,9,5,0,7,0,8,0,2] [] Required := by
  refine priced 10002 [(476,p 0xd9ac59b35492a520e25062239482c518828c2),(238,p 0xd9ac59b2d492a4a0e25061e394824418820c2),(238,p 0xd9ac5992d49264a0e25061e394824418820c2),(238,p 0xd9ac5992d49264a0e25061e314824418820c2),(239,p 0xd9ac5992d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step14979 : Forces 14 118 10 [1,3,0,6,0,0,5,9,7,0,8,0,2] [] Required := by
  refine priced 9999 [(769,p 0xd9ac59b354916a40a51c9a241482c518828c2),(513,p 0x366b165ca52489a294824418820c2),(256,p 0xc630318c)] ?_
  decide +kernel

theorem step14980 : Forces 14 118 10 [1,3,0,6,0,0,5,0,7,9,8,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac58d6286b125ca41c9a2394834518828c2),(2,p 0x6cd62c6b1454941c89e314824418820c2),(2,p 0xd9ac59321071e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step28384 : Forces 14 118 11 [1,3,0,6,0,0,5,0,7,0,8,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step28385 : Forces 14 118 11 [1,3,10,6,0,0,5,0,7,0,8,9,2] [] Required := by
  refine collision 1 4 10 13 19 ?_
  decide +kernel

theorem step28386 : Forces 14 118 11 [1,3,0,6,10,0,5,0,7,0,8,9,2] [] Required := by
  refine priced 10001 [(167,p 0x1b35492e520e4c9314418834618830c2),(500,p 0x1b35492e520e4c8314398834518828c2),(166,p 0x1b35492a4a0e4c831439882c518828c2),(167,p 0x1b2d492a4a0e44731439882c518828c2),(667,p 0x4210)] ?_
  decide +kernel

theorem step28387 : Forces 14 118 11 [1,3,0,6,0,10,5,0,7,0,8,9,2] [] Required := by
  refine priced 6 [(1,p 0x1b2d49264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step28388 : Forces 14 118 11 [1,3,0,6,0,0,5,10,7,0,8,9,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step28389 : Forces 14 118 11 [1,3,0,6,0,0,5,0,7,10,8,9,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step14981 : Forces 14 118 10 [1,3,0,6,0,0,5,0,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step28384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28385⟩, True.intro⟩, step28386⟩, step28387⟩, True.intro⟩, step28388⟩, True.intro⟩, step28389⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7209 : Forces 14 118 9 [1,3,0,6,0,0,5,0,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step14975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14976⟩, True.intro⟩, step14977⟩, step14978⟩, True.intro⟩, step14979⟩, True.intro⟩, step14980⟩, True.intro⟩, step14981⟩, True.intro⟩
  decide +kernel

theorem step14982 : Forces 14 118 10 [1,3,0,6,0,0,5,0,7,0,0,8,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step14983 : Forces 14 118 10 [1,3,9,6,0,0,5,0,7,0,0,8,2] [] Required := by
  refine priced 10001 [(714,p 0x6db35492a520e4d11ca40a51852882942),(715,p 0xdb252924c941c89e2948)] ?_
  decide +kernel

theorem step14984 : Forces 14 118 10 [1,3,0,6,9,0,5,0,7,0,0,8,2] [] Required := by
  refine priced 9999 [(370,p 0x6db35492e520e4c831441882c518828c2),(371,p 0x6db35492a4a0e4c831439882c518828c2),(370,p 0x6db2d492a4a0e44831439882c518828c2),(370,p 0xb5ac4210)] ?_
  decide +kernel

theorem step14985 : Forces 14 118 10 [1,3,0,6,0,9,5,0,7,0,0,8,2] [] Required := by
  refine priced 7 [(1,p 0x6db2d492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step14986 : Forces 14 118 10 [1,3,0,6,0,0,5,9,7,0,0,8,2] [] Required := by
  refine priced 9999 [(769,p 0x6db354916a40a51c9a241482c518828c2),(513,p 0x1b5ca52489a294824418820c2),(256,p 0xb5ac318c)] ?_
  decide +kernel

theorem step14987 : Forces 14 118 10 [1,3,0,6,0,0,5,0,7,9,0,8,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25ca41ca9e394834518828c2)] ?_
  decide +kernel

theorem step52467 : Forces 14 118 12 [1,3,0,6,0,0,5,0,7,0,9,8,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step52468 : Forces 14 118 12 [1,3,11,6,0,0,5,0,7,0,9,8,2] [] Required := by
  refine collision 2 4 10 12 17 ?_
  decide +kernel

theorem step52469 : Forces 14 118 12 [1,3,0,6,11,0,5,0,7,0,9,8,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step91663 : Forces 14 118 13 [1,3,0,6,0,11,5,0,7,0,9,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step91664 : Forces 14 118 13 [1,3,12,6,0,11,5,0,7,0,9,8,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step91665 : Forces 14 118 13 [1,3,0,6,12,11,5,0,7,0,9,8,2] [] Required := by
  refine priced 9998 [(145,p 0xd9aa49b2d071483094144a083c718838c2),(580,p 0x6cd524a948389418420a2c518828c2),(289,p 0x6cb524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step91666 : Forces 14 118 13 [1,3,0,6,0,11,5,12,7,0,9,8,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step91667 : Forces 14 118 13 [1,3,0,6,0,11,5,0,7,12,9,8,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step52470 : Forces 14 118 12 [1,3,0,6,0,11,5,0,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step91663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91664⟩, True.intro⟩, step91665⟩, True.intro⟩, True.intro⟩, step91666⟩, True.intro⟩, step91667⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91668 : Forces 14 118 13 [1,3,0,6,0,0,5,11,7,0,9,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step91669 : Forces 14 118 13 [1,3,12,6,0,0,5,11,7,0,9,8,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step91670 : Forces 14 118 13 [1,3,0,6,12,0,5,11,7,0,9,8,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step91671 : Forces 14 118 13 [1,3,0,6,0,12,5,11,7,0,9,8,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step91672 : Forces 14 118 13 [1,3,0,6,0,0,5,11,7,12,9,8,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step52471 : Forces 14 118 12 [1,3,0,6,0,0,5,11,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step91668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91669⟩, True.intro⟩, step91670⟩, step91671⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91672⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52472 : Forces 14 118 12 [1,3,0,6,0,0,5,0,7,11,9,8,2] [] Required := by
  refine priced 10001 [(714,p 0x54a41c9a239482c518828c2),(357,p 0x4c941c89e294824418820c2),(358,p 0x4c941c89e294824318818c2)] ?_
  decide +kernel

theorem step28390 : Forces 14 118 11 [1,3,0,6,0,0,5,0,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step52467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52468⟩, True.intro⟩, step52469⟩, step52470⟩, True.intro⟩, step52471⟩, True.intro⟩, step52472⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14988 : Forces 14 118 10 [1,3,0,6,0,0,5,0,7,0,9,8,2] [] Required := by
  refine advance 11 13 ?_ step28390
  decide +kernel

theorem step7210 : Forces 14 118 9 [1,3,0,6,0,0,5,0,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step14982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14983⟩, True.intro⟩, step14984⟩, step14985⟩, True.intro⟩, step14986⟩, True.intro⟩, step14987⟩, step14988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3152 : Forces 14 118 8 [1,3,0,6,0,0,5,0,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step7203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7204⟩, True.intro⟩, step7205⟩, step7206⟩, True.intro⟩, step7207⟩, True.intro⟩, step7208⟩, step7209⟩, step7210⟩, True.intro⟩
  decide +kernel

theorem step3153 : Forces 14 118 8 [1,3,0,6,0,0,5,0,0,7,0,0,2] [] Required := by
  refine priced 10001 [(122,p 0x36d9ab51b5ca41c9a239482c518828c2),(122,p 0x36d9ab5195ca41c9a239482c518828c2),(122,p 0x36d9ab51954a41c9a239482c518828c2),(244,p 0x36d9ab51754a41c99e39482c418820c2),(122,p 0x36d9ab51754a41c89e39482c418820c2),(488,p 0x36d9ab51754941c89e39482c418820c2),(121,p 0x36d9ab51554941c89a294824418820c2)] ?_
  decide +kernel

end Pure14L118
