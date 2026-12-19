import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step17830 : Forces 14 118 10 [1,4,0,3,0,7,0,0,0,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5d524e622394834518828c2),(2,p 0x1b6d555320e61e314824418820c2),(2,p 0x6d54d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step17831 : Forces 14 118 10 [1,4,9,3,0,7,0,0,0,0,0,6,2] [] Required := by
  refine priced 10002 [(30,p 0xdb6db6a9473131ca40e51862883142),(31,p 0xdb6daea9473131ca40e51862883142),(427,p 0xdb6daaa92731118a40c51852882942),(183,p 0xdb6caa992731118a40c51852882942),(183,p 0x36daaaa641cc4452902946),(122,p 0x36daaaa641cc3c52902946),(365,p 0x6d7553447398314a),(244,p 0x6d5553447398314a),(61,p 0x55344739c294a)] ?_
  decide +kernel

theorem step17832 : Forces 14 118 10 [1,4,0,3,9,7,0,0,0,0,0,6,2] [] Required := by
  refine priced 9998 [(833,p 0xdb6daea92730839441c834618830c2),(417,p 0xdaa9a239ce),(417,p 0xbaa9a239ce)] ?_
  decide +kernel

theorem step17833 : Forces 14 118 10 [1,4,0,3,0,7,9,0,0,0,0,6,2] [] Required := by
  refine priced 7 [(1,p 0xdb6baa4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step33459 : Forces 14 118 11 [1,4,0,3,0,7,0,9,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step33460 : Forces 14 118 11 [1,4,10,3,0,7,0,9,0,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0xdaaa9294111ce61a2948)] ?_
  decide +kernel

theorem step33461 : Forces 14 118 11 [1,4,0,3,10,7,0,9,0,0,0,6,2] [] Required := by
  refine priced 9998 [(833,p 0x6db6cb4a0a92730839441c834618830c2),(834,p 0x195494a439ce)] ?_
  decide +kernel

theorem step64008 : Forces 14 118 12 [1,4,0,3,0,7,10,9,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step64009 : Forces 14 118 12 [1,4,11,3,0,7,10,9,0,0,0,6,2] [] Required := by
  refine collision 0 4 6 8 19 ?_
  decide +kernel

theorem step64010 : Forces 14 118 12 [1,4,0,3,11,7,10,9,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step110960 : Forces 14 118 13 [1,4,0,3,0,7,10,9,11,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step110961 : Forces 14 118 13 [1,4,12,3,0,7,10,9,11,0,0,6,2] [] Required := by
  refine collision 0 4 7 9 20 ?_
  decide +kernel

theorem step110962 : Forces 14 118 13 [1,4,0,3,12,7,10,9,11,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step149587 : Forces 14 118 14 [1,4,0,3,0,7,10,9,11,12,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step149588 : Forces 14 118 14 [1,4,13,3,0,7,10,9,11,12,0,6,2] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step149589 : Forces 14 118 14 [1,4,0,3,13,7,10,9,11,12,0,6,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step149590 : Forces 14 118 14 [1,4,0,3,0,7,10,9,11,12,13,6,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step110963 : Forces 14 118 13 [1,4,0,3,0,7,10,9,11,12,0,6,2] [] Required := by
  refine splitGap ?_ step149587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149588⟩, True.intro⟩, step149589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110964 : Forces 14 118 13 [1,4,0,3,0,7,10,9,11,0,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step64011 : Forces 14 118 12 [1,4,0,3,0,7,10,9,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step110960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110961⟩, True.intro⟩, step110962⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110963⟩, step110964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110965 : Forces 14 118 13 [1,4,0,3,0,7,10,9,0,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step110966 : Forces 14 118 13 [1,4,12,3,0,7,10,9,0,11,0,6,2] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step110967 : Forces 14 118 13 [1,4,0,3,12,7,10,9,0,11,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step149591 : Forces 14 118 14 [1,4,0,3,0,7,10,9,12,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step149592 : Forces 14 118 14 [1,4,13,3,0,7,10,9,12,11,0,6,2] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step149593 : Forces 14 118 14 [1,4,0,3,13,7,10,9,12,11,0,6,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step149594 : Forces 14 118 14 [1,4,0,3,0,7,10,9,12,11,13,6,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step110968 : Forces 14 118 13 [1,4,0,3,0,7,10,9,12,11,0,6,2] [] Required := by
  refine splitGap ?_ step149591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149592⟩, True.intro⟩, step149593⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110969 : Forces 14 118 13 [1,4,0,3,0,7,10,9,0,11,12,6,2] [] Required := by
  refine priced 6 [(1,p 0x2e525025271e394824418820c2)] ?_
  decide +kernel

theorem step64012 : Forces 14 118 12 [1,4,0,3,0,7,10,9,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step110965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110966⟩, True.intro⟩, step110967⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110968⟩, True.intro⟩, step110969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64013 : Forces 14 118 12 [1,4,0,3,0,7,10,9,0,0,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step33462 : Forces 14 118 11 [1,4,0,3,0,7,10,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step64008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64009⟩, True.intro⟩, step64010⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64011⟩, step64012⟩, step64013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64014 : Forces 14 118 12 [1,4,0,3,0,7,0,9,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step64015 : Forces 14 118 12 [1,4,11,3,0,7,0,9,10,0,0,6,2] [] Required := by
  refine collision 0 4 7 9 19 ?_
  decide +kernel

theorem step64016 : Forces 14 118 12 [1,4,0,3,11,7,0,9,10,0,0,6,2] [] Required := by
  refine priced 10004 [(234,p 0x36d9aa48b520a92730939449c834618830c2),(78,p 0x36d9aa48b520a92730839439c834618830c2),(547,p 0x36d9aa48b520a92730839439c834518828c2),(79,p 0x36d96a48a520992730839439c834518828c2)] ?_
  decide +kernel

theorem step110970 : Forces 14 118 13 [1,4,0,3,0,7,11,9,10,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step110971 : Forces 14 118 13 [1,4,12,3,0,7,11,9,10,0,0,6,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step110972 : Forces 14 118 13 [1,4,0,3,12,7,11,9,10,0,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step149595 : Forces 14 118 14 [1,4,0,3,0,7,11,9,10,12,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step149596 : Forces 14 118 14 [1,4,13,3,0,7,11,9,10,12,0,6,2] [] Required := by
  refine collision 1 4 6 8 20 ?_
  decide +kernel

theorem step149597 : Forces 14 118 14 [1,4,0,3,13,7,11,9,10,12,0,6,2] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step149598 : Forces 14 118 14 [1,4,0,3,0,7,11,9,10,12,13,6,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step110973 : Forces 14 118 13 [1,4,0,3,0,7,11,9,10,12,0,6,2] [] Required := by
  refine splitGap ?_ step149595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149596⟩, True.intro⟩, step149597⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110974 : Forces 14 118 13 [1,4,0,3,0,7,11,9,10,0,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step64017 : Forces 14 118 12 [1,4,0,3,0,7,11,9,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step110970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110971⟩, True.intro⟩, step110972⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110973⟩, step110974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64018 : Forces 14 118 12 [1,4,0,3,0,7,0,9,10,11,0,6,2] [] Required := by
  refine priced 10004 [(556,p 0x366ad435691ab41528e622414834618830c2),(370,p 0x1b356a16b49320e61a314824418820c2),(185,p 0xd96b51320e61a314824418820c2)] ?_
  decide +kernel

theorem step64019 : Forces 14 118 12 [1,4,0,3,0,7,0,9,10,0,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step33463 : Forces 14 118 11 [1,4,0,3,0,7,0,9,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step64014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64015⟩, True.intro⟩, step64016⟩, True.intro⟩, step64017⟩, True.intro⟩, True.intro⟩, step64018⟩, step64019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33464 : Forces 14 118 11 [1,4,0,3,0,7,0,9,0,10,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step64020 : Forces 14 118 12 [1,4,0,3,0,7,0,9,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step64021 : Forces 14 118 12 [1,4,11,3,0,7,0,9,0,0,10,6,2] [] Required := by
  refine collision 1 4 10 13 18 ?_
  decide +kernel

theorem step64022 : Forces 14 118 12 [1,4,0,3,11,7,0,9,0,0,10,6,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step64023 : Forces 14 118 12 [1,4,0,3,0,7,11,9,0,0,10,6,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step110975 : Forces 14 118 13 [1,4,0,3,0,7,0,9,11,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step110976 : Forces 14 118 13 [1,4,12,3,0,7,0,9,11,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step110977 : Forces 14 118 13 [1,4,0,3,12,7,0,9,11,0,10,6,2] [] Required := by
  refine priced 25 [(1,p 0xd9aa48d520a92730939449c83c618830c2),(1,p 0xd9aa48b520a92730839441c834618830c2)] ?_
  decide +kernel

theorem step149599 : Forces 14 118 14 [1,4,0,3,0,7,12,9,11,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step149600 : Forces 14 118 14 [1,4,13,3,0,7,12,9,11,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step149601 : Forces 14 118 14 [1,4,0,3,13,7,12,9,11,0,10,6,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step149602 : Forces 14 118 14 [1,4,0,3,0,7,12,9,11,13,10,6,2] [] Required := by
  refine priced 9996 [(333,p 0x26414834618830c2),(1000,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step110978 : Forces 14 118 13 [1,4,0,3,0,7,12,9,11,0,10,6,2] [] Required := by
  refine splitGap ?_ step149599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149600⟩, True.intro⟩, step149601⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149602⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110979 : Forces 14 118 13 [1,4,0,3,0,7,0,9,11,12,10,6,2] [] Required := by
  refine priced 10000 [(175,p 0x1524e622414834518828c2),(351,p 0x1524e622394834518828c2),(176,p 0x1324e61e39482c518828c2),(351,p 0x1320e61e314824418820c2),(175,p 0x1320e61a314824418820c2),(176,p 0x39ce)] ?_
  decide +kernel

theorem step64024 : Forces 14 118 12 [1,4,0,3,0,7,0,9,11,0,10,6,2] [] Required := by
  refine splitGap ?_ step110975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110976⟩, True.intro⟩, step110977⟩, True.intro⟩, step110978⟩, True.intro⟩, True.intro⟩, step110979⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64025 : Forces 14 118 12 [1,4,0,3,0,7,0,9,0,11,10,6,2] [] Required := by
  refine priced 10002 [(278,p 0xd9a941524e622414834618830c2),(833,p 0xb94941320e61e394824418820c2),(278,p 0xb94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step33465 : Forces 14 118 11 [1,4,0,3,0,7,0,9,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step64020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64021⟩, True.intro⟩, step64022⟩, True.intro⟩, step64023⟩, True.intro⟩, step64024⟩, step64025⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17834 : Forces 14 118 10 [1,4,0,3,0,7,0,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step33459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33460⟩, True.intro⟩, step33461⟩, True.intro⟩, step33462⟩, True.intro⟩, step33463⟩, step33464⟩, step33465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33466 : Forces 14 118 11 [1,4,0,3,0,7,0,0,9,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step33467 : Forces 14 118 11 [1,4,10,3,0,7,0,0,9,0,0,6,2] [] Required := by
  refine priced 10000 [(1667,p 0xdae52924d11ce61a2948),(1666,p 0xcaa52924d11ce61a2948)] ?_
  decide +kernel

theorem step33468 : Forces 14 118 11 [1,4,0,3,10,7,0,0,9,0,0,6,2] [] Required := by
  refine priced 21 [(1,p 0x6db354932a92730939441c834618830c2),(1,p 0x6db35492a992730839439c82c518828c2)] ?_
  decide +kernel

theorem step64026 : Forces 14 118 12 [1,4,0,3,0,7,10,0,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step64027 : Forces 14 118 12 [1,4,11,3,0,7,10,0,9,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x36a94a49321071a2948)] ?_
  decide +kernel

theorem step64028 : Forces 14 118 12 [1,4,0,3,11,7,10,0,9,0,0,6,2] [] Required := by
  refine priced 40 [(1,p 0x36d9aa4972907128309414420834618830c2),(1,p 0x36d9aa4972907128309414420834518828c2),(2,p 0x1b6cd524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step110980 : Forces 14 118 13 [1,4,0,3,0,7,10,11,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step110981 : Forces 14 118 13 [1,4,12,3,0,7,10,11,9,0,0,6,2] [] Required := by
  refine collision 0 4 7 9 20 ?_
  decide +kernel

theorem step110982 : Forces 14 118 13 [1,4,0,3,12,7,10,11,9,0,0,6,2] [] Required := by
  refine priced 12 [(1,p 0x6db354916a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step110983 : Forces 14 118 13 [1,4,0,3,0,7,10,11,9,12,0,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step110984 : Forces 14 118 13 [1,4,0,3,0,7,10,11,9,0,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step64029 : Forces 14 118 12 [1,4,0,3,0,7,10,11,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step110980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110981⟩, True.intro⟩, step110982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110983⟩, step110984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110985 : Forces 14 118 13 [1,4,0,3,0,7,10,0,9,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step110986 : Forces 14 118 13 [1,4,12,3,0,7,10,0,9,11,0,6,2] [] Required := by
  refine collision 0 4 8 10 20 ?_
  decide +kernel

theorem step110987 : Forces 14 118 13 [1,4,0,3,12,7,10,0,9,11,0,6,2] [] Required := by
  refine priced 10000 [(270,p 0xd9ab50d5a4b94838a418420a34518828c2),(271,p 0xd9ab50d5a4a94838a418420a2c518828c2),(540,p 0x6cd5a86ad254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step149603 : Forces 14 118 14 [1,4,0,3,0,7,10,12,9,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step149604 : Forces 14 118 14 [1,4,13,3,0,7,10,12,9,11,0,6,2] [] Required := by
  refine collision 1 4 8 10 20 ?_
  decide +kernel

theorem step149605 : Forces 14 118 14 [1,4,0,3,13,7,10,12,9,11,0,6,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step149606 : Forces 14 118 14 [1,4,0,3,0,7,10,12,9,11,13,6,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step110988 : Forces 14 118 13 [1,4,0,3,0,7,10,12,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step149603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149604⟩, True.intro⟩, step149605⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110989 : Forces 14 118 13 [1,4,0,3,0,7,10,0,9,11,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step64030 : Forces 14 118 12 [1,4,0,3,0,7,10,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step110985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110986⟩, True.intro⟩, step110987⟩, True.intro⟩, True.intro⟩, step110988⟩, True.intro⟩, True.intro⟩, step110989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64031 : Forces 14 118 12 [1,4,0,3,0,7,10,0,9,0,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step33469 : Forces 14 118 11 [1,4,0,3,0,7,10,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step64026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64027⟩, True.intro⟩, step64028⟩, True.intro⟩, True.intro⟩, step64029⟩, True.intro⟩, step64030⟩, step64031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64032 : Forces 14 118 12 [1,4,0,3,0,7,0,10,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step64033 : Forces 14 118 12 [1,4,11,3,0,7,0,10,9,0,0,6,2] [] Required := by
  refine collision 0 4 7 9 19 ?_
  decide +kernel

theorem step64034 : Forces 14 118 12 [1,4,0,3,11,7,0,10,9,0,0,6,2] [] Required := by
  refine priced 10004 [(234,p 0x36d9aa48b520a92730939449c834618830c2),(78,p 0x36d9aa48b520a92730839439c834618830c2),(547,p 0x36d9aa48b520a92730839439c834518828c2),(79,p 0x36d96a48a520992730839439c834518828c2)] ?_
  decide +kernel

theorem step110990 : Forces 14 118 13 [1,4,0,3,0,7,11,10,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step110991 : Forces 14 118 13 [1,4,12,3,0,7,11,10,9,0,0,6,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step110992 : Forces 14 118 13 [1,4,0,3,12,7,11,10,9,0,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step110993 : Forces 14 118 13 [1,4,0,3,0,7,11,10,9,12,0,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step110994 : Forces 14 118 13 [1,4,0,3,0,7,11,10,9,0,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step64035 : Forces 14 118 12 [1,4,0,3,0,7,11,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step110990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110991⟩, True.intro⟩, step110992⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110993⟩, step110994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64036 : Forces 14 118 12 [1,4,0,3,0,7,0,10,9,11,0,6,2] [] Required := by
  refine priced 10004 [(556,p 0x366ad435691ab41528e622414834618830c2),(370,p 0x1b356a16b49320e61a314824418820c2),(185,p 0xd96b51320e61a314824418820c2)] ?_
  decide +kernel

theorem step64037 : Forces 14 118 12 [1,4,0,3,0,7,0,10,9,0,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step33470 : Forces 14 118 11 [1,4,0,3,0,7,0,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step64032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64033⟩, True.intro⟩, step64034⟩, True.intro⟩, step64035⟩, True.intro⟩, True.intro⟩, step64036⟩, step64037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33471 : Forces 14 118 11 [1,4,0,3,0,7,0,0,9,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25d524e61e394834518828c2),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step64038 : Forces 14 118 12 [1,4,0,3,0,7,0,0,9,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step64039 : Forces 14 118 12 [1,4,11,3,0,7,0,0,9,0,10,6,2] [] Required := by
  refine collision 1 4 10 13 18 ?_
  decide +kernel

theorem step64040 : Forces 14 118 12 [1,4,0,3,11,7,0,0,9,0,10,6,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step64041 : Forces 14 118 12 [1,4,0,3,0,7,11,0,9,0,10,6,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step110995 : Forces 14 118 13 [1,4,0,3,0,7,0,11,9,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step110996 : Forces 14 118 13 [1,4,12,3,0,7,0,11,9,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step110997 : Forces 14 118 13 [1,4,0,3,12,7,0,11,9,0,10,6,2] [] Required := by
  refine priced 25 [(1,p 0xd9aa48d520a92730939449c83c618830c2),(1,p 0xd9aa48b520a92730839441c834618830c2)] ?_
  decide +kernel

theorem step149607 : Forces 14 118 14 [1,4,0,3,0,7,12,11,9,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step149608 : Forces 14 118 14 [1,4,13,3,0,7,12,11,9,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step149609 : Forces 14 118 14 [1,4,0,3,13,7,12,11,9,0,10,6,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step149610 : Forces 14 118 14 [1,4,0,3,0,7,12,11,9,13,10,6,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step110998 : Forces 14 118 13 [1,4,0,3,0,7,12,11,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step149607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149608⟩, True.intro⟩, step149609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149610⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110999 : Forces 14 118 13 [1,4,0,3,0,7,0,11,9,12,10,6,2] [] Required := by
  refine priced 25 [(1,p 0x1524e622394834518828c2),(1,p 0x1524e62239482c518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step64042 : Forces 14 118 12 [1,4,0,3,0,7,0,11,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step110995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110996⟩, True.intro⟩, step110997⟩, True.intro⟩, step110998⟩, True.intro⟩, True.intro⟩, step110999⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64043 : Forces 14 118 12 [1,4,0,3,0,7,0,0,9,11,10,6,2] [] Required := by
  refine priced 10000 [(175,p 0x5d524e622414834518828c2),(351,p 0x5d524e622394834518828c2),(176,p 0x55324e61e39482c518828c2),(351,p 0x55320e61e314824418820c2),(175,p 0x4d320e61a314824418820c2),(176,p 0x2239ce),(175,p 0x4210)] ?_
  decide +kernel

theorem step33472 : Forces 14 118 11 [1,4,0,3,0,7,0,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step64038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64039⟩, True.intro⟩, step64040⟩, True.intro⟩, step64041⟩, step64042⟩, True.intro⟩, step64043⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17835 : Forces 14 118 10 [1,4,0,3,0,7,0,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step33466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33467⟩, True.intro⟩, step33468⟩, True.intro⟩, step33469⟩, step33470⟩, True.intro⟩, step33471⟩, step33472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17836 : Forces 14 118 10 [1,4,0,3,0,7,0,0,0,9,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0xd9ab51b5d528e622414834618830c2),(833,p 0xd9ab51755320e61e314824418820c2)] ?_
  decide +kernel

theorem step33473 : Forces 14 118 11 [1,4,0,3,0,7,0,0,0,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5d524e622394834518828c2),(2,p 0x6d555320e61e314824418820c2),(2,p 0x154d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step33474 : Forces 14 118 11 [1,4,10,3,0,7,0,0,0,0,9,6,2] [] Required := by
  refine collision 1 4 10 13 17 ?_
  decide +kernel

theorem step33475 : Forces 14 118 11 [1,4,0,3,10,7,0,0,0,0,9,6,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step33476 : Forces 14 118 11 [1,4,0,3,0,7,10,0,0,0,9,6,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step64044 : Forces 14 118 12 [1,4,0,3,0,7,0,10,0,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step64045 : Forces 14 118 12 [1,4,11,3,0,7,0,10,0,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step64046 : Forces 14 118 12 [1,4,0,3,11,7,0,10,0,0,9,6,2] [] Required := by
  refine priced 9997 [(833,p 0x1b6cb4a0a92730839441c834618830c2),(834,p 0x5494a439ce)] ?_
  decide +kernel

theorem step111000 : Forces 14 118 13 [1,4,0,3,0,7,11,10,0,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step111001 : Forces 14 118 13 [1,4,12,3,0,7,11,10,0,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step111002 : Forces 14 118 13 [1,4,0,3,12,7,11,10,0,0,9,6,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step149611 : Forces 14 118 14 [1,4,0,3,0,7,11,10,12,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step149612 : Forces 14 118 14 [1,4,13,3,0,7,11,10,12,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step149613 : Forces 14 118 14 [1,4,0,3,13,7,11,10,12,0,9,6,2] [] Required := by
  refine priced 10005 [(312,p 0xd9aa48b520528e34618830c2),(313,p 0xd9aa48b520528e34518828c2),(313,p 0x6cd5245a9034518828c2)] ?_
  decide +kernel

theorem step149614 : Forces 14 118 14 [1,4,0,3,0,7,11,10,12,13,9,6,2] [] Required := by
  refine collision 5 8 9 12 28 ?_
  decide +kernel

theorem step111003 : Forces 14 118 13 [1,4,0,3,0,7,11,10,12,0,9,6,2] [] Required := by
  refine splitGap ?_ step149611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149612⟩, True.intro⟩, step149613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149614⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111004 : Forces 14 118 13 [1,4,0,3,0,7,11,10,0,12,9,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step64047 : Forces 14 118 12 [1,4,0,3,0,7,11,10,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step111000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111001⟩, True.intro⟩, step111002⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111003⟩, step111004⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111005 : Forces 14 118 13 [1,4,0,3,0,7,0,10,11,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step111006 : Forces 14 118 13 [1,4,12,3,0,7,0,10,11,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step111007 : Forces 14 118 13 [1,4,0,3,12,7,0,10,11,0,9,6,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step149615 : Forces 14 118 14 [1,4,0,3,0,7,12,10,11,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step149616 : Forces 14 118 14 [1,4,13,3,0,7,12,10,11,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step149617 : Forces 14 118 14 [1,4,0,3,13,7,12,10,11,0,9,6,2] [] Required := by
  refine priced 10005 [(312,p 0xd9aa48b520528e34618830c2),(313,p 0xd9aa48b520528e34518828c2),(313,p 0x6cd5245a9034518828c2)] ?_
  decide +kernel

theorem step149618 : Forces 14 118 14 [1,4,0,3,0,7,12,10,11,13,9,6,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step111008 : Forces 14 118 13 [1,4,0,3,0,7,12,10,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step149615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149616⟩, True.intro⟩, step149617⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149618⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111009 : Forces 14 118 13 [1,4,0,3,0,7,0,10,11,12,9,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step64048 : Forces 14 118 12 [1,4,0,3,0,7,0,10,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step111005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111006⟩, True.intro⟩, step111007⟩, True.intro⟩, step111008⟩, True.intro⟩, True.intro⟩, step111009⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64049 : Forces 14 118 12 [1,4,0,3,0,7,0,10,0,11,9,6,2] [] Required := by
  refine priced 10002 [(278,p 0xd9a941524e622414834618830c2),(833,p 0xb94941320e61e394824418820c2),(278,p 0xb94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step33477 : Forces 14 118 11 [1,4,0,3,0,7,0,10,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step64044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64045⟩, True.intro⟩, step64046⟩, True.intro⟩, step64047⟩, True.intro⟩, step64048⟩, step64049⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64050 : Forces 14 118 12 [1,4,0,3,0,7,0,0,10,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step64051 : Forces 14 118 12 [1,4,11,3,0,7,0,0,10,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step64052 : Forces 14 118 12 [1,4,0,3,11,7,0,0,10,0,9,6,2] [] Required := by
  refine priced 10005 [(312,p 0x1b35492ea92730839441c834618830c2),(313,p 0x1b35492ea92730839439c834518828c2),(313,p 0x1b35492e992730839439c834518828c2),(624,p 0x2239ce)] ?_
  decide +kernel

theorem step111010 : Forces 14 118 13 [1,4,0,3,0,7,11,0,10,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step111011 : Forces 14 118 13 [1,4,12,3,0,7,11,0,10,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step111012 : Forces 14 118 13 [1,4,0,3,12,7,11,0,10,0,9,6,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step149619 : Forces 14 118 14 [1,4,0,3,0,7,11,12,10,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step149620 : Forces 14 118 14 [1,4,13,3,0,7,11,12,10,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step149621 : Forces 14 118 14 [1,4,0,3,13,7,11,12,10,0,9,6,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step149622 : Forces 14 118 14 [1,4,0,3,0,7,11,12,10,13,9,6,2] [] Required := by
  refine collision 5 8 9 13 30 ?_
  decide +kernel

theorem step111013 : Forces 14 118 13 [1,4,0,3,0,7,11,12,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step149619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149620⟩, True.intro⟩, step149621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149622⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111014 : Forces 14 118 13 [1,4,0,3,0,7,11,0,10,12,9,6,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step64053 : Forces 14 118 12 [1,4,0,3,0,7,11,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step111010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111011⟩, True.intro⟩, step111012⟩, True.intro⟩, True.intro⟩, step111013⟩, True.intro⟩, step111014⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111015 : Forces 14 118 13 [1,4,0,3,0,7,0,11,10,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step111016 : Forces 14 118 13 [1,4,12,3,0,7,0,11,10,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step111017 : Forces 14 118 13 [1,4,0,3,12,7,0,11,10,0,9,6,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step149623 : Forces 14 118 14 [1,4,0,3,0,7,12,11,10,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step149624 : Forces 14 118 14 [1,4,13,3,0,7,12,11,10,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step149625 : Forces 14 118 14 [1,4,0,3,13,7,12,11,10,0,9,6,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step149626 : Forces 14 118 14 [1,4,0,3,0,7,12,11,10,13,9,6,2] [] Required := by
  refine collision 5 8 9 13 30 ?_
  decide +kernel

theorem step111018 : Forces 14 118 13 [1,4,0,3,0,7,12,11,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step149623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149624⟩, True.intro⟩, step149625⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149626⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111019 : Forces 14 118 13 [1,4,0,3,0,7,0,11,10,12,9,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step64054 : Forces 14 118 12 [1,4,0,3,0,7,0,11,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step111015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111016⟩, True.intro⟩, step111017⟩, True.intro⟩, step111018⟩, True.intro⟩, True.intro⟩, step111019⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64055 : Forces 14 118 12 [1,4,0,3,0,7,0,0,10,11,9,6,2] [] Required := by
  refine priced 10001 [(417,p 0x65524e622414834518828c2),(416,p 0x55324e61e39482c418820c2),(417,p 0x4d320e61a31482c418820c2)] ?_
  decide +kernel

theorem step33478 : Forces 14 118 11 [1,4,0,3,0,7,0,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step64050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64051⟩, True.intro⟩, step64052⟩, True.intro⟩, step64053⟩, step64054⟩, True.intro⟩, step64055⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33479 : Forces 14 118 11 [1,4,0,3,0,7,0,0,0,10,9,6,2] [] Required := by
  refine priced 9998 [(222,p 0x1b5d524e622394834518828c2),(445,p 0x1b55320e61e39482c418820c2),(222,p 0x1b55320e61e394824418820c2),(444,p 0x174d120e61e394824418820c2),(111,p 0x174d120e61a314824418820c2)] ?_
  decide +kernel

theorem step17837 : Forces 14 118 10 [1,4,0,3,0,7,0,0,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step33473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33474⟩, True.intro⟩, step33475⟩, True.intro⟩, step33476⟩, step33477⟩, step33478⟩, step33479⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8672 : Forces 14 118 9 [1,4,0,3,0,7,0,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step17830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17831⟩, True.intro⟩, step17832⟩, True.intro⟩, step17833⟩, step17834⟩, step17835⟩, step17836⟩, step17837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3579 : Forces 14 118 8 [1,4,0,3,0,7,0,0,0,0,0,6,2] [] Required := by
  refine advance 11 13 ?_ step8672
  decide +kernel

end Pure14L118
