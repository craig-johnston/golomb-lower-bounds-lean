import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37485 : Forces 14 118 11 [1,6,0,4,0,8,0,0,9,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step37486 : Forces 14 118 11 [1,6,10,4,0,8,0,0,9,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0xdaa52924d11ce61a2948)] ?_
  decide +kernel

theorem step37487 : Forces 14 118 11 [1,6,0,4,10,8,0,0,9,0,0,3,2] [] Required := by
  refine priced 98 [(4,p 0x6db354936a92730939441c834618830c2),(5,p 0x6db35492a992730839439c834518828c2),(1,p 0x1b294a2239ce),(1,p 0x316b2239ce)] ?_
  decide +kernel

theorem step70486 : Forces 14 118 12 [1,6,0,4,0,8,10,0,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step70487 : Forces 14 118 12 [1,6,11,4,0,8,10,0,9,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step70488 : Forces 14 118 12 [1,6,0,4,11,8,10,0,9,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x36d9aa4972907128308414420834518828c2),(1,p 0x1b6cd524a928389418420a34518828c2),(1,p 0xb5ac4210)] ?_
  decide +kernel

theorem step116994 : Forces 14 118 13 [1,6,0,4,0,8,10,11,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step116995 : Forces 14 118 13 [1,6,12,4,0,8,10,11,9,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step116996 : Forces 14 118 13 [1,6,0,4,12,8,10,11,9,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step116997 : Forces 14 118 13 [1,6,0,4,0,8,10,11,9,12,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step152087 : Forces 14 118 14 [1,6,0,4,0,8,10,11,9,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step152088 : Forces 14 118 14 [1,6,13,4,0,8,10,11,9,0,12,3,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step152089 : Forces 14 118 14 [1,6,0,4,13,8,10,11,9,0,12,3,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step152090 : Forces 14 118 14 [1,6,0,4,0,8,10,11,9,13,12,3,2] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step116998 : Forces 14 118 13 [1,6,0,4,0,8,10,11,9,0,12,3,2] [] Required := by
  refine splitGap ?_ step152087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152088⟩, True.intro⟩, step152089⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152090⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70489 : Forces 14 118 12 [1,6,0,4,0,8,10,11,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step116994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116995⟩, True.intro⟩, step116996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116997⟩, step116998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116999 : Forces 14 118 13 [1,6,0,4,0,8,10,0,9,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step117000 : Forces 14 118 13 [1,6,12,4,0,8,10,0,9,11,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step117001 : Forces 14 118 13 [1,6,0,4,12,8,10,0,9,11,0,3,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step152091 : Forces 14 118 14 [1,6,0,4,0,8,10,12,9,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step152092 : Forces 14 118 14 [1,6,13,4,0,8,10,12,9,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step152093 : Forces 14 118 14 [1,6,0,4,13,8,10,12,9,11,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step152094 : Forces 14 118 14 [1,6,0,4,0,8,10,12,9,11,13,3,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step117002 : Forces 14 118 13 [1,6,0,4,0,8,10,12,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step152091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152092⟩, True.intro⟩, step152093⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117003 : Forces 14 118 13 [1,6,0,4,0,8,10,0,9,11,12,3,2] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step70490 : Forces 14 118 12 [1,6,0,4,0,8,10,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step116999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117000⟩, True.intro⟩, step117001⟩, True.intro⟩, True.intro⟩, step117002⟩, True.intro⟩, True.intro⟩, step117003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117004 : Forces 14 118 13 [1,6,0,4,0,8,10,0,9,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step117005 : Forces 14 118 13 [1,6,12,4,0,8,10,0,9,0,11,3,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step117006 : Forces 14 118 13 [1,6,0,4,12,8,10,0,9,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step152095 : Forces 14 118 14 [1,6,0,4,0,8,10,12,9,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step152096 : Forces 14 118 14 [1,6,13,4,0,8,10,12,9,0,11,3,2] [] Required := by
  refine priced 11 [(1,p 0x6cb52452903462902946),(2,p 0x2d4a1a2948)] ?_
  decide +kernel

theorem step152097 : Forces 14 118 14 [1,6,0,4,13,8,10,12,9,0,11,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step152098 : Forces 14 118 14 [1,6,0,4,0,8,10,12,9,13,11,3,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step117007 : Forces 14 118 13 [1,6,0,4,0,8,10,12,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step152095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152096⟩, True.intro⟩, step152097⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152098⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117008 : Forces 14 118 13 [1,6,0,4,0,8,10,0,9,12,11,3,2] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step70491 : Forces 14 118 12 [1,6,0,4,0,8,10,0,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step117004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117005⟩, True.intro⟩, step117006⟩, True.intro⟩, True.intro⟩, step117007⟩, True.intro⟩, step117008⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37488 : Forces 14 118 11 [1,6,0,4,0,8,10,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step70486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70487⟩, True.intro⟩, step70488⟩, True.intro⟩, True.intro⟩, step70489⟩, True.intro⟩, step70490⟩, step70491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70492 : Forces 14 118 12 [1,6,0,4,0,8,0,10,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step70493 : Forces 14 118 12 [1,6,11,4,0,8,0,10,9,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x36a94a4911ce61a2948)] ?_
  decide +kernel

theorem step70494 : Forces 14 118 12 [1,6,0,4,11,8,0,10,9,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step70495 : Forces 14 118 12 [1,6,0,4,0,8,11,10,9,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step117009 : Forces 14 118 13 [1,6,0,4,0,8,0,10,9,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step117010 : Forces 14 118 13 [1,6,12,4,0,8,0,10,9,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step117011 : Forces 14 118 13 [1,6,0,4,12,8,0,10,9,11,0,3,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step117012 : Forces 14 118 13 [1,6,0,4,0,8,12,10,9,11,0,3,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step117013 : Forces 14 118 13 [1,6,0,4,0,8,0,10,9,11,12,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step70496 : Forces 14 118 12 [1,6,0,4,0,8,0,10,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step117009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117010⟩, True.intro⟩, step117011⟩, True.intro⟩, step117012⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117014 : Forces 14 118 13 [1,6,0,4,0,8,0,10,9,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step117015 : Forces 14 118 13 [1,6,12,4,0,8,0,10,9,0,11,3,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step117016 : Forces 14 118 13 [1,6,0,4,12,8,0,10,9,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step152099 : Forces 14 118 14 [1,6,0,4,0,8,12,10,9,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step152100 : Forces 14 118 14 [1,6,13,4,0,8,12,10,9,0,11,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step178444 : Forces 14 118 16 [1,6,0,4,13,8,12,10,9,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step178445 : Forces 14 118 16 [1,6,15,4,13,8,12,10,9,0,11,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step178446 : Forces 14 118 16 [1,6,0,4,13,8,12,10,9,15,11,3,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step169388 : Forces 14 118 15 [1,6,0,4,13,8,12,10,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step178444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178445⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178446⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152101 : Forces 14 118 14 [1,6,0,4,13,8,12,10,9,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step169388
  decide +kernel

theorem step152102 : Forces 14 118 14 [1,6,0,4,0,8,12,10,9,13,11,3,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step117017 : Forces 14 118 13 [1,6,0,4,0,8,12,10,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step152099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152100⟩, True.intro⟩, step152101⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152102⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117018 : Forces 14 118 13 [1,6,0,4,0,8,0,10,9,12,11,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step70497 : Forces 14 118 12 [1,6,0,4,0,8,0,10,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step117014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117015⟩, True.intro⟩, step117016⟩, True.intro⟩, step117017⟩, True.intro⟩, True.intro⟩, step117018⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37489 : Forces 14 118 11 [1,6,0,4,0,8,0,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step70492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70493⟩, True.intro⟩, step70494⟩, True.intro⟩, step70495⟩, True.intro⟩, True.intro⟩, step70496⟩, step70497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70498 : Forces 14 118 12 [1,6,0,4,0,8,0,0,9,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e622394834518828c2),(2,p 0x366ad455320e61e314824418820c2),(2,p 0x1ab593447398314a1c318818c2)] ?_
  decide +kernel

theorem step70499 : Forces 14 118 12 [1,6,11,4,0,8,0,0,9,10,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x6ad64d11ce61a2948)] ?_
  decide +kernel

theorem step70500 : Forces 14 118 12 [1,6,0,4,11,8,0,0,9,10,0,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step70501 : Forces 14 118 12 [1,6,0,4,0,8,11,0,9,10,0,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step117019 : Forces 14 118 13 [1,6,0,4,0,8,0,11,9,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step117020 : Forces 14 118 13 [1,6,12,4,0,8,0,11,9,10,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step117021 : Forces 14 118 13 [1,6,0,4,12,8,0,11,9,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step117022 : Forces 14 118 13 [1,6,0,4,0,8,12,11,9,10,0,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step117023 : Forces 14 118 13 [1,6,0,4,0,8,0,11,9,10,12,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step70502 : Forces 14 118 12 [1,6,0,4,0,8,0,11,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step117019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117020⟩, True.intro⟩, step117021⟩, True.intro⟩, step117022⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70503 : Forces 14 118 12 [1,6,0,4,0,8,0,0,9,10,11,3,2] [] Required := by
  refine priced 10001 [(417,p 0x65524e622414834518828c2),(416,p 0x55324e61e39482c418820c2),(417,p 0x4d320e61a31482c418820c2)] ?_
  decide +kernel

theorem step37490 : Forces 14 118 11 [1,6,0,4,0,8,0,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step70498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70499⟩, True.intro⟩, step70500⟩, True.intro⟩, step70501⟩, step70502⟩, True.intro⟩, True.intro⟩, step70503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70504 : Forces 14 118 12 [1,6,0,4,0,8,0,0,9,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step70505 : Forces 14 118 12 [1,6,11,4,0,8,0,0,9,0,10,3,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step70506 : Forces 14 118 12 [1,6,0,4,11,8,0,0,9,0,10,3,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step117024 : Forces 14 118 13 [1,6,0,4,0,8,11,0,9,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step117025 : Forces 14 118 13 [1,6,12,4,0,8,11,0,9,0,10,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step117026 : Forces 14 118 13 [1,6,0,4,12,8,11,0,9,0,10,3,2] [] Required := by
  refine priced 10 [(1,p 0x6cd524a928389418420a34518828c2),(1,p 0xa5284210),(1,p 0x4210)] ?_
  decide +kernel

theorem step169389 : Forces 14 118 15 [1,6,0,4,0,8,11,12,9,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step169390 : Forces 14 118 15 [1,6,14,4,0,8,11,12,9,0,10,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step183757 : Forces 14 118 17 [1,6,0,4,14,8,11,12,9,0,10,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183758 : Forces 14 118 17 [1,6,16,4,14,8,11,12,9,0,10,3,2] [] Required := by
  refine collision 0 3 6 8 23 ?_
  decide +kernel

theorem step183759 : Forces 14 118 17 [1,6,0,4,14,8,11,12,9,16,10,3,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step178447 : Forces 14 118 16 [1,6,0,4,14,8,11,12,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step183757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183758⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183759⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169391 : Forces 14 118 15 [1,6,0,4,14,8,11,12,9,0,10,3,2] [] Required := by
  refine advance 10 13 ?_ step178447
  decide +kernel

theorem step169392 : Forces 14 118 15 [1,6,0,4,0,8,11,12,9,14,10,3,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step152103 : Forces 14 118 14 [1,6,0,4,0,8,11,12,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step169389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169390⟩, True.intro⟩, step169391⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169392⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117027 : Forces 14 118 13 [1,6,0,4,0,8,11,12,9,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152103
  decide +kernel

theorem step117028 : Forces 14 118 13 [1,6,0,4,0,8,11,0,9,12,10,3,2] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step70507 : Forces 14 118 12 [1,6,0,4,0,8,11,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step117024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117025⟩, True.intro⟩, step117026⟩, True.intro⟩, True.intro⟩, step117027⟩, True.intro⟩, step117028⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117029 : Forces 14 118 13 [1,6,0,4,0,8,0,11,9,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step117030 : Forces 14 118 13 [1,6,12,4,0,8,0,11,9,0,10,3,2] [] Required := by
  refine priced 10 [(1,p 0x365a9229482641cc3462902946),(1,p 0x16a5111ce61a2948),(1,p 0x14a50839c314a)] ?_
  decide +kernel

theorem step117031 : Forces 14 118 13 [1,6,0,4,12,8,0,11,9,0,10,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step117032 : Forces 14 118 13 [1,6,0,4,0,8,12,11,9,0,10,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step117033 : Forces 14 118 13 [1,6,0,4,0,8,0,11,9,12,10,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step70508 : Forces 14 118 12 [1,6,0,4,0,8,0,11,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step117029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117030⟩, True.intro⟩, step117031⟩, True.intro⟩, step117032⟩, True.intro⟩, True.intro⟩, step117033⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70509 : Forces 14 118 12 [1,6,0,4,0,8,0,0,9,11,10,3,2] [] Required := by
  refine priced 10001 [(417,p 0x65524e622414834518828c2),(416,p 0x55324e61e39482c418820c2),(417,p 0x4d320e61a31482c418820c2)] ?_
  decide +kernel

theorem step37491 : Forces 14 118 11 [1,6,0,4,0,8,0,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step70504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70505⟩, True.intro⟩, step70506⟩, True.intro⟩, step70507⟩, step70508⟩, True.intro⟩, step70509⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20254 : Forces 14 118 10 [1,6,0,4,0,8,0,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step37485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37486⟩, True.intro⟩, step37487⟩, True.intro⟩, step37488⟩, step37489⟩, True.intro⟩, step37490⟩, step37491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37492 : Forces 14 118 11 [1,6,0,4,0,8,0,0,0,9,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e622394834518828c2),(2,p 0xd9ab51555320e61e314824418820c2),(2,p 0x6ad64d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step37493 : Forces 14 118 11 [1,6,10,4,0,8,0,0,0,9,0,3,2] [] Required := by
  refine priced 10000 [(370,p 0x6cd5a8daaa9273111ca40c51862883142),(371,p 0x1b356a2aaa241cc3462902946),(1111,p 0xd96b5154d11ce61a2948),(1481,p 0x9a239ce)] ?_
  decide +kernel

theorem step37494 : Forces 14 118 11 [1,6,0,4,10,8,0,0,0,9,0,3,2] [] Required := by
  refine priced 10001 [(667,p 0x6cd5a8daea92730839439c834518828c2),(333,p 0x6cd5a8daa990730839439c834518828c2),(167,p 0x316b2239ce)] ?_
  decide +kernel

theorem step70510 : Forces 14 118 12 [1,6,0,4,0,8,10,0,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step70511 : Forces 14 118 12 [1,6,11,4,0,8,10,0,0,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step70512 : Forces 14 118 12 [1,6,0,4,11,8,10,0,0,9,0,3,2] [] Required := by
  refine priced 10000 [(885,p 0x366ad46d52907128308414420834518828c2),(88,p 0xd9ab51954941c420c2c418820c2),(89,p 0xd9ab5154c841c420c24418820c2),(265,p 0x356b264210)] ?_
  decide +kernel

theorem step117034 : Forces 14 118 13 [1,6,0,4,0,8,10,11,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step117035 : Forces 14 118 13 [1,6,12,4,0,8,10,11,0,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step117036 : Forces 14 118 13 [1,6,0,4,12,8,10,11,0,9,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d96940a49c4a4c34518828c2),(1,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step117037 : Forces 14 118 13 [1,6,0,4,0,8,10,11,12,9,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step117038 : Forces 14 118 13 [1,6,0,4,0,8,10,11,0,9,12,3,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step70513 : Forces 14 118 12 [1,6,0,4,0,8,10,11,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step117034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117035⟩, True.intro⟩, step117036⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117037⟩, True.intro⟩, step117038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117039 : Forces 14 118 13 [1,6,0,4,0,8,10,0,11,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step117040 : Forces 14 118 13 [1,6,12,4,0,8,10,0,11,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step117041 : Forces 14 118 13 [1,6,0,4,12,8,10,0,11,9,0,3,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step152104 : Forces 14 118 14 [1,6,0,4,0,8,10,12,11,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step152105 : Forces 14 118 14 [1,6,13,4,0,8,10,12,11,9,0,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step152106 : Forces 14 118 14 [1,6,0,4,13,8,10,12,11,9,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x6cd5a86ad234518828c2),(278,p 0x6cd5a86ad224418820c2)] ?_
  decide +kernel

theorem step152107 : Forces 14 118 14 [1,6,0,4,0,8,10,12,11,9,13,3,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step117042 : Forces 14 118 13 [1,6,0,4,0,8,10,12,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step152104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152105⟩, True.intro⟩, step152106⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117043 : Forces 14 118 13 [1,6,0,4,0,8,10,0,11,9,12,3,2] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step70514 : Forces 14 118 12 [1,6,0,4,0,8,10,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step117039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117040⟩, True.intro⟩, step117041⟩, True.intro⟩, True.intro⟩, step117042⟩, True.intro⟩, True.intro⟩, step117043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70515 : Forces 14 118 12 [1,6,0,4,0,8,10,0,0,9,11,3,2] [] Required := by
  refine priced 20 [(2,p 0xdaa4a0e21061e39482c418820c2),(1,p 0xba6420e21061e314824418820c2)] ?_
  decide +kernel

theorem step37495 : Forces 14 118 11 [1,6,0,4,0,8,10,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step70510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70511⟩, True.intro⟩, step70512⟩, True.intro⟩, True.intro⟩, step70513⟩, step70514⟩, True.intro⟩, step70515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70516 : Forces 14 118 12 [1,6,0,4,0,8,0,10,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step70517 : Forces 14 118 12 [1,6,11,4,0,8,0,10,0,9,0,3,2] [] Required := by
  refine priced 10000 [(1333,p 0xd9ab51529282241cc3462902946),(667,p 0x1ab59525282241cc3462902946)] ?_
  decide +kernel

theorem step70518 : Forces 14 118 12 [1,6,0,4,11,8,0,10,0,9,0,3,2] [] Required := by
  refine priced 10003 [(667,p 0x366ad46cd4a0a92730839441c834618830c2),(333,p 0x1b356a2a525044839839ca24418820c2)] ?_
  decide +kernel

theorem step117044 : Forces 14 118 13 [1,6,0,4,0,8,11,10,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step117045 : Forces 14 118 13 [1,6,12,4,0,8,11,10,0,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step117046 : Forces 14 118 13 [1,6,0,4,12,8,11,10,0,9,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d96940a49c4a4c34518828c2),(1,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step117047 : Forces 14 118 13 [1,6,0,4,0,8,11,10,12,9,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step117048 : Forces 14 118 13 [1,6,0,4,0,8,11,10,0,9,12,3,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step70519 : Forces 14 118 12 [1,6,0,4,0,8,11,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step117044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117045⟩, True.intro⟩, step117046⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117047⟩, True.intro⟩, step117048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117049 : Forces 14 118 13 [1,6,0,4,0,8,0,10,11,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step117050 : Forces 14 118 13 [1,6,12,4,0,8,0,10,11,9,0,3,2] [] Required := by
  refine priced 33 [(1,p 0xd9ab50d5a4a9273111ca40c51862883142),(4,p 0x1b356a2641cc3462902946)] ?_
  decide +kernel

theorem step117051 : Forces 14 118 13 [1,6,0,4,12,8,0,10,11,9,0,3,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step117052 : Forces 14 118 13 [1,6,0,4,0,8,12,10,11,9,0,3,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step117053 : Forces 14 118 13 [1,6,0,4,0,8,0,10,11,9,12,3,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step70520 : Forces 14 118 12 [1,6,0,4,0,8,0,10,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step117049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117050⟩, True.intro⟩, step117051⟩, True.intro⟩, step117052⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70521 : Forces 14 118 12 [1,6,0,4,0,8,0,10,0,9,11,3,2] [] Required := by
  refine priced 9998 [(1111,p 0xd94941320e61e39482c418820c2),(370,p 0xa92941120e61e314824418820c2)] ?_
  decide +kernel

theorem step37496 : Forces 14 118 11 [1,6,0,4,0,8,0,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step70516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70517⟩, True.intro⟩, step70518⟩, True.intro⟩, step70519⟩, True.intro⟩, step70520⟩, True.intro⟩, step70521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70522 : Forces 14 118 12 [1,6,0,4,0,8,0,0,10,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e622394834518828c2),(2,p 0x366ad455320e61e314824418820c2),(2,p 0x1ab593447398314a1c318818c2)] ?_
  decide +kernel

theorem step70523 : Forces 14 118 12 [1,6,11,4,0,8,0,0,10,9,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x366ad435692aa92730f1ca40c51852882942),(666,p 0x6cd5a8aa641cc3462902946),(667,p 0x2239ce)] ?_
  decide +kernel

theorem step70524 : Forces 14 118 12 [1,6,0,4,11,8,0,0,10,9,0,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step70525 : Forces 14 118 12 [1,6,0,4,0,8,11,0,10,9,0,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step117054 : Forces 14 118 13 [1,6,0,4,0,8,0,11,10,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step117055 : Forces 14 118 13 [1,6,12,4,0,8,0,11,10,9,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step117056 : Forces 14 118 13 [1,6,0,4,12,8,0,11,10,9,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step152108 : Forces 14 118 14 [1,6,0,4,0,8,12,11,10,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step152109 : Forces 14 118 14 [1,6,13,4,0,8,12,11,10,9,0,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step152110 : Forces 14 118 14 [1,6,0,4,13,8,12,11,10,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step152111 : Forces 14 118 14 [1,6,0,4,0,8,12,11,10,9,13,3,2] [] Required := by
  refine priced 10005 [(455,p 0x22414834518828c2),(909,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step117057 : Forces 14 118 13 [1,6,0,4,0,8,12,11,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step152108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152109⟩, True.intro⟩, step152110⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117058 : Forces 14 118 13 [1,6,0,4,0,8,0,11,10,9,12,3,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step70526 : Forces 14 118 12 [1,6,0,4,0,8,0,11,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step117054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117055⟩, True.intro⟩, step117056⟩, True.intro⟩, step117057⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70527 : Forces 14 118 12 [1,6,0,4,0,8,0,0,10,9,11,3,2] [] Required := by
  refine priced 10001 [(417,p 0x65524e622414834518828c2),(416,p 0x55324e61e39482c418820c2),(417,p 0x4d320e61a31482c418820c2)] ?_
  decide +kernel

theorem step37497 : Forces 14 118 11 [1,6,0,4,0,8,0,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step70522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70523⟩, True.intro⟩, step70524⟩, True.intro⟩, step70525⟩, step70526⟩, True.intro⟩, True.intro⟩, step70527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37498 : Forces 14 118 11 [1,6,0,4,0,8,0,0,0,9,10,3,2] [] Required := by
  refine priced 10003 [(1071,p 0x1b55320e61e39482c418820c2),(358,p 0x174d120e61e39482c418820c2)] ?_
  decide +kernel

theorem step20255 : Forces 14 118 10 [1,6,0,4,0,8,0,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step37492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37493⟩, True.intro⟩, step37494⟩, True.intro⟩, step37495⟩, step37496⟩, step37497⟩, True.intro⟩, step37498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37499 : Forces 14 118 11 [1,6,0,4,0,8,0,0,0,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5d524e622394834518828c2),(2,p 0x6d555320e61e314824418820c2),(2,p 0x154d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step37500 : Forces 14 118 11 [1,6,10,4,0,8,0,0,0,0,9,3,2] [] Required := by
  refine collision 2 4 10 13 14 ?_
  decide +kernel

theorem step37501 : Forces 14 118 11 [1,6,0,4,10,8,0,0,0,0,9,3,2] [] Required := by
  refine collision 3 5 10 13 14 ?_
  decide +kernel

theorem step70528 : Forces 14 118 12 [1,6,0,4,0,8,10,0,0,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36dae520e250622394834518828c2),(2,p 0x36aaa4a0e21061e314824418820c2),(2,p 0x5534c841c314a1c318818c2)] ?_
  decide +kernel

theorem step70529 : Forces 14 118 12 [1,6,11,4,0,8,10,0,0,0,9,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step70530 : Forces 14 118 12 [1,6,0,4,11,8,10,0,0,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x154c842018c6)] ?_
  decide +kernel

theorem step70531 : Forces 14 118 12 [1,6,0,4,0,8,10,11,0,0,9,3,2] [] Required := by
  refine priced 10002 [(1667,p 0xdaa4a5025271e314824418820c2),(1666,p 0x5494a4294a),(1667,p 0x4a52)] ?_
  decide +kernel

theorem step152112 : Forces 14 118 14 [1,6,0,4,0,8,10,0,11,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step152113 : Forces 14 118 14 [1,6,13,4,0,8,10,0,11,0,9,3,2] [] Required := by
  refine priced 11 [(1,p 0x36529254941c420c3c62902946),(1,p 0x1b294926420e21061e3148)] ?_
  decide +kernel

theorem step152114 : Forces 14 118 14 [1,6,0,4,13,8,10,0,11,0,9,3,2] [] Required := by
  refine priced 10003 [(1429,p 0x365a924c941c420c2c418820c2),(2857,p 0x4210)] ?_
  decide +kernel

theorem step178448 : Forces 14 118 16 [1,6,0,4,0,8,10,13,11,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step178449 : Forces 14 118 16 [1,6,15,4,0,8,10,13,11,0,9,3,2] [] Required := by
  refine priced 5 [(1,p 0x1b29491a3148),(1,p 0x294a)] ?_
  decide +kernel

theorem step178450 : Forces 14 118 16 [1,6,0,4,15,8,10,13,11,0,9,3,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step178451 : Forces 14 118 16 [1,6,0,4,0,8,10,13,11,15,9,3,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step169393 : Forces 14 118 15 [1,6,0,4,0,8,10,13,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step178448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178449⟩, True.intro⟩, step178450⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178451⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152115 : Forces 14 118 14 [1,6,0,4,0,8,10,13,11,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step169393
  decide +kernel

theorem step152116 : Forces 14 118 14 [1,6,0,4,0,8,10,0,11,13,9,3,2] [] Required := by
  refine priced 10001 [(526,p 0x2a4a0e25061e39482c418820c2),(527,p 0x2a4a0e25061e394824418820c2),(526,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step117059 : Forces 14 118 13 [1,6,0,4,0,8,10,0,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step152112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152113⟩, True.intro⟩, step152114⟩, True.intro⟩, True.intro⟩, step152115⟩, True.intro⟩, step152116⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70532 : Forces 14 118 12 [1,6,0,4,0,8,10,0,11,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step117059
  decide +kernel

theorem step70533 : Forces 14 118 12 [1,6,0,4,0,8,10,0,0,11,9,3,2] [] Required := by
  refine priced 20 [(2,p 0xdaa4a0e21061e39482c418820c2),(1,p 0xba6420e21061e314824418820c2)] ?_
  decide +kernel

theorem step37502 : Forces 14 118 11 [1,6,0,4,0,8,10,0,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step70528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70529⟩, True.intro⟩, step70530⟩, True.intro⟩, True.intro⟩, step70531⟩, step70532⟩, step70533⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70534 : Forces 14 118 12 [1,6,0,4,0,8,0,10,0,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step70535 : Forces 14 118 12 [1,6,11,4,0,8,0,10,0,0,9,3,2] [] Required := by
  refine priced 10001 [(833,p 0x36b94941320e61a3148),(834,p 0x36a92941320e61a3148),(1666,p 0x12948739c294a),(1667,p 0x294a)] ?_
  decide +kernel

theorem step70536 : Forces 14 118 12 [1,6,0,4,11,8,0,10,0,0,9,3,2] [] Required := by
  refine priced 9998 [(833,p 0x1b6ca4a0990730839439c834618830c2),(2500,p 0x5494a439ce),(834,p 0x94a439ce)] ?_
  decide +kernel

theorem step70537 : Forces 14 118 12 [1,6,0,4,0,8,11,10,0,0,9,3,2] [] Required := by
  refine priced 10002 [(1667,p 0xdaa4a5025271e314824418820c2),(1666,p 0x5494a4294a),(1667,p 0x4a52)] ?_
  decide +kernel

theorem step152117 : Forces 14 118 14 [1,6,0,4,0,8,0,10,11,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step152118 : Forces 14 118 14 [1,6,13,4,0,8,0,10,11,0,9,3,2] [] Required := by
  refine priced 11 [(1,p 0x365a9229482641cc3462902946),(2,p 0x16a5111ce61a2948)] ?_
  decide +kernel

theorem step152119 : Forces 14 118 14 [1,6,0,4,13,8,0,10,11,0,9,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step152120 : Forces 14 118 14 [1,6,0,4,0,8,13,10,11,0,9,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step152121 : Forces 14 118 14 [1,6,0,4,0,8,0,10,11,13,9,3,2] [] Required := by
  refine priced 10001 [(417,p 0x1524e622414834518828c2),(416,p 0x1324e61e39482c418820c2),(417,p 0x1320e61a31482c418820c2)] ?_
  decide +kernel

theorem step117060 : Forces 14 118 13 [1,6,0,4,0,8,0,10,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step152117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152118⟩, True.intro⟩, step152119⟩, True.intro⟩, step152120⟩, True.intro⟩, True.intro⟩, step152121⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70538 : Forces 14 118 12 [1,6,0,4,0,8,0,10,11,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step117060
  decide +kernel

theorem step70539 : Forces 14 118 12 [1,6,0,4,0,8,0,10,0,11,9,3,2] [] Required := by
  refine priced 9998 [(1111,p 0xd94941320e61e39482c418820c2),(370,p 0xa92941120e61e314824418820c2)] ?_
  decide +kernel

theorem step37503 : Forces 14 118 11 [1,6,0,4,0,8,0,10,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step70534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70535⟩, True.intro⟩, step70536⟩, True.intro⟩, step70537⟩, True.intro⟩, step70538⟩, step70539⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70540 : Forces 14 118 12 [1,6,0,4,0,8,0,0,10,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step70541 : Forces 14 118 12 [1,6,11,4,0,8,0,0,10,0,9,3,2] [] Required := by
  refine priced 9999 [(312,p 0x1b35492a992730f1ca40c51852882942),(625,p 0x6cd524aa649cc3c62902946),(782,p 0x2a52924d31ce61a3148)] ?_
  decide +kernel

theorem step70542 : Forces 14 118 12 [1,6,0,4,11,8,0,0,10,0,9,3,2] [] Required := by
  refine priced 20 [(1,p 0x1b35492ea92730839439c834518828c2),(1,p 0x1b35492a992730839439c834518828c2),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step152122 : Forces 14 118 14 [1,6,0,4,0,8,11,0,10,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step152123 : Forces 14 118 14 [1,6,13,4,0,8,11,0,10,0,9,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step152124 : Forces 14 118 14 [1,6,0,4,13,8,11,0,10,0,9,3,2] [] Required := by
  refine priced 10003 [(1429,p 0x3662924c941c420c2c418820c2),(2857,p 0x4210)] ?_
  decide +kernel

theorem step178452 : Forces 14 118 16 [1,6,0,4,0,8,11,13,10,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step178453 : Forces 14 118 16 [1,6,15,4,0,8,11,13,10,0,9,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step178454 : Forces 14 118 16 [1,6,0,4,15,8,11,13,10,0,9,3,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step178455 : Forces 14 118 16 [1,6,0,4,0,8,11,13,10,15,9,3,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step169394 : Forces 14 118 15 [1,6,0,4,0,8,11,13,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step178452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178453⟩, True.intro⟩, step178454⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178455⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152125 : Forces 14 118 14 [1,6,0,4,0,8,11,13,10,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step169394
  decide +kernel

theorem step152126 : Forces 14 118 14 [1,6,0,4,0,8,11,0,10,13,9,3,2] [] Required := by
  refine priced 10001 [(526,p 0x2a4a0e25061e39482c418820c2),(527,p 0x2a4a0e25061e394824418820c2),(526,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step117061 : Forces 14 118 13 [1,6,0,4,0,8,11,0,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step152122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152123⟩, True.intro⟩, step152124⟩, True.intro⟩, True.intro⟩, step152125⟩, True.intro⟩, step152126⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70543 : Forces 14 118 12 [1,6,0,4,0,8,11,0,10,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step117061
  decide +kernel

theorem step152127 : Forces 14 118 14 [1,6,0,4,0,8,0,11,10,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step152128 : Forces 14 118 14 [1,6,13,4,0,8,0,11,10,0,9,3,2] [] Required := by
  refine priced 11 [(1,p 0x365a9229482641cc3462902946),(2,p 0x16a5111ce61a2948)] ?_
  decide +kernel

theorem step152129 : Forces 14 118 14 [1,6,0,4,13,8,0,11,10,0,9,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step152130 : Forces 14 118 14 [1,6,0,4,0,8,13,11,10,0,9,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step152131 : Forces 14 118 14 [1,6,0,4,0,8,0,11,10,13,9,3,2] [] Required := by
  refine priced 10001 [(417,p 0x1524e622414834518828c2),(416,p 0x1324e61e39482c418820c2),(417,p 0x1320e61a31482c418820c2)] ?_
  decide +kernel

theorem step117062 : Forces 14 118 13 [1,6,0,4,0,8,0,11,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step152127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152128⟩, True.intro⟩, step152129⟩, True.intro⟩, step152130⟩, True.intro⟩, True.intro⟩, step152131⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70544 : Forces 14 118 12 [1,6,0,4,0,8,0,11,10,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step117062
  decide +kernel

theorem step70545 : Forces 14 118 12 [1,6,0,4,0,8,0,0,10,11,9,3,2] [] Required := by
  refine priced 10001 [(417,p 0x65524e622414834518828c2),(416,p 0x55324e61e39482c418820c2),(417,p 0x4d320e61a31482c418820c2)] ?_
  decide +kernel

theorem step37504 : Forces 14 118 11 [1,6,0,4,0,8,0,0,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step70540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70541⟩, True.intro⟩, step70542⟩, True.intro⟩, step70543⟩, step70544⟩, True.intro⟩, step70545⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37505 : Forces 14 118 11 [1,6,0,4,0,8,0,0,0,10,9,3,2] [] Required := by
  refine priced 10003 [(1071,p 0x1b55320e61e39482c418820c2),(358,p 0x174d120e61e39482c418820c2)] ?_
  decide +kernel

theorem step20256 : Forces 14 118 10 [1,6,0,4,0,8,0,0,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step37499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37500⟩, True.intro⟩, step37501⟩, True.intro⟩, step37502⟩, step37503⟩, step37504⟩, step37505⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
