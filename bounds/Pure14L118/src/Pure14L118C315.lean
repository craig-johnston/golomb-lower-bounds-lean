import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7753 : Forces 14 118 9 [1,3,0,6,0,0,0,0,5,0,0,7,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa9a2394834518828c2),(2,p 0x1b6ca524aa689e314824418820c2),(2,p 0x1b294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step7754 : Forces 14 118 9 [1,3,8,6,0,0,0,0,5,0,0,7,2] [] Required := by
  refine priced 10002 [(30,p 0xdb66a926d55531ca40e51862883142),(31,p 0xdb66a925d55531ca40e51862883142),(427,p 0xdb66a925554d118a40c51852882942),(183,p 0xdb662925534d118a40c51852882942),(183,p 0x36d94a4954d14452902946),(122,p 0x36d94a4954d13c52902946),(365,p 0x6d729492689e314a),(244,p 0x6d529492689e314a),(61,p 0x294a2279a294a)] ?_
  decide +kernel

theorem step7755 : Forces 14 118 9 [1,3,0,6,8,0,0,0,5,0,0,7,2] [] Required := by
  refine priced 10000 [(110,p 0xdb66a925d54c9314498834618830c2),(769,p 0xdb66a925d54c8314398834518828c2),(165,p 0xdaa52924d33c6314318824418820c2),(220,p 0x2d6b2239ce)] ?_
  decide +kernel

theorem step29752 : Forces 14 118 11 [1,3,0,6,0,8,0,0,5,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step29753 : Forces 14 118 11 [1,3,10,6,0,8,0,0,5,0,0,7,2] [] Required := by
  refine priced 9996 [(508,p 0x6db35492ea9473111ca40c51862883142),(678,p 0x36b94a493447398314a),(170,p 0x36a94a493447398314a),(169,p 0x32a94a493447398314a),(509,p 0x32a94a4933c7398314a),(169,p 0xc94a5133c7398314a)] ?_
  decide +kernel

theorem step29754 : Forces 14 118 11 [1,3,0,6,10,8,0,0,5,0,0,7,2] [] Required := by
  refine priced 10000 [(455,p 0x6db35492ea92730939441c834618830c2),(454,p 0x6db35492ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step54991 : Forces 14 118 12 [1,3,0,6,0,8,10,0,5,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step54992 : Forces 14 118 12 [1,3,11,6,0,8,10,0,5,0,0,7,2] [] Required := by
  refine priced 20 [(1,p 0x36d9aa49729071483111ca40c51862883142),(2,p 0x36b94a49321071a2948),(1,p 0xcaa52924c841c294a)] ?_
  decide +kernel

theorem step54993 : Forces 14 118 12 [1,3,0,6,11,8,10,0,5,0,0,7,2] [] Required := by
  refine priced 9998 [(769,p 0x36d9aa497290714830941442083c618830c2),(769,p 0x2e5294),(1539,p 0x5ad6)] ?_
  decide +kernel

theorem step95056 : Forces 14 118 13 [1,3,0,6,0,8,10,11,5,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step95057 : Forces 14 118 13 [1,3,12,6,0,8,10,11,5,0,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step95058 : Forces 14 118 13 [1,3,0,6,12,8,10,11,5,0,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step95059 : Forces 14 118 13 [1,3,0,6,0,8,10,11,5,12,0,7,2] [] Required := by
  refine priced 102 [(5,p 0xd9ab50d5a46ad02d6726414834618830c2),(3,p 0x366ad42d691e314824418820c2),(4,p 0x1b2d6a1a294824418820c2)] ?_
  decide +kernel

theorem step95060 : Forces 14 118 13 [1,3,0,6,0,8,10,11,5,0,12,7,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step54994 : Forces 14 118 12 [1,3,0,6,0,8,10,11,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step95056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95057⟩, True.intro⟩, step95058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95059⟩, step95060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54995 : Forces 14 118 12 [1,3,0,6,0,8,10,0,5,11,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e29061e394834518828c2)] ?_
  decide +kernel

theorem step54996 : Forces 14 118 12 [1,3,0,6,0,8,10,0,5,0,11,7,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step29755 : Forces 14 118 11 [1,3,0,6,0,8,10,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step54991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54992⟩, True.intro⟩, step54993⟩, True.intro⟩, True.intro⟩, step54994⟩, True.intro⟩, step54995⟩, step54996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54997 : Forces 14 118 12 [1,3,0,6,0,8,0,10,5,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step54998 : Forces 14 118 12 [1,3,11,6,0,8,0,10,5,0,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step54999 : Forces 14 118 12 [1,3,0,6,11,8,0,10,5,0,0,7,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(185,p 0x6d529492641cc24418820c2),(185,p 0xb5ac39ce),(370,p 0x5ad6)] ?_
  decide +kernel

theorem step95061 : Forces 14 118 13 [1,3,0,6,0,8,11,10,5,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step95062 : Forces 14 118 13 [1,3,12,6,0,8,11,10,5,0,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step95063 : Forces 14 118 13 [1,3,0,6,12,8,11,10,5,0,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step95064 : Forces 14 118 13 [1,3,0,6,0,8,11,10,5,12,0,7,2] [] Required := by
  refine priced 102 [(5,p 0xd9ab50d5a46ad02d6726414834618830c2),(3,p 0x366ad42d691e314824418820c2),(4,p 0x1b2d6a1a294824418820c2)] ?_
  decide +kernel

theorem step95065 : Forces 14 118 13 [1,3,0,6,0,8,11,10,5,0,12,7,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step55000 : Forces 14 118 12 [1,3,0,6,0,8,11,10,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step95061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95062⟩, True.intro⟩, step95063⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95064⟩, step95065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55001 : Forces 14 118 12 [1,3,0,6,0,8,0,10,5,11,0,7,2] [] Required := by
  refine priced 10004 [(417,p 0x366ad435691ab41528e626414834618830c2),(139,p 0x366ad435691ab41528e622394834618830c2),(277,p 0x1b356a16b49324e61a314824418820c2),(278,p 0xd98b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step95066 : Forces 14 118 13 [1,3,0,6,0,8,0,10,5,0,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step95067 : Forces 14 118 13 [1,3,12,6,0,8,0,10,5,0,11,7,2] [] Required := by
  refine collision 2 4 10 12 18 ?_
  decide +kernel

theorem step95068 : Forces 14 118 13 [1,3,0,6,12,8,0,10,5,0,11,7,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step95069 : Forces 14 118 13 [1,3,0,6,0,8,12,10,5,0,11,7,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step95070 : Forces 14 118 13 [1,3,0,6,0,8,0,10,5,12,11,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step55002 : Forces 14 118 12 [1,3,0,6,0,8,0,10,5,0,11,7,2] [] Required := by
  refine splitGap ?_ step95066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95067⟩, True.intro⟩, step95068⟩, True.intro⟩, step95069⟩, True.intro⟩, True.intro⟩, step95070⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29756 : Forces 14 118 11 [1,3,0,6,0,8,0,10,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step54997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54998⟩, True.intro⟩, step54999⟩, True.intro⟩, step55000⟩, True.intro⟩, True.intro⟩, step55001⟩, step55002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29757 : Forces 14 118 11 [1,3,0,6,0,8,0,0,5,10,0,7,2] [] Required := by
  refine priced 40 [(1,p 0x6cd5a86ad25d528e622394834618830c2),(1,p 0x6cd5a86ad25d524e622394834518828c2),(2,p 0x6cd5a86ad25d524e61e31482c518828c2)] ?_
  decide +kernel

theorem step55003 : Forces 14 118 12 [1,3,0,6,0,8,0,0,5,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step55004 : Forces 14 118 12 [1,3,11,6,0,8,0,0,5,0,10,7,2] [] Required := by
  refine collision 2 4 10 12 17 ?_
  decide +kernel

theorem step55005 : Forces 14 118 12 [1,3,0,6,11,8,0,0,5,0,10,7,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step55006 : Forces 14 118 12 [1,3,0,6,0,8,11,0,5,0,10,7,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step95071 : Forces 14 118 13 [1,3,0,6,0,8,0,11,5,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step95072 : Forces 14 118 13 [1,3,12,6,0,8,0,11,5,0,10,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step95073 : Forces 14 118 13 [1,3,0,6,12,8,0,11,5,0,10,7,2] [] Required := by
  refine priced 42 [(3,p 0xd9aa48d520a92730939441c834618830c2),(1,p 0x1729492639cc24418820c2)] ?_
  decide +kernel

theorem step137376 : Forces 14 118 14 [1,3,0,6,0,8,12,11,5,0,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step137377 : Forces 14 118 14 [1,3,13,6,0,8,12,11,5,0,10,7,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step137378 : Forces 14 118 14 [1,3,0,6,13,8,12,11,5,0,10,7,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step137379 : Forces 14 118 14 [1,3,0,6,0,8,12,11,5,13,10,7,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step95074 : Forces 14 118 13 [1,3,0,6,0,8,12,11,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step137376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137377⟩, True.intro⟩, step137378⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137379⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95075 : Forces 14 118 13 [1,3,0,6,0,8,0,11,5,12,10,7,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step55007 : Forces 14 118 12 [1,3,0,6,0,8,0,11,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step95071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95072⟩, True.intro⟩, step95073⟩, True.intro⟩, step95074⟩, True.intro⟩, True.intro⟩, step95075⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55008 : Forces 14 118 12 [1,3,0,6,0,8,0,0,5,11,10,7,2] [] Required := by
  refine priced 10001 [(417,p 0x65524e622414834518828c2),(416,p 0x55324e61e39482c418820c2),(417,p 0x4d320e61a31482c418820c2)] ?_
  decide +kernel

theorem step29758 : Forces 14 118 11 [1,3,0,6,0,8,0,0,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step55003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55004⟩, True.intro⟩, step55005⟩, True.intro⟩, step55006⟩, step55007⟩, True.intro⟩, step55008⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16013 : Forces 14 118 10 [1,3,0,6,0,8,0,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step29752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29753⟩, True.intro⟩, step29754⟩, True.intro⟩, step29755⟩, step29756⟩, True.intro⟩, step29757⟩, step29758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7756 : Forces 14 118 9 [1,3,0,6,0,8,0,0,5,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step16013
  decide +kernel

theorem step29759 : Forces 14 118 11 [1,3,0,6,0,0,8,0,5,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step29760 : Forces 14 118 11 [1,3,10,6,0,0,8,0,5,0,0,7,2] [] Required := by
  refine priced 10000 [(1429,p 0xdae52924c941c79e2948),(1428,p 0xdaa52924c841c79a2948)] ?_
  decide +kernel

theorem step29761 : Forces 14 118 11 [1,3,0,6,10,0,8,0,5,0,0,7,2] [] Required := by
  refine priced 10000 [(741,p 0x6db35492a520e4c831439882c518828c2),(370,p 0x6db2d492a4a0e4c831439882c518828c2),(370,p 0xb5ac4210)] ?_
  decide +kernel

theorem step55009 : Forces 14 118 12 [1,3,0,6,0,10,8,0,5,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step55010 : Forces 14 118 12 [1,3,11,6,0,10,8,0,5,0,0,7,2] [] Required := by
  refine priced 20 [(1,p 0x36d9aa49729071483111ca40c51862883142),(2,p 0x36b94a49321071a2948),(1,p 0xcaa52924c841c294a)] ?_
  decide +kernel

theorem step55011 : Forces 14 118 12 [1,3,0,6,11,10,8,0,5,0,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x36d9aa4952907128308414420834518828c2)] ?_
  decide +kernel

theorem step95076 : Forces 14 118 13 [1,3,0,6,0,10,8,11,5,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step95077 : Forces 14 118 13 [1,3,12,6,0,10,8,11,5,0,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step95078 : Forces 14 118 13 [1,3,0,6,12,10,8,11,5,0,0,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step95079 : Forces 14 118 13 [1,3,0,6,0,10,8,11,5,12,0,7,2] [] Required := by
  refine priced 102 [(5,p 0xd9ab50d5a46ad02d6726414834618830c2),(3,p 0x366ad42d691e314824418820c2),(4,p 0x1b2d6a1a294824418820c2)] ?_
  decide +kernel

theorem step95080 : Forces 14 118 13 [1,3,0,6,0,10,8,11,5,0,12,7,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step55012 : Forces 14 118 12 [1,3,0,6,0,10,8,11,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step95076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95077⟩, True.intro⟩, step95078⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95079⟩, step95080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55013 : Forces 14 118 12 [1,3,0,6,0,10,8,0,5,11,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e29061e39482c518828c2)] ?_
  decide +kernel

theorem step55014 : Forces 14 118 12 [1,3,0,6,0,10,8,0,5,0,11,7,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step29762 : Forces 14 118 11 [1,3,0,6,0,10,8,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step55009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55010⟩, True.intro⟩, step55011⟩, True.intro⟩, True.intro⟩, step55012⟩, True.intro⟩, step55013⟩, step55014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55015 : Forces 14 118 12 [1,3,0,6,0,0,8,10,5,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step55016 : Forces 14 118 12 [1,3,11,6,0,0,8,10,5,0,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step95081 : Forces 14 118 13 [1,3,0,6,11,0,8,10,5,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step95082 : Forces 14 118 13 [1,3,12,6,11,0,8,10,5,0,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step95083 : Forces 14 118 13 [1,3,0,6,11,12,8,10,5,0,0,7,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step95084 : Forces 14 118 13 [1,3,0,6,11,0,8,10,5,12,0,7,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step137380 : Forces 14 118 14 [1,3,0,6,11,0,8,10,5,0,12,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step137381 : Forces 14 118 14 [1,3,13,6,11,0,8,10,5,0,12,7,2] [] Required := by
  refine collision 2 4 10 12 19 ?_
  decide +kernel

theorem step137382 : Forces 14 118 14 [1,3,0,6,11,13,8,10,5,0,12,7,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step137383 : Forces 14 118 14 [1,3,0,6,11,0,8,10,5,13,12,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step95085 : Forces 14 118 13 [1,3,0,6,11,0,8,10,5,0,12,7,2] [] Required := by
  refine splitGap ?_ step137380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137381⟩, True.intro⟩, True.intro⟩, step137382⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137383⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55017 : Forces 14 118 12 [1,3,0,6,11,0,8,10,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step95081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95082⟩, True.intro⟩, True.intro⟩, step95083⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95084⟩, step95085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95086 : Forces 14 118 13 [1,3,0,6,0,11,8,10,5,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step95087 : Forces 14 118 13 [1,3,12,6,0,11,8,10,5,0,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step95088 : Forces 14 118 13 [1,3,0,6,12,11,8,10,5,0,0,7,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step95089 : Forces 14 118 13 [1,3,0,6,0,11,8,10,5,12,0,7,2] [] Required := by
  refine priced 102 [(5,p 0xd9ab50d5a46ad02d6726414834618830c2),(3,p 0x366ad42d691e314824418820c2),(4,p 0x1b2d6a1a294824418820c2)] ?_
  decide +kernel

theorem step95090 : Forces 14 118 13 [1,3,0,6,0,11,8,10,5,0,12,7,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step55018 : Forces 14 118 12 [1,3,0,6,0,11,8,10,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step95086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95087⟩, True.intro⟩, step95088⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95089⟩, step95090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55019 : Forces 14 118 12 [1,3,0,6,0,0,8,10,5,11,0,7,2] [] Required := by
  refine priced 9997 [(221,p 0x366ad435691ab40b59caa6414834618830c2),(73,p 0x366ad435691ab40b59caa6414834518828c2),(441,p 0x1b356a1ab48b5a09a239482c518828c2),(441,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step55020 : Forces 14 118 12 [1,3,0,6,0,0,8,10,5,0,11,7,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step29763 : Forces 14 118 11 [1,3,0,6,0,0,8,10,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step55015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55016⟩, True.intro⟩, step55017⟩, step55018⟩, True.intro⟩, True.intro⟩, True.intro⟩, step55019⟩, step55020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29764 : Forces 14 118 11 [1,3,0,6,0,0,8,0,5,10,0,7,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a86ad254a41c99e39482c518828c2),(1,p 0x6cd5a85ad254a41c99e39482c418820c2)] ?_
  decide +kernel

theorem step55021 : Forces 14 118 12 [1,3,0,6,0,0,8,0,5,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step55022 : Forces 14 118 12 [1,3,11,6,0,0,8,0,5,0,10,7,2] [] Required := by
  refine collision 2 4 10 12 17 ?_
  decide +kernel

theorem step55023 : Forces 14 118 12 [1,3,0,6,11,0,8,0,5,0,10,7,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step55024 : Forces 14 118 12 [1,3,0,6,0,11,8,0,5,0,10,7,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step55025 : Forces 14 118 12 [1,3,0,6,0,0,8,11,5,0,10,7,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step55026 : Forces 14 118 12 [1,3,0,6,0,0,8,0,5,11,10,7,2] [] Required := by
  refine priced 6 [(1,p 0x54941c89e314824418820c2)] ?_
  decide +kernel

theorem step29765 : Forces 14 118 11 [1,3,0,6,0,0,8,0,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step55021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55022⟩, True.intro⟩, step55023⟩, step55024⟩, True.intro⟩, step55025⟩, True.intro⟩, step55026⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16014 : Forces 14 118 10 [1,3,0,6,0,0,8,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step29759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29760⟩, True.intro⟩, step29761⟩, step29762⟩, True.intro⟩, step29763⟩, True.intro⟩, step29764⟩, step29765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7757 : Forces 14 118 9 [1,3,0,6,0,0,8,0,5,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step16014
  decide +kernel

theorem step29766 : Forces 14 118 11 [1,3,0,6,0,0,0,8,5,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step29767 : Forces 14 118 11 [1,3,10,6,0,0,0,8,5,0,0,7,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step29768 : Forces 14 118 11 [1,3,0,6,10,0,0,8,5,0,0,7,2] [] Required := by
  refine priced 10002 [(426,p 0x6db35491aa4154c9314418834618830c2),(354,p 0x6db354916a4154c831439882c518828c2),(284,p 0x1b54a52499e318a24418820c2),(213,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step55027 : Forces 14 118 12 [1,3,0,6,0,10,0,8,5,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step55028 : Forces 14 118 12 [1,3,11,6,0,10,0,8,5,0,0,7,2] [] Required := by
  refine priced 5 [(1,p 0x6d7294914a41320e61a3148),(1,p 0x5ca528294a)] ?_
  decide +kernel

theorem step55029 : Forces 14 118 12 [1,3,0,6,11,10,0,8,5,0,0,7,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(185,p 0x6d529492641cc24418820c2),(185,p 0xb5ac39ce),(370,p 0x5ad6)] ?_
  decide +kernel

theorem step95091 : Forces 14 118 13 [1,3,0,6,0,10,11,8,5,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step95092 : Forces 14 118 13 [1,3,12,6,0,10,11,8,5,0,0,7,2] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step95093 : Forces 14 118 13 [1,3,0,6,12,10,11,8,5,0,0,7,2] [] Required := by
  refine priced 10002 [(625,p 0x6db35491aa40a51c528c34618830c2),(417,p 0xdae529224418820c2)] ?_
  decide +kernel

theorem step95094 : Forces 14 118 13 [1,3,0,6,0,10,11,8,5,12,0,7,2] [] Required := by
  refine priced 9996 [(370,p 0xd9ab50d5a46ad02d6726414834618830c2),(741,p 0x1b356a1e314824418820c2),(185,p 0x1b2d6a1a314824418820c2)] ?_
  decide +kernel

theorem step95095 : Forces 14 118 13 [1,3,0,6,0,10,11,8,5,0,12,7,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step55030 : Forces 14 118 12 [1,3,0,6,0,10,11,8,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step95091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95092⟩, True.intro⟩, step95093⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95094⟩, step95095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55031 : Forces 14 118 12 [1,3,0,6,0,10,0,8,5,11,0,7,2] [] Required := by
  refine priced 10004 [(417,p 0x366ad435691ab41528e626414834618830c2),(139,p 0x366ad435691ab41528e622394834618830c2),(277,p 0x1b356a16b49324e61a314824418820c2),(278,p 0xd98b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step95096 : Forces 14 118 13 [1,3,0,6,0,10,0,8,5,0,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step95097 : Forces 14 118 13 [1,3,12,6,0,10,0,8,5,0,11,7,2] [] Required := by
  refine collision 2 4 10 12 18 ?_
  decide +kernel

theorem step95098 : Forces 14 118 13 [1,3,0,6,12,10,0,8,5,0,11,7,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step95099 : Forces 14 118 13 [1,3,0,6,0,10,12,8,5,0,11,7,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step95100 : Forces 14 118 13 [1,3,0,6,0,10,0,8,5,12,11,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step55032 : Forces 14 118 12 [1,3,0,6,0,10,0,8,5,0,11,7,2] [] Required := by
  refine splitGap ?_ step95096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95097⟩, True.intro⟩, step95098⟩, True.intro⟩, step95099⟩, True.intro⟩, True.intro⟩, step95100⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29769 : Forces 14 118 11 [1,3,0,6,0,10,0,8,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step55027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55028⟩, True.intro⟩, step55029⟩, True.intro⟩, step55030⟩, True.intro⟩, True.intro⟩, step55031⟩, step55032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55033 : Forces 14 118 12 [1,3,0,6,0,0,10,8,5,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step55034 : Forces 14 118 12 [1,3,11,6,0,0,10,8,5,0,0,7,2] [] Required := by
  refine priced 10000 [(714,p 0x36c94a48a52089a2948),(1429,p 0x36a94a48a52089a2948),(714,p 0x36a94a48a5207962948)] ?_
  decide +kernel

theorem step95101 : Forces 14 118 13 [1,3,0,6,11,0,10,8,5,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step95102 : Forces 14 118 13 [1,3,12,6,11,0,10,8,5,0,0,7,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step95103 : Forces 14 118 13 [1,3,0,6,11,12,10,8,5,0,0,7,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step95104 : Forces 14 118 13 [1,3,0,6,11,0,10,8,5,12,0,7,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step163493 : Forces 14 118 15 [1,3,0,6,11,0,10,8,5,0,12,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step163494 : Forces 14 118 15 [1,3,14,6,11,0,10,8,5,0,12,7,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step163495 : Forces 14 118 15 [1,3,0,6,11,14,10,8,5,0,12,7,2] [] Required := by
  refine priced 10004 [(870,p 0xd9aa48b520528e34518828c2),(217,p 0x2a529224418820c2)] ?_
  decide +kernel

theorem step163496 : Forces 14 118 15 [1,3,0,6,11,0,10,8,5,14,12,7,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step137384 : Forces 14 118 14 [1,3,0,6,11,0,10,8,5,0,12,7,2] [] Required := by
  refine splitGap ?_ step163493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163494⟩, True.intro⟩, True.intro⟩, step163495⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163496⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95105 : Forces 14 118 13 [1,3,0,6,11,0,10,8,5,0,12,7,2] [] Required := by
  refine advance 7 9 ?_ step137384
  decide +kernel

theorem step55035 : Forces 14 118 12 [1,3,0,6,11,0,10,8,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step95101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95102⟩, True.intro⟩, True.intro⟩, step95103⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95104⟩, step95105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95106 : Forces 14 118 13 [1,3,0,6,0,11,10,8,5,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step95107 : Forces 14 118 13 [1,3,12,6,0,11,10,8,5,0,0,7,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step95108 : Forces 14 118 13 [1,3,0,6,12,11,10,8,5,0,0,7,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step95109 : Forces 14 118 13 [1,3,0,6,0,11,10,8,5,12,0,7,2] [] Required := by
  refine priced 9996 [(370,p 0xd9ab50d5a46ad02d6726414834618830c2),(741,p 0x1b356a1e314824418820c2),(185,p 0x1b2d6a1a314824418820c2)] ?_
  decide +kernel

theorem step95110 : Forces 14 118 13 [1,3,0,6,0,11,10,8,5,0,12,7,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step55036 : Forces 14 118 12 [1,3,0,6,0,11,10,8,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step95106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95107⟩, True.intro⟩, step95108⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95109⟩, step95110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55037 : Forces 14 118 12 [1,3,0,6,0,0,10,8,5,11,0,7,2] [] Required := by
  refine priced 9997 [(221,p 0x366ad435691ab40b59caa6414834618830c2),(73,p 0x366ad435691ab40b59caa6414834518828c2),(441,p 0x1b356a1ab48b5a09a239482c518828c2),(441,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step55038 : Forces 14 118 12 [1,3,0,6,0,0,10,8,5,0,11,7,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step29770 : Forces 14 118 11 [1,3,0,6,0,0,10,8,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step55033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55034⟩, True.intro⟩, step55035⟩, step55036⟩, True.intro⟩, True.intro⟩, True.intro⟩, step55037⟩, step55038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29771 : Forces 14 118 11 [1,3,0,6,0,0,0,8,5,10,0,7,2] [] Required := by
  refine priced 10002 [(313,p 0x6cd5a86ad235682aaa2414834618830c2),(156,p 0x6cd5a86ad235682aaa2414834518828c2),(312,p 0x6cd5a86ad22d682a9a231482c518828c2),(313,p 0x1b2d6a2689a294824418820c2)] ?_
  decide +kernel

theorem step55039 : Forces 14 118 12 [1,3,0,6,0,0,0,8,5,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step55040 : Forces 14 118 12 [1,3,11,6,0,0,0,8,5,0,10,7,2] [] Required := by
  refine collision 2 4 10 12 17 ?_
  decide +kernel

theorem step55041 : Forces 14 118 12 [1,3,0,6,11,0,0,8,5,0,10,7,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step95111 : Forces 14 118 13 [1,3,0,6,0,11,0,8,5,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step95112 : Forces 14 118 13 [1,3,12,6,0,11,0,8,5,0,10,7,2] [] Required := by
  refine priced 3 [(1,p 0xb94a4911ce61a2948)] ?_
  decide +kernel

theorem step95113 : Forces 14 118 13 [1,3,0,6,12,11,0,8,5,0,10,7,2] [] Required := by
  refine priced 42 [(3,p 0xd9aa48d520a92730939441c834618830c2),(1,p 0x1729492639cc24418820c2)] ?_
  decide +kernel

theorem step163497 : Forces 14 118 15 [1,3,0,6,0,11,12,8,5,0,10,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step163498 : Forces 14 118 15 [1,3,14,6,0,11,12,8,5,0,10,7,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step163499 : Forces 14 118 15 [1,3,0,6,14,11,12,8,5,0,10,7,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step163500 : Forces 14 118 15 [1,3,0,6,0,11,12,8,5,14,10,7,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step137385 : Forces 14 118 14 [1,3,0,6,0,11,12,8,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step163497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163498⟩, True.intro⟩, step163499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163500⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95114 : Forces 14 118 13 [1,3,0,6,0,11,12,8,5,0,10,7,2] [] Required := by
  refine advance 7 9 ?_ step137385
  decide +kernel

theorem step95115 : Forces 14 118 13 [1,3,0,6,0,11,0,8,5,12,10,7,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step55042 : Forces 14 118 12 [1,3,0,6,0,11,0,8,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step95111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95112⟩, True.intro⟩, step95113⟩, True.intro⟩, step95114⟩, True.intro⟩, True.intro⟩, step95115⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55043 : Forces 14 118 12 [1,3,0,6,0,0,11,8,5,0,10,7,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step55044 : Forces 14 118 12 [1,3,0,6,0,0,0,8,5,11,10,7,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step29772 : Forces 14 118 11 [1,3,0,6,0,0,0,8,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step55039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55040⟩, True.intro⟩, step55041⟩, step55042⟩, step55043⟩, True.intro⟩, True.intro⟩, step55044⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16015 : Forces 14 118 10 [1,3,0,6,0,0,0,8,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step29766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29767⟩, True.intro⟩, step29768⟩, step29769⟩, step29770⟩, True.intro⟩, True.intro⟩, step29771⟩, step29772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7758 : Forces 14 118 9 [1,3,0,6,0,0,0,8,5,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step16015
  decide +kernel

theorem step7759 : Forces 14 118 9 [1,3,0,6,0,0,0,0,5,8,0,7,2] [] Required := by
  refine priced 10003 [(526,p 0xd9ab50d5a4baa9a2394834518828c2),(527,p 0xd9ab50d5a4aaa99e31482c518828c2)] ?_
  decide +kernel

theorem step29773 : Forces 14 118 11 [1,3,0,6,0,0,0,0,5,0,8,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa9a2394834518828c2),(2,p 0x6ca524aa689e314824418820c2),(2,p 0x294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step29774 : Forces 14 118 11 [1,3,10,6,0,0,0,0,5,0,8,7,2] [] Required := by
  refine priced 9999 [(593,p 0x366a925d34d11ca40a51852882942),(85,p 0xd96a4974d33c62902946),(169,p 0x6cb524aa699e3148),(170,p 0x6cb5249a689e3148),(593,p 0xb5289a279a2948),(85,p 0x2679a294a)] ?_
  decide +kernel

theorem step55045 : Forces 14 118 12 [1,3,0,6,10,0,0,0,5,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d54c8314398834518828c2),(2,p 0x365292553447314318824418820c2),(2,p 0x294a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step55046 : Forces 14 118 12 [1,3,11,6,10,0,0,0,5,0,8,7,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step55047 : Forces 14 118 12 [1,3,0,6,10,11,0,0,5,0,8,7,2] [] Required := by
  refine priced 10 [(1,p 0x1b35492e992730839439c834518828c2),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step55048 : Forces 14 118 12 [1,3,0,6,10,0,11,0,5,0,8,7,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e4c731439882c518828c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step55049 : Forces 14 118 12 [1,3,0,6,10,0,0,11,5,0,8,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step55050 : Forces 14 118 12 [1,3,0,6,10,0,0,0,5,11,8,7,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step29775 : Forces 14 118 11 [1,3,0,6,10,0,0,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step55045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55046⟩, True.intro⟩, True.intro⟩, step55047⟩, step55048⟩, step55049⟩, True.intro⟩, step55050⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55051 : Forces 14 118 12 [1,3,0,6,0,10,0,0,5,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step55052 : Forces 14 118 12 [1,3,11,6,0,10,0,0,5,0,8,7,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step55053 : Forces 14 118 12 [1,3,0,6,11,10,0,0,5,0,8,7,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step95116 : Forces 14 118 13 [1,3,0,6,0,10,11,0,5,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step95117 : Forces 14 118 13 [1,3,12,6,0,10,11,0,5,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step137386 : Forces 14 118 14 [1,3,0,6,12,10,11,0,5,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step137387 : Forces 14 118 14 [1,3,13,6,12,10,11,0,5,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step137388 : Forces 14 118 14 [1,3,0,6,12,10,11,13,5,0,8,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step137389 : Forces 14 118 14 [1,3,0,6,12,10,11,0,5,13,8,7,2] [] Required := by
  refine collision 3 6 9 12 28 ?_
  decide +kernel

theorem step95118 : Forces 14 118 13 [1,3,0,6,12,10,11,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step137386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137387⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137388⟩, True.intro⟩, step137389⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95119 : Forces 14 118 13 [1,3,0,6,0,10,11,12,5,0,8,7,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step95120 : Forces 14 118 13 [1,3,0,6,0,10,11,0,5,12,8,7,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step55054 : Forces 14 118 12 [1,3,0,6,0,10,11,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step95116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95117⟩, True.intro⟩, step95118⟩, True.intro⟩, True.intro⟩, step95119⟩, True.intro⟩, step95120⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95121 : Forces 14 118 13 [1,3,0,6,0,10,0,11,5,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step95122 : Forces 14 118 13 [1,3,12,6,0,10,0,11,5,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step137390 : Forces 14 118 14 [1,3,0,6,12,10,0,11,5,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step137391 : Forces 14 118 14 [1,3,13,6,12,10,0,11,5,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step163501 : Forces 14 118 15 [1,3,0,6,12,10,13,11,5,0,8,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step163502 : Forces 14 118 15 [1,3,14,6,12,10,13,11,5,0,8,7,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step163503 : Forces 14 118 15 [1,3,0,6,12,10,13,11,5,14,8,7,2] [] Required := by
  refine collision 6 9 9 12 29 ?_
  decide +kernel

theorem step137392 : Forces 14 118 14 [1,3,0,6,12,10,13,11,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step163501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163502⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163503⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137393 : Forces 14 118 14 [1,3,0,6,12,10,0,11,5,13,8,7,2] [] Required := by
  refine collision 3 6 9 12 28 ?_
  decide +kernel

theorem step95123 : Forces 14 118 13 [1,3,0,6,12,10,0,11,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step137390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137391⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137392⟩, True.intro⟩, True.intro⟩, step137393⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137394 : Forces 14 118 14 [1,3,0,6,0,10,12,11,5,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step137395 : Forces 14 118 14 [1,3,13,6,0,10,12,11,5,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step137396 : Forces 14 118 14 [1,3,0,6,13,10,12,11,5,0,8,7,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step137397 : Forces 14 118 14 [1,3,0,6,0,10,12,11,5,13,8,7,2] [] Required := by
  refine collision 6 9 9 12 28 ?_
  decide +kernel

theorem step95124 : Forces 14 118 13 [1,3,0,6,0,10,12,11,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step137394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137395⟩, True.intro⟩, step137396⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137397⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95125 : Forces 14 118 13 [1,3,0,6,0,10,0,11,5,12,8,7,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step55055 : Forces 14 118 12 [1,3,0,6,0,10,0,11,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step95121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95122⟩, True.intro⟩, step95123⟩, True.intro⟩, step95124⟩, True.intro⟩, True.intro⟩, step95125⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55056 : Forces 14 118 12 [1,3,0,6,0,10,0,0,5,11,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step29776 : Forces 14 118 11 [1,3,0,6,0,10,0,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step55051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55052⟩, True.intro⟩, step55053⟩, True.intro⟩, step55054⟩, step55055⟩, True.intro⟩, step55056⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55057 : Forces 14 118 12 [1,3,0,6,0,0,10,0,5,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step55058 : Forces 14 118 12 [1,3,11,6,0,0,10,0,5,0,8,7,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step55059 : Forces 14 118 12 [1,3,0,6,11,0,10,0,5,0,8,7,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step95126 : Forces 14 118 13 [1,3,0,6,0,11,10,0,5,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step95127 : Forces 14 118 13 [1,3,12,6,0,11,10,0,5,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step137398 : Forces 14 118 14 [1,3,0,6,12,11,10,0,5,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step137399 : Forces 14 118 14 [1,3,13,6,12,11,10,0,5,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step137400 : Forces 14 118 14 [1,3,0,6,12,11,10,13,5,0,8,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step137401 : Forces 14 118 14 [1,3,0,6,12,11,10,0,5,13,8,7,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step95128 : Forces 14 118 13 [1,3,0,6,12,11,10,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step137398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137399⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137400⟩, True.intro⟩, step137401⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95129 : Forces 14 118 13 [1,3,0,6,0,11,10,12,5,0,8,7,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step95130 : Forces 14 118 13 [1,3,0,6,0,11,10,0,5,12,8,7,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step55060 : Forces 14 118 12 [1,3,0,6,0,11,10,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step95126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95127⟩, True.intro⟩, step95128⟩, True.intro⟩, True.intro⟩, step95129⟩, True.intro⟩, step95130⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95131 : Forces 14 118 13 [1,3,0,6,0,0,10,11,5,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step95132 : Forces 14 118 13 [1,3,12,6,0,0,10,11,5,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step137402 : Forces 14 118 14 [1,3,0,6,12,0,10,11,5,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step137403 : Forces 14 118 14 [1,3,13,6,12,0,10,11,5,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step163504 : Forces 14 118 15 [1,3,0,6,12,13,10,11,5,0,8,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step163505 : Forces 14 118 15 [1,3,14,6,12,13,10,11,5,0,8,7,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step163506 : Forces 14 118 15 [1,3,0,6,12,13,10,11,5,14,8,7,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step137404 : Forces 14 118 14 [1,3,0,6,12,13,10,11,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step163504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163505⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163506⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137405 : Forces 14 118 14 [1,3,0,6,12,0,10,11,5,13,8,7,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step95133 : Forces 14 118 13 [1,3,0,6,12,0,10,11,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step137402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137403⟩, True.intro⟩, True.intro⟩, step137404⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137405⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137406 : Forces 14 118 14 [1,3,0,6,0,12,10,11,5,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step137407 : Forces 14 118 14 [1,3,13,6,0,12,10,11,5,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step163507 : Forces 14 118 15 [1,3,0,6,13,12,10,11,5,0,8,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step163508 : Forces 14 118 15 [1,3,14,6,13,12,10,11,5,0,8,7,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step163509 : Forces 14 118 15 [1,3,0,6,13,12,10,11,5,14,8,7,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step137408 : Forces 14 118 14 [1,3,0,6,13,12,10,11,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step163507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163508⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163509⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137409 : Forces 14 118 14 [1,3,0,6,0,12,10,11,5,13,8,7,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step95134 : Forces 14 118 13 [1,3,0,6,0,12,10,11,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step137406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137407⟩, True.intro⟩, step137408⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137409⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95135 : Forces 14 118 13 [1,3,0,6,0,0,10,11,5,12,8,7,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step55061 : Forces 14 118 12 [1,3,0,6,0,0,10,11,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step95131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95132⟩, True.intro⟩, step95133⟩, step95134⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95135⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55062 : Forces 14 118 12 [1,3,0,6,0,0,10,0,5,11,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step29777 : Forces 14 118 11 [1,3,0,6,0,0,10,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step55057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55058⟩, True.intro⟩, step55059⟩, step55060⟩, True.intro⟩, step55061⟩, True.intro⟩, step55062⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29778 : Forces 14 118 11 [1,3,0,6,0,0,0,10,5,0,8,7,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step29779 : Forces 14 118 11 [1,3,0,6,0,0,0,0,5,10,8,7,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step16016 : Forces 14 118 10 [1,3,0,6,0,0,0,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step29773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29774⟩, True.intro⟩, step29775⟩, step29776⟩, step29777⟩, step29778⟩, True.intro⟩, step29779⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7760 : Forces 14 118 9 [1,3,0,6,0,0,0,0,5,0,8,7,2] [] Required := by
  refine advance 11 13 ?_ step16016
  decide +kernel

theorem step3299 : Forces 14 118 8 [1,3,0,6,0,0,0,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step7753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7754⟩, True.intro⟩, step7755⟩, step7756⟩, step7757⟩, step7758⟩, True.intro⟩, step7759⟩, step7760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3300 : Forces 14 118 8 [1,3,0,0,6,0,0,0,5,0,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db6cd524baa990628f34518828c2),(2,p 0x6db6ca524aa688e628d24418820c2),(2,p 0x1b6ca5289a278c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step3301 : Forces 14 118 8 [1,3,7,0,6,0,0,0,5,0,0,0,2] [] Required := by
  refine priced 9999 [(385,p 0x36db66a925d54c931478c41862083102),(240,p 0x36db66a925d54c831468c41852082902),(288,p 0x36db65a9255344731468a41852082902),(1106,p 0x1b5ca52889e318c),(529,p 0x1b2d6b2239ce)] ?_
  decide +kernel

theorem step3302 : Forces 14 118 8 [1,3,0,7,6,0,0,0,5,0,0,0,2] [] Required := by
  refine priced 101 [(1,p 0x36db66a925d54c9314418834618830c2),(7,p 0x36db66a925d54c8314398834518828c2),(1,p 0x36db66a925d34c8314398834518828c2),(1,p 0x36dae52924d344731431882c518828c2),(1,p 0x6cb5ac89e318c),(3,p 0x1b2d6b2239ce),(1,p 0x6cb5ac4210)] ?_
  decide +kernel

theorem step3303 : Forces 14 118 8 [1,3,0,0,6,7,0,0,5,0,0,0,2] [] Required := by
  refine priced 10002 [(103,p 0x36db66a926d528e612728f34618830c2),(171,p 0x36db66a925d524e612728f34618830c2),(377,p 0x36db66a925d524e612728f34518828c2),(171,p 0x36db66a925d324e612728f34518828c2),(205,p 0x36dae52924cf1ce60e72891c318818c2),(206,p 0x6db294a2678e73091c318818c2),(137,p 0x325ad6)] ?_
  decide +kernel

end Pure14L118
