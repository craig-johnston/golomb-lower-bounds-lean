import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22607 : Forces 14 118 10 [3,1,0,8,0,0,0,0,6,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa9a2394834518828c2),(2,p 0x1b6ca524aa689e314824418820c2),(2,p 0x1b294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step22608 : Forces 14 118 10 [3,1,9,8,0,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 25 [(1,p 0xdb66a925d54cf1ca40c51852882942),(1,p 0xdb66a925554cf18a40a51852882942),(2,p 0x1b54a5249a679a2948)] ?_
  decide +kernel

theorem step22609 : Forces 14 118 10 [3,1,0,8,9,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xdb66a925534c831439882c518828c2)] ?_
  decide +kernel

theorem step42814 : Forces 14 118 11 [3,1,0,8,0,9,0,0,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step42815 : Forces 14 118 11 [3,1,10,8,0,9,0,0,6,0,0,5,2] [] Required := by
  refine priced 4 [(1,p 0xdae52924d11ce61a3148),(1,p 0xa5284210)] ?_
  decide +kernel

theorem step42816 : Forces 14 118 11 [3,1,0,8,10,9,0,0,6,0,0,5,2] [] Required := by
  refine priced 9995 [(312,p 0x6db35492ea92730939439c834618830c2),(313,p 0x6db35492ea92730839439c834518828c2),(312,p 0x6db35492e992730839439c834518828c2),(625,p 0xb5ac4210)] ?_
  decide +kernel

theorem step81802 : Forces 14 118 12 [3,1,0,8,0,9,10,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step81803 : Forces 14 118 12 [3,1,11,8,0,9,10,0,6,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step81804 : Forces 14 118 12 [3,1,0,8,11,9,10,0,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step130072 : Forces 14 118 13 [3,1,0,8,0,9,10,11,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step130073 : Forces 14 118 13 [3,1,12,8,0,9,10,11,6,0,0,5,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step130074 : Forces 14 118 13 [3,1,0,8,12,9,10,11,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step130075 : Forces 14 118 13 [3,1,0,8,0,9,10,11,6,12,0,5,2] [] Required := by
  refine priced 10001 [(556,p 0x6cd5a86ad22d6822394834518828c2),(555,p 0x366ad431691e31482c518820c2)] ?_
  decide +kernel

theorem step130076 : Forces 14 118 13 [3,1,0,8,0,9,10,11,6,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step81805 : Forces 14 118 12 [3,1,0,8,0,9,10,11,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step130072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130073⟩, True.intro⟩, step130074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130075⟩, step130076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81806 : Forces 14 118 12 [3,1,0,8,0,9,10,0,6,11,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x366ad435692e520e290622394834618828c2),(1,p 0x366ad42d692a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step130077 : Forces 14 118 13 [3,1,0,8,0,9,10,0,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step130078 : Forces 14 118 13 [3,1,12,8,0,9,10,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step130079 : Forces 14 118 13 [3,1,0,8,12,9,10,0,6,0,11,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step130080 : Forces 14 118 13 [3,1,0,8,0,9,10,12,6,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step130081 : Forces 14 118 13 [3,1,0,8,0,9,10,0,6,12,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step81807 : Forces 14 118 12 [3,1,0,8,0,9,10,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step130077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130078⟩, True.intro⟩, step130079⟩, True.intro⟩, True.intro⟩, step130080⟩, True.intro⟩, step130081⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42817 : Forces 14 118 11 [3,1,0,8,0,9,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step81802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81803⟩, True.intro⟩, step81804⟩, True.intro⟩, True.intro⟩, step81805⟩, True.intro⟩, step81806⟩, step81807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81808 : Forces 14 118 12 [3,1,0,8,0,9,0,10,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step81809 : Forces 14 118 12 [3,1,11,8,0,9,0,10,6,0,0,5,2] [] Required := by
  refine priced 10002 [(435,p 0x1b5ca52452904c839878c520528c2944),(435,p 0x6d7294914a41320e61a3148),(1304,p 0x6d7294914a4111ce61a2948),(435,p 0x6d5294914a4111ce61a2948)] ?_
  decide +kernel

theorem step81810 : Forces 14 118 12 [3,1,0,8,11,9,0,10,6,0,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0x36d9aa48b520a92730939441c834618830c2),(454,p 0x36d9aa48b520a92730839439c834518828c2)] ?_
  decide +kernel

theorem step130082 : Forces 14 118 13 [3,1,0,8,0,9,11,10,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step130083 : Forces 14 118 13 [3,1,12,8,0,9,11,10,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step130084 : Forces 14 118 13 [3,1,0,8,12,9,11,10,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step130085 : Forces 14 118 13 [3,1,0,8,0,9,11,10,6,12,0,5,2] [] Required := by
  refine priced 10001 [(556,p 0x6cd5a86ad22d6822394834518828c2),(555,p 0x366ad431691e31482c518820c2)] ?_
  decide +kernel

theorem step159152 : Forces 14 118 14 [3,1,0,8,0,9,11,10,6,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159153 : Forces 14 118 14 [3,1,13,8,0,9,11,10,6,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step159154 : Forces 14 118 14 [3,1,0,8,13,9,11,10,6,0,12,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step159155 : Forces 14 118 14 [3,1,0,8,0,9,11,10,6,13,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step130086 : Forces 14 118 13 [3,1,0,8,0,9,11,10,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step159152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159153⟩, True.intro⟩, step159154⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159155⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81811 : Forces 14 118 12 [3,1,0,8,0,9,11,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step130082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130083⟩, True.intro⟩, step130084⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130085⟩, step130086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81812 : Forces 14 118 12 [3,1,0,8,0,9,0,10,6,11,0,5,2] [] Required := by
  refine priced 10003 [(185,p 0x366ad435691ab41528e626414834618830c2),(371,p 0x366ad435691ab41528e622394834618830c2),(370,p 0x1b356a16b49324e61e314824418820c2),(185,p 0xd96b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step81813 : Forces 14 118 12 [3,1,0,8,0,9,0,10,6,0,11,5,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step42818 : Forces 14 118 11 [3,1,0,8,0,9,0,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step81808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81809⟩, True.intro⟩, step81810⟩, True.intro⟩, step81811⟩, True.intro⟩, True.intro⟩, step81812⟩, step81813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42819 : Forces 14 118 11 [3,1,0,8,0,9,0,0,6,10,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a86ad25d524e622394834518828c2),(527,p 0x6cd5a86ad255524e61e31482c518828c2)] ?_
  decide +kernel

theorem step81814 : Forces 14 118 12 [3,1,0,8,0,9,0,0,6,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step81815 : Forces 14 118 12 [3,1,11,8,0,9,0,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step81816 : Forces 14 118 12 [3,1,0,8,11,9,0,0,6,0,10,5,2] [] Required := by
  refine priced 20 [(1,p 0x1b35492e992730839439c834618828c2),(1,p 0x1b35492e992730839439c82c518828c2),(2,p 0x2239ce)] ?_
  decide +kernel

theorem step130087 : Forces 14 118 13 [3,1,0,8,0,9,11,0,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step130088 : Forces 14 118 13 [3,1,12,8,0,9,11,0,6,0,10,5,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step130089 : Forces 14 118 13 [3,1,0,8,12,9,11,0,6,0,10,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step159156 : Forces 14 118 14 [3,1,0,8,0,9,11,12,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159157 : Forces 14 118 14 [3,1,13,8,0,9,11,12,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step172961 : Forces 14 118 15 [3,1,0,8,13,9,11,12,6,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step172962 : Forces 14 118 15 [3,1,14,8,13,9,11,12,6,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step172963 : Forces 14 118 15 [3,1,0,8,13,9,11,12,6,14,10,5,2] [] Required := by
  refine collision 6 9 9 12 29 ?_
  decide +kernel

theorem step159158 : Forces 14 118 14 [3,1,0,8,13,9,11,12,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step172961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172962⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172963⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159159 : Forces 14 118 14 [3,1,0,8,0,9,11,12,6,13,10,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step130090 : Forces 14 118 13 [3,1,0,8,0,9,11,12,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step159156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159157⟩, True.intro⟩, step159158⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159159⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130091 : Forces 14 118 13 [3,1,0,8,0,9,11,0,6,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step81817 : Forces 14 118 12 [3,1,0,8,0,9,11,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step130087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130088⟩, True.intro⟩, step130089⟩, True.intro⟩, True.intro⟩, step130090⟩, True.intro⟩, step130091⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81818 : Forces 14 118 12 [3,1,0,8,0,9,0,11,6,0,10,5,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step81819 : Forces 14 118 12 [3,1,0,8,0,9,0,0,6,11,10,5,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step42820 : Forces 14 118 11 [3,1,0,8,0,9,0,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step81814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81815⟩, True.intro⟩, step81816⟩, True.intro⟩, step81817⟩, step81818⟩, True.intro⟩, step81819⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22610 : Forces 14 118 10 [3,1,0,8,0,9,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step42814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42815⟩, True.intro⟩, step42816⟩, True.intro⟩, step42817⟩, step42818⟩, True.intro⟩, step42819⟩, step42820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42821 : Forces 14 118 11 [3,1,0,8,0,0,9,0,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step42822 : Forces 14 118 11 [3,1,10,8,0,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(690,p 0x6db35492e520e4d11ca40c51852882942),(172,p 0x6db35492a520e4cf18a40a51852882942),(517,p 0xd94a51321071e314a),(173,p 0x14a508420318c)] ?_
  decide +kernel

theorem step42823 : Forces 14 118 11 [3,1,0,8,10,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(556,p 0x6db35492a520e4c831439882c518828c2),(555,p 0x6db31492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step81820 : Forces 14 118 12 [3,1,0,8,0,10,9,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step81821 : Forces 14 118 12 [3,1,11,8,0,10,9,0,6,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step81822 : Forces 14 118 12 [3,1,0,8,11,10,9,0,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step130092 : Forces 14 118 13 [3,1,0,8,0,10,9,11,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step130093 : Forces 14 118 13 [3,1,12,8,0,10,9,11,6,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step130094 : Forces 14 118 13 [3,1,0,8,12,10,9,11,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step130095 : Forces 14 118 13 [3,1,0,8,0,10,9,11,6,12,0,5,2] [] Required := by
  refine priced 10001 [(556,p 0x6cd5a86ad22d6822394834518828c2),(555,p 0x366ad431691e31482c518820c2)] ?_
  decide +kernel

theorem step130096 : Forces 14 118 13 [3,1,0,8,0,10,9,11,6,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step81823 : Forces 14 118 12 [3,1,0,8,0,10,9,11,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step130092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130093⟩, True.intro⟩, step130094⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130095⟩, step130096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81824 : Forces 14 118 12 [3,1,0,8,0,10,9,0,6,11,0,5,2] [] Required := by
  refine priced 9998 [(694,p 0x366ad435692e520e250622394834518828c2),(278,p 0x366ad435692a520e25061e31482c518820c2),(139,p 0x1b2d6a2a4a0e21061a294824418820c2)] ?_
  decide +kernel

theorem step130097 : Forces 14 118 13 [3,1,0,8,0,10,9,0,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step130098 : Forces 14 118 13 [3,1,12,8,0,10,9,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step130099 : Forces 14 118 13 [3,1,0,8,12,10,9,0,6,0,11,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step130100 : Forces 14 118 13 [3,1,0,8,0,10,9,12,6,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step130101 : Forces 14 118 13 [3,1,0,8,0,10,9,0,6,12,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step81825 : Forces 14 118 12 [3,1,0,8,0,10,9,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step130097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130098⟩, True.intro⟩, step130099⟩, True.intro⟩, True.intro⟩, step130100⟩, True.intro⟩, step130101⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42824 : Forces 14 118 11 [3,1,0,8,0,10,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step81820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81821⟩, True.intro⟩, step81822⟩, True.intro⟩, True.intro⟩, step81823⟩, True.intro⟩, step81824⟩, step81825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81826 : Forces 14 118 12 [3,1,0,8,0,0,9,10,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step81827 : Forces 14 118 12 [3,1,11,8,0,0,9,10,6,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step81828 : Forces 14 118 12 [3,1,0,8,11,0,9,10,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step130102 : Forces 14 118 13 [3,1,0,8,0,11,9,10,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step130103 : Forces 14 118 13 [3,1,12,8,0,11,9,10,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step130104 : Forces 14 118 13 [3,1,0,8,12,11,9,10,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step130105 : Forces 14 118 13 [3,1,0,8,0,11,9,10,6,12,0,5,2] [] Required := by
  refine priced 10001 [(556,p 0x6cd5a86ad22d6822394834518828c2),(555,p 0x366ad431691e31482c518820c2)] ?_
  decide +kernel

theorem step130106 : Forces 14 118 13 [3,1,0,8,0,11,9,10,6,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step81829 : Forces 14 118 12 [3,1,0,8,0,11,9,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step130102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130103⟩, True.intro⟩, step130104⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130105⟩, step130106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81830 : Forces 14 118 12 [3,1,0,8,0,0,9,10,6,11,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x1b356a1ab48b5a09a239482c518828c2),(1,p 0xd9ab50b5a499e31482c518820c2)] ?_
  decide +kernel

theorem step81831 : Forces 14 118 12 [3,1,0,8,0,0,9,10,6,0,11,5,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step42825 : Forces 14 118 11 [3,1,0,8,0,0,9,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step81826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81827⟩, True.intro⟩, step81828⟩, step81829⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81830⟩, step81831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42826 : Forces 14 118 11 [3,1,0,8,0,0,9,0,6,10,0,5,2] [] Required := by
  refine priced 4999 [(345,p 0x6cd5a86ad25ca41c9a2394834518828c2),(172,p 0x6cd5a86ad254a41c99e31482c518820c2)] ?_
  decide +kernel

theorem step81832 : Forces 14 118 12 [3,1,0,8,0,0,9,0,6,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step81833 : Forces 14 118 12 [3,1,11,8,0,0,9,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step81834 : Forces 14 118 12 [3,1,0,8,11,0,9,0,6,0,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step130107 : Forces 14 118 13 [3,1,0,8,0,11,9,0,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step130108 : Forces 14 118 13 [3,1,12,8,0,11,9,0,6,0,10,5,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step130109 : Forces 14 118 13 [3,1,0,8,12,11,9,0,6,0,10,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step159160 : Forces 14 118 14 [3,1,0,8,0,11,9,12,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159161 : Forces 14 118 14 [3,1,13,8,0,11,9,12,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step159162 : Forces 14 118 14 [3,1,0,8,13,11,9,12,6,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step159163 : Forces 14 118 14 [3,1,0,8,0,11,9,12,6,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step130110 : Forces 14 118 13 [3,1,0,8,0,11,9,12,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step159160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159161⟩, True.intro⟩, step159162⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159163⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130111 : Forces 14 118 13 [3,1,0,8,0,11,9,0,6,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step81835 : Forces 14 118 12 [3,1,0,8,0,11,9,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step130107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130108⟩, True.intro⟩, step130109⟩, True.intro⟩, True.intro⟩, step130110⟩, True.intro⟩, step130111⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81836 : Forces 14 118 12 [3,1,0,8,0,0,9,11,6,0,10,5,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step81837 : Forces 14 118 12 [3,1,0,8,0,0,9,0,6,11,10,5,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step42827 : Forces 14 118 11 [3,1,0,8,0,0,9,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step81832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81833⟩, True.intro⟩, step81834⟩, step81835⟩, True.intro⟩, step81836⟩, True.intro⟩, step81837⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22611 : Forces 14 118 10 [3,1,0,8,0,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step42821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42822⟩, True.intro⟩, step42823⟩, step42824⟩, True.intro⟩, step42825⟩, True.intro⟩, step42826⟩, step42827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42828 : Forces 14 118 11 [3,1,0,8,0,0,0,9,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step42829 : Forces 14 118 11 [3,1,10,8,0,0,0,9,6,0,0,5,2] [] Required := by
  refine priced 10002 [(870,p 0x6db2d4914a41544d18a40a51852882942),(434,p 0xdaa529229482679a2948),(435,p 0xdaa52922948267962948),(435,p 0x6ca52889e294a)] ?_
  decide +kernel

theorem step81838 : Forces 14 118 12 [3,1,0,8,10,0,0,9,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step81839 : Forces 14 118 12 [3,1,11,8,10,0,0,9,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step81840 : Forces 14 118 12 [3,1,0,8,10,11,0,9,6,0,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0x36d9aa48b520a92730939441c834618830c2),(454,p 0x36d9aa48b520a92730839439c834518828c2)] ?_
  decide +kernel

theorem step81841 : Forces 14 118 12 [3,1,0,8,10,0,11,9,6,0,0,5,2] [] Required := by
  refine priced 5001 [(213,p 0x36d9aa48d520528e4c9314418834618830c2),(177,p 0x36d9aa48b520528e4c831439882c518828c2),(142,p 0x6d529491e318a24418820c2)] ?_
  decide +kernel

theorem step81842 : Forces 14 118 12 [3,1,0,8,10,0,0,9,6,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step81843 : Forces 14 118 12 [3,1,0,8,10,0,0,9,6,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step42830 : Forces 14 118 11 [3,1,0,8,10,0,0,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step81838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81839⟩, True.intro⟩, True.intro⟩, step81840⟩, step81841⟩, True.intro⟩, True.intro⟩, step81842⟩, step81843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81844 : Forces 14 118 12 [3,1,0,8,0,10,0,9,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step81845 : Forces 14 118 12 [3,1,11,8,0,10,0,9,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step81846 : Forces 14 118 12 [3,1,0,8,11,10,0,9,6,0,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0x36d9aa48b520a92730939441c834618830c2),(454,p 0x36d9aa48b520a92730839439c834518828c2)] ?_
  decide +kernel

theorem step130112 : Forces 14 118 13 [3,1,0,8,0,10,11,9,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step130113 : Forces 14 118 13 [3,1,12,8,0,10,11,9,6,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step130114 : Forces 14 118 13 [3,1,0,8,12,10,11,9,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step130115 : Forces 14 118 13 [3,1,0,8,0,10,11,9,6,12,0,5,2] [] Required := by
  refine priced 10001 [(556,p 0x6cd5a86ad22d6822394834518828c2),(555,p 0x366ad431691e31482c518820c2)] ?_
  decide +kernel

theorem step159164 : Forces 14 118 14 [3,1,0,8,0,10,11,9,6,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159165 : Forces 14 118 14 [3,1,13,8,0,10,11,9,6,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step159166 : Forces 14 118 14 [3,1,0,8,13,10,11,9,6,0,12,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step159167 : Forces 14 118 14 [3,1,0,8,0,10,11,9,6,13,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step130116 : Forces 14 118 13 [3,1,0,8,0,10,11,9,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step159164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159165⟩, True.intro⟩, step159166⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159167⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81847 : Forces 14 118 12 [3,1,0,8,0,10,11,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step130112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130113⟩, True.intro⟩, step130114⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130115⟩, step130116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81848 : Forces 14 118 12 [3,1,0,8,0,10,0,9,6,11,0,5,2] [] Required := by
  refine priced 10003 [(185,p 0x366ad435691ab41528e626414834618830c2),(371,p 0x366ad435691ab41528e622394834618830c2),(370,p 0x1b356a16b49324e61e314824418820c2),(185,p 0xd96b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step130117 : Forces 14 118 13 [3,1,0,8,0,10,0,9,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step130118 : Forces 14 118 13 [3,1,12,8,0,10,0,9,6,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step130119 : Forces 14 118 13 [3,1,0,8,12,10,0,9,6,0,11,5,2] [] Required := by
  refine priced 42 [(3,p 0xd9aa48d520a92730939441c834618830c2),(1,p 0x1729492641cc24418820c2)] ?_
  decide +kernel

theorem step159168 : Forces 14 118 14 [3,1,0,8,0,10,12,9,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159169 : Forces 14 118 14 [3,1,13,8,0,10,12,9,6,0,11,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step159170 : Forces 14 118 14 [3,1,0,8,13,10,12,9,6,0,11,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step159171 : Forces 14 118 14 [3,1,0,8,0,10,12,9,6,13,11,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step130120 : Forces 14 118 13 [3,1,0,8,0,10,12,9,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step159168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159169⟩, True.intro⟩, step159170⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159171⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130121 : Forces 14 118 13 [3,1,0,8,0,10,0,9,6,12,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step81849 : Forces 14 118 12 [3,1,0,8,0,10,0,9,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step130117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130118⟩, True.intro⟩, step130119⟩, True.intro⟩, step130120⟩, True.intro⟩, True.intro⟩, step130121⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42831 : Forces 14 118 11 [3,1,0,8,0,10,0,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step81844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81845⟩, True.intro⟩, step81846⟩, True.intro⟩, step81847⟩, True.intro⟩, True.intro⟩, step81848⟩, step81849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81850 : Forces 14 118 12 [3,1,0,8,0,0,10,9,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step81851 : Forces 14 118 12 [3,1,11,8,0,0,10,9,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step81852 : Forces 14 118 12 [3,1,0,8,11,0,10,9,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step130122 : Forces 14 118 13 [3,1,0,8,0,11,10,9,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step130123 : Forces 14 118 13 [3,1,12,8,0,11,10,9,6,0,0,5,2] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step159172 : Forces 14 118 14 [3,1,0,8,12,11,10,9,6,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step159173 : Forces 14 118 14 [3,1,13,8,12,11,10,9,6,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step159174 : Forces 14 118 14 [3,1,0,8,12,11,10,9,6,13,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step159175 : Forces 14 118 14 [3,1,0,8,12,11,10,9,6,0,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step130124 : Forces 14 118 13 [3,1,0,8,12,11,10,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step159172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159173⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159174⟩, step159175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130125 : Forces 14 118 13 [3,1,0,8,0,11,10,9,6,12,0,5,2] [] Required := by
  refine priced 10001 [(556,p 0x6cd5a86ad22d6822394834518828c2),(555,p 0x366ad431691e31482c518820c2)] ?_
  decide +kernel

theorem step130126 : Forces 14 118 13 [3,1,0,8,0,11,10,9,6,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step81853 : Forces 14 118 12 [3,1,0,8,0,11,10,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step130122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130123⟩, True.intro⟩, step130124⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130125⟩, step130126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81854 : Forces 14 118 12 [3,1,0,8,0,0,10,9,6,11,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x1b356a1ab48b5a09a239482c518828c2),(1,p 0xd9ab50b5a499e31482c518820c2)] ?_
  decide +kernel

theorem step130127 : Forces 14 118 13 [3,1,0,8,0,0,10,9,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step130128 : Forces 14 118 13 [3,1,12,8,0,0,10,9,6,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step159176 : Forces 14 118 14 [3,1,0,8,12,0,10,9,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step159177 : Forces 14 118 14 [3,1,13,8,12,0,10,9,6,0,11,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step159178 : Forces 14 118 14 [3,1,0,8,12,13,10,9,6,0,11,5,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step159179 : Forces 14 118 14 [3,1,0,8,12,0,10,9,6,13,11,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step130129 : Forces 14 118 13 [3,1,0,8,12,0,10,9,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step159176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159177⟩, True.intro⟩, True.intro⟩, step159178⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159179⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159180 : Forces 14 118 14 [3,1,0,8,0,12,10,9,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159181 : Forces 14 118 14 [3,1,13,8,0,12,10,9,6,0,11,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step159182 : Forces 14 118 14 [3,1,0,8,13,12,10,9,6,0,11,5,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step159183 : Forces 14 118 14 [3,1,0,8,0,12,10,9,6,13,11,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step130130 : Forces 14 118 13 [3,1,0,8,0,12,10,9,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step159180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159181⟩, True.intro⟩, step159182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159183⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130131 : Forces 14 118 13 [3,1,0,8,0,0,10,9,6,12,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step81855 : Forces 14 118 12 [3,1,0,8,0,0,10,9,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step130127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130128⟩, True.intro⟩, step130129⟩, step130130⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130131⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42832 : Forces 14 118 11 [3,1,0,8,0,0,10,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step81850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81851⟩, True.intro⟩, step81852⟩, step81853⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81854⟩, step81855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42833 : Forces 14 118 11 [3,1,0,8,0,0,0,9,6,10,0,5,2] [] Required := by
  refine priced 10002 [(62,p 0x6cd5a86ad235682eaa6414834618828c2),(63,p 0x6cd5a86ad235682aaa2394834518828c2),(625,p 0x6cd5a86ad22d682a9a2394834518828c2),(63,p 0x6cd5a86ad22d682a9a239482c518828c2),(312,p 0x1b316a2689a294824418820c2)] ?_
  decide +kernel

theorem step42834 : Forces 14 118 11 [3,1,0,8,0,0,0,9,6,0,10,5,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step22612 : Forces 14 118 10 [3,1,0,8,0,0,0,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step42828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42829⟩, True.intro⟩, step42830⟩, step42831⟩, step42832⟩, True.intro⟩, True.intro⟩, step42833⟩, step42834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22613 : Forces 14 118 10 [3,1,0,8,0,0,0,0,6,9,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0xd9ab50d5a4baa9a2394834518828c2),(527,p 0xd9ab50d5a4aaa99e31482c518828c2),(526,p 0x1e318c)] ?_
  decide +kernel

theorem step42835 : Forces 14 118 11 [3,1,0,8,0,0,0,0,6,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa9a2394834518828c2),(2,p 0x6ca524aa689e314824418820c2),(2,p 0x294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step42836 : Forces 14 118 11 [3,1,10,8,0,0,0,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step42837 : Forces 14 118 11 [3,1,0,8,10,0,0,0,6,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x366a925534c731439882c518828c2),(1,p 0x89e318c)] ?_
  decide +kernel

theorem step81856 : Forces 14 118 12 [3,1,0,8,0,10,0,0,6,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step81857 : Forces 14 118 12 [3,1,11,8,0,10,0,0,6,0,9,5,2] [] Required := by
  refine priced 10001 [(1429,p 0xb94a493447398314a),(1428,p 0xb94a4933c7398314a),(1429,p 0x14a5133c7398314a)] ?_
  decide +kernel

theorem step81858 : Forces 14 118 12 [3,1,0,8,11,10,0,0,6,0,9,5,2] [] Required := by
  refine priced 20 [(1,p 0x1b35492e992730839439c834618828c2),(1,p 0x1b35492e992730839439c82c518828c2),(2,p 0x2239ce)] ?_
  decide +kernel

theorem step130132 : Forces 14 118 13 [3,1,0,8,0,10,11,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step130133 : Forces 14 118 13 [3,1,12,8,0,10,11,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step130134 : Forces 14 118 13 [3,1,0,8,12,10,11,0,6,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c2c518828c2)] ?_
  decide +kernel

theorem step159184 : Forces 14 118 14 [3,1,0,8,0,10,11,12,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159185 : Forces 14 118 14 [3,1,13,8,0,10,11,12,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step159186 : Forces 14 118 14 [3,1,0,8,13,10,11,12,6,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step159187 : Forces 14 118 14 [3,1,0,8,0,10,11,12,6,13,9,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step130135 : Forces 14 118 13 [3,1,0,8,0,10,11,12,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step159184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159185⟩, True.intro⟩, step159186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159187⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130136 : Forces 14 118 13 [3,1,0,8,0,10,11,0,6,12,9,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step81859 : Forces 14 118 12 [3,1,0,8,0,10,11,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step130132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130133⟩, True.intro⟩, step130134⟩, True.intro⟩, True.intro⟩, step130135⟩, True.intro⟩, step130136⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130137 : Forces 14 118 13 [3,1,0,8,0,10,0,11,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step130138 : Forces 14 118 13 [3,1,12,8,0,10,0,11,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step159188 : Forces 14 118 14 [3,1,0,8,12,10,0,11,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step159189 : Forces 14 118 14 [3,1,13,8,12,10,0,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step159190 : Forces 14 118 14 [3,1,0,8,12,10,13,11,6,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step159191 : Forces 14 118 14 [3,1,0,8,12,10,0,11,6,13,9,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step130139 : Forces 14 118 13 [3,1,0,8,12,10,0,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step159188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159189⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159190⟩, True.intro⟩, True.intro⟩, step159191⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159192 : Forces 14 118 14 [3,1,0,8,0,10,12,11,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159193 : Forces 14 118 14 [3,1,13,8,0,10,12,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step159194 : Forces 14 118 14 [3,1,0,8,13,10,12,11,6,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step159195 : Forces 14 118 14 [3,1,0,8,0,10,12,11,6,13,9,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step130140 : Forces 14 118 13 [3,1,0,8,0,10,12,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step159192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159193⟩, True.intro⟩, step159194⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159195⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130141 : Forces 14 118 13 [3,1,0,8,0,10,0,11,6,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step81860 : Forces 14 118 12 [3,1,0,8,0,10,0,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step130137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130138⟩, True.intro⟩, step130139⟩, True.intro⟩, step130140⟩, True.intro⟩, True.intro⟩, step130141⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81861 : Forces 14 118 12 [3,1,0,8,0,10,0,0,6,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step42838 : Forces 14 118 11 [3,1,0,8,0,10,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step81856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81857⟩, True.intro⟩, step81858⟩, True.intro⟩, step81859⟩, step81860⟩, True.intro⟩, step81861⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81862 : Forces 14 118 12 [3,1,0,8,0,0,10,0,6,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step81863 : Forces 14 118 12 [3,1,11,8,0,0,10,0,6,0,9,5,2] [] Required := by
  refine priced 10002 [(517,p 0x1b35492e520e4d11ca40c51852882942),(62,p 0x1b2d492a4a0e4511ca40a51852882942),(27,p 0x1b2d492a4a0e44f18a40a51852882942),(418,p 0x365a9254941c89e3148),(27,p 0x365a924c941c79e3148),(10,p 0x62944c841c79a3148),(99,p 0x5a944c841c79a2948),(275,p 0x14a51321071e314a),(89,p 0x14a51321071a314a),(10,p 0x14a51121071a294a),(179,p 0x21081a294a)] ?_
  decide +kernel

theorem step81864 : Forces 14 118 12 [3,1,0,8,11,0,10,0,6,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e4c731439882c518828c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step130142 : Forces 14 118 13 [3,1,0,8,0,11,10,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step130143 : Forces 14 118 13 [3,1,12,8,0,11,10,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step130144 : Forces 14 118 13 [3,1,0,8,12,11,10,0,6,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c2c518828c2)] ?_
  decide +kernel

theorem step159196 : Forces 14 118 14 [3,1,0,8,0,11,10,12,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159197 : Forces 14 118 14 [3,1,13,8,0,11,10,12,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step159198 : Forces 14 118 14 [3,1,0,8,13,11,10,12,6,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step159199 : Forces 14 118 14 [3,1,0,8,0,11,10,12,6,13,9,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step130145 : Forces 14 118 13 [3,1,0,8,0,11,10,12,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step159196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159197⟩, True.intro⟩, step159198⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159199⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130146 : Forces 14 118 13 [3,1,0,8,0,11,10,0,6,12,9,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step81865 : Forces 14 118 12 [3,1,0,8,0,11,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step130142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130143⟩, True.intro⟩, step130144⟩, True.intro⟩, True.intro⟩, step130145⟩, True.intro⟩, step130146⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130147 : Forces 14 118 13 [3,1,0,8,0,0,10,11,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step130148 : Forces 14 118 13 [3,1,12,8,0,0,10,11,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step159200 : Forces 14 118 14 [3,1,0,8,12,0,10,11,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step159201 : Forces 14 118 14 [3,1,13,8,12,0,10,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step180390 : Forces 14 118 16 [3,1,0,8,12,13,10,11,6,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180391 : Forces 14 118 16 [3,1,15,8,12,13,10,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step180392 : Forces 14 118 16 [3,1,0,8,12,13,10,11,6,15,9,5,2] [] Required := by
  refine collision 4 7 8 12 35 ?_
  decide +kernel

theorem step172964 : Forces 14 118 15 [3,1,0,8,12,13,10,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step180390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180391⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180392⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159202 : Forces 14 118 14 [3,1,0,8,12,13,10,11,6,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step172964
  decide +kernel

theorem step159203 : Forces 14 118 14 [3,1,0,8,12,0,10,11,6,13,9,5,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step130149 : Forces 14 118 13 [3,1,0,8,12,0,10,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step159200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159201⟩, True.intro⟩, True.intro⟩, step159202⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159203⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159204 : Forces 14 118 14 [3,1,0,8,0,12,10,11,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159205 : Forces 14 118 14 [3,1,13,8,0,12,10,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step159206 : Forces 14 118 14 [3,1,0,8,13,12,10,11,6,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step159207 : Forces 14 118 14 [3,1,0,8,0,12,10,11,6,13,9,5,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step130150 : Forces 14 118 13 [3,1,0,8,0,12,10,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step159204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159205⟩, True.intro⟩, step159206⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159207⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130151 : Forces 14 118 13 [3,1,0,8,0,0,10,11,6,12,9,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step81866 : Forces 14 118 12 [3,1,0,8,0,0,10,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step130147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130148⟩, True.intro⟩, step130149⟩, step130150⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130151⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81867 : Forces 14 118 12 [3,1,0,8,0,0,10,0,6,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step42839 : Forces 14 118 11 [3,1,0,8,0,0,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step81862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81863⟩, True.intro⟩, step81864⟩, step81865⟩, True.intro⟩, step81866⟩, True.intro⟩, step81867⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42840 : Forces 14 118 11 [3,1,0,8,0,0,0,10,6,0,9,5,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step42841 : Forces 14 118 11 [3,1,0,8,0,0,0,0,6,10,9,5,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step22614 : Forces 14 118 10 [3,1,0,8,0,0,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step42835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42836⟩, True.intro⟩, step42837⟩, step42838⟩, step42839⟩, step42840⟩, True.intro⟩, step42841⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12160 : Forces 14 118 9 [3,1,0,8,0,0,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step22607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22608⟩, True.intro⟩, step22609⟩, step22610⟩, step22611⟩, step22612⟩, True.intro⟩, step22613⟩, step22614⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
