import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11170 : Forces 14 118 9 [1,0,0,7,0,4,0,0,6,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa49cc4472906962882),(2,p 0x1b6ca524aa641cc3c62904922082),(2,p 0x1b294a2688e730629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step38933 : Forces 14 118 11 [1,8,0,7,0,4,0,0,6,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step74126 : Forces 14 118 12 [1,8,10,7,0,4,0,0,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea9273111ca40c51852882942),(2,p 0xdb6529255320e61e3148),(2,p 0xd94a513447398314a)] ?_
  decide +kernel

theorem step74127 : Forces 14 118 12 [1,8,10,7,11,4,0,0,6,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step74128 : Forces 14 118 12 [1,8,10,7,0,4,11,0,6,0,0,3,2] [] Required := by
  refine priced 9999 [(103,p 0x36d9aa49529071483111ca40c51862883142),(516,p 0xdb6629254941c4a0c3c72903146),(618,p 0xdb65a9254941c4a0c3c62902946),(206,p 0x6d52949264a0e21061a3148)] ?_
  decide +kernel

theorem step74129 : Forces 14 118 12 [1,8,10,7,0,4,0,11,6,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step74130 : Forces 14 118 12 [1,8,10,7,0,4,0,0,6,11,0,3,2] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step74131 : Forces 14 118 12 [1,8,10,7,0,4,0,0,6,0,11,3,2] [] Required := by
  refine priced 10000 [(238,p 0x1b35492a992730f1ca40c51852882942),(476,p 0x6cd524aa649cc3c62902946),(1191,p 0x2e52924d120e61a3148)] ?_
  decide +kernel

theorem step38934 : Forces 14 118 11 [1,8,10,7,0,4,0,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step74126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74127⟩, True.intro⟩, step74128⟩, step74129⟩, True.intro⟩, step74130⟩, step74131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38935 : Forces 14 118 11 [1,8,0,7,10,4,0,0,6,0,0,3,2] [] Required := by
  refine priced 98 [(4,p 0x6db354936a92730939441c834618830c2),(5,p 0x6db35492a992730839439c834518828c2),(1,p 0x1b294a2239ce),(1,p 0x316b2239ce)] ?_
  decide +kernel

theorem step74132 : Forces 14 118 12 [1,8,0,7,0,4,10,0,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step121501 : Forces 14 118 13 [1,8,11,7,0,4,10,0,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step121502 : Forces 14 118 13 [1,8,11,7,12,4,10,0,6,0,0,3,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step121503 : Forces 14 118 13 [1,8,11,7,0,4,10,12,6,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step121504 : Forces 14 118 13 [1,8,11,7,0,4,10,0,6,12,0,3,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step121505 : Forces 14 118 13 [1,8,11,7,0,4,10,0,6,0,12,3,2] [] Required := by
  refine priced 10001 [(833,p 0x366a9254941c4a0c3c72903146),(834,p 0x172949264a0e21061a3148)] ?_
  decide +kernel

theorem step74133 : Forces 14 118 12 [1,8,11,7,0,4,10,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step121501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121502⟩, True.intro⟩, True.intro⟩, step121503⟩, True.intro⟩, step121504⟩, step121505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74134 : Forces 14 118 12 [1,8,0,7,11,4,10,0,6,0,0,3,2] [] Required := by
  refine priced 10001 [(423,p 0x36d9aa49b290714830941442083c618830c2),(281,p 0x1b6cd524a9283894184a0a34518828c2),(141,p 0x6d9294926420e1c318818c2),(282,p 0x1b54a52442101c318818c2),(422,p 0xc94a50842018c6)] ?_
  decide +kernel

theorem step121506 : Forces 14 118 13 [1,8,0,7,0,4,10,11,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step121507 : Forces 14 118 13 [1,8,12,7,0,4,10,11,6,0,0,3,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step121508 : Forces 14 118 13 [1,8,0,7,12,4,10,11,6,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step121509 : Forces 14 118 13 [1,8,0,7,0,4,10,11,6,12,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad4356922394834418820c2)] ?_
  decide +kernel

theorem step121510 : Forces 14 118 13 [1,8,0,7,0,4,10,11,6,0,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step74135 : Forces 14 118 12 [1,8,0,7,0,4,10,11,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step121506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121507⟩, True.intro⟩, step121508⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121509⟩, step121510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74136 : Forces 14 118 12 [1,8,0,7,0,4,10,0,6,11,0,3,2] [] Required := by
  refine priced 10000 [(278,p 0x366ad435692a520e290622394834518828c2),(278,p 0x366ad435692a520e290622394834418820c2),(555,p 0x366ad435692a520e25061e394834418820c2)] ?_
  decide +kernel

theorem step74137 : Forces 14 118 12 [1,8,0,7,0,4,10,0,6,0,11,3,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step38936 : Forces 14 118 11 [1,8,0,7,0,4,10,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step74132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74133⟩, True.intro⟩, step74134⟩, True.intro⟩, True.intro⟩, step74135⟩, True.intro⟩, step74136⟩, step74137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74138 : Forces 14 118 12 [1,8,0,7,0,4,0,10,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step121511 : Forces 14 118 13 [1,8,11,7,0,4,0,10,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step121512 : Forces 14 118 13 [1,8,11,7,12,4,0,10,6,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step121513 : Forces 14 118 13 [1,8,11,7,0,4,12,10,6,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step121514 : Forces 14 118 13 [1,8,11,7,0,4,0,10,6,12,0,3,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step154860 : Forces 14 118 14 [1,8,11,7,0,4,0,10,6,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step154861 : Forces 14 118 14 [1,8,11,7,13,4,0,10,6,0,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step154862 : Forces 14 118 14 [1,8,11,7,0,4,13,10,6,0,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step154863 : Forces 14 118 14 [1,8,11,7,0,4,0,10,6,13,12,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step121515 : Forces 14 118 13 [1,8,11,7,0,4,0,10,6,0,12,3,2] [] Required := by
  refine splitGap ?_ step154860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154861⟩, True.intro⟩, step154862⟩, True.intro⟩, True.intro⟩, step154863⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74139 : Forces 14 118 12 [1,8,11,7,0,4,0,10,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step121511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121512⟩, True.intro⟩, step121513⟩, True.intro⟩, True.intro⟩, step121514⟩, step121515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74140 : Forces 14 118 12 [1,8,0,7,11,4,0,10,6,0,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x36d9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step121516 : Forces 14 118 13 [1,8,0,7,0,4,11,10,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step121517 : Forces 14 118 13 [1,8,12,7,0,4,11,10,6,0,0,3,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step121518 : Forces 14 118 13 [1,8,0,7,12,4,11,10,6,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step121519 : Forces 14 118 13 [1,8,0,7,0,4,11,10,6,12,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad4356922394834418820c2)] ?_
  decide +kernel

theorem step121520 : Forces 14 118 13 [1,8,0,7,0,4,11,10,6,0,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step74141 : Forces 14 118 12 [1,8,0,7,0,4,11,10,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step121516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121517⟩, True.intro⟩, step121518⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121519⟩, step121520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74142 : Forces 14 118 12 [1,8,0,7,0,4,0,10,6,11,0,3,2] [] Required := by
  refine priced 5002 [(278,p 0x366ad435691ab41528e626394834618830c2),(185,p 0x1b356a1ab49524e61e31482c418820c2),(185,p 0x739c18c6)] ?_
  decide +kernel

theorem step74143 : Forces 14 118 12 [1,8,0,7,0,4,0,10,6,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step38937 : Forces 14 118 11 [1,8,0,7,0,4,0,10,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step74138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74139⟩, True.intro⟩, step74140⟩, True.intro⟩, step74141⟩, True.intro⟩, True.intro⟩, step74142⟩, step74143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38938 : Forces 14 118 11 [1,8,0,7,0,4,0,0,6,10,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a86ad25d528e622394834618830c2),(527,p 0x6cd5a86ad255524e61e31482c418820c2)] ?_
  decide +kernel

theorem step74144 : Forces 14 118 12 [1,8,0,7,0,4,0,0,6,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step74145 : Forces 14 118 12 [1,8,11,7,0,4,0,0,6,0,10,3,2] [] Required := by
  refine priced 10000 [(238,p 0x1b35492a992730f1ca40c51852882942),(476,p 0x6cd524aa649cc3c62902946),(1191,p 0x2e52924d120e61a3148)] ?_
  decide +kernel

theorem step74146 : Forces 14 118 12 [1,8,0,7,11,4,0,0,6,0,10,3,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step74147 : Forces 14 118 12 [1,8,0,7,0,4,11,0,6,0,10,3,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step121521 : Forces 14 118 13 [1,8,0,7,0,4,0,11,6,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step170759 : Forces 14 118 15 [1,8,12,7,0,4,0,11,6,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step170760 : Forces 14 118 15 [1,8,12,7,14,4,0,11,6,0,10,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step184139 : Forces 14 118 17 [1,8,12,7,0,4,14,11,6,0,10,3,2] [16] Required := by
  refine priced 58 [(4,p 0x366a922d4814a3911ca40c51852882942),(2,p 0x36529229481e3148),(2,p 0xa528314a)] ?_
  decide +kernel

theorem step184140 : Forces 14 118 17 [1,8,12,7,16,4,14,11,6,0,10,3,2] [] Required := by
  refine collision 2 5 5 9 35 ?_
  decide +kernel

theorem step184141 : Forces 14 118 17 [1,8,12,7,0,4,14,11,6,16,10,3,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step179307 : Forces 14 118 16 [1,8,12,7,0,4,14,11,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step184139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184141⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170761 : Forces 14 118 15 [1,8,12,7,0,4,14,11,6,0,10,3,2] [] Required := by
  refine advance 10 13 ?_ step179307
  decide +kernel

theorem step170762 : Forces 14 118 15 [1,8,12,7,0,4,0,11,6,14,10,3,2] [] Required := by
  refine collision 1 4 9 12 27 ?_
  decide +kernel

theorem step154864 : Forces 14 118 14 [1,8,12,7,0,4,0,11,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step170759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170760⟩, True.intro⟩, step170761⟩, True.intro⟩, True.intro⟩, step170762⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121522 : Forces 14 118 13 [1,8,12,7,0,4,0,11,6,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step154864
  decide +kernel

theorem step121523 : Forces 14 118 13 [1,8,0,7,12,4,0,11,6,0,10,3,2] [] Required := by
  refine priced 10002 [(370,p 0xd9aa48d520a94730939441c834618830c2),(371,p 0xd9aa48d520992730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step170763 : Forces 14 118 15 [1,8,0,7,0,4,12,11,6,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step170764 : Forces 14 118 15 [1,8,14,7,0,4,12,11,6,0,10,3,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step170765 : Forces 14 118 15 [1,8,0,7,14,4,12,11,6,0,10,3,2] [] Required := by
  refine priced 9997 [(714,p 0x1b35491aa40a51c528c3c618830c2),(715,p 0x18c6)] ?_
  decide +kernel

theorem step170766 : Forces 14 118 15 [1,8,0,7,0,4,12,11,6,14,10,3,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step154865 : Forces 14 118 14 [1,8,0,7,0,4,12,11,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step170763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170764⟩, True.intro⟩, step170765⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170766⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121524 : Forces 14 118 13 [1,8,0,7,0,4,12,11,6,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step154865
  decide +kernel

theorem step121525 : Forces 14 118 13 [1,8,0,7,0,4,0,11,6,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step74148 : Forces 14 118 12 [1,8,0,7,0,4,0,11,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step121521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121522⟩, True.intro⟩, step121523⟩, True.intro⟩, step121524⟩, True.intro⟩, True.intro⟩, step121525⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74149 : Forces 14 118 12 [1,8,0,7,0,4,0,0,6,11,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step38939 : Forces 14 118 11 [1,8,0,7,0,4,0,0,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step74144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74145⟩, True.intro⟩, step74146⟩, True.intro⟩, step74147⟩, step74148⟩, True.intro⟩, step74149⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20964 : Forces 14 118 10 [1,8,0,7,0,4,0,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step38933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38934⟩, True.intro⟩, step38935⟩, True.intro⟩, step38936⟩, step38937⟩, True.intro⟩, step38938⟩, step38939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11171 : Forces 14 118 9 [1,8,0,7,0,4,0,0,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20964
  decide +kernel

theorem step11172 : Forces 14 118 9 [1,0,8,7,0,4,0,0,6,0,0,3,2] [] Required := by
  refine priced 10001 [(215,p 0xdb66a926d528e62641481ca31a3082),(753,p 0xdb6629255324e61e314818a3122082),(107,p 0x6d7294926890730d14a4122082),(215,p 0x6d5294926890730d14a4122082),(108,p 0x6d529492678e730d14a4122082)] ?_
  decide +kernel

theorem step11173 : Forces 14 118 9 [1,0,0,7,8,4,0,0,6,0,0,3,2] [] Required := by
  refine priced 5002 [(435,p 0xdb66a925d524e61072873906962882),(217,p 0xd94a51344739838e1882)] ?_
  decide +kernel

theorem step11174 : Forces 14 118 9 [1,0,0,7,0,4,8,0,6,0,0,3,2] [] Required := by
  refine priced 7 [(1,p 0xdb65a9254941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step20965 : Forces 14 118 10 [1,0,0,7,0,4,0,8,6,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc4472906962882),(2,p 0xdb6529229482641cc3c62904922082),(2,p 0x6ca52888e730629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step74150 : Forces 14 118 12 [1,9,0,7,0,4,0,8,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step121526 : Forces 14 118 13 [1,9,11,7,0,4,0,8,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step121527 : Forces 14 118 13 [1,9,11,7,12,4,0,8,6,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step121528 : Forces 14 118 13 [1,9,11,7,0,4,12,8,6,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step121529 : Forces 14 118 13 [1,9,11,7,0,4,0,8,6,12,0,3,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step154866 : Forces 14 118 14 [1,9,11,7,0,4,0,8,6,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step154867 : Forces 14 118 14 [1,9,11,7,13,4,0,8,6,0,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step154868 : Forces 14 118 14 [1,9,11,7,0,4,13,8,6,0,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step154869 : Forces 14 118 14 [1,9,11,7,0,4,0,8,6,13,12,3,2] [] Required := by
  refine collision 0 4 9 12 28 ?_
  decide +kernel

theorem step121530 : Forces 14 118 13 [1,9,11,7,0,4,0,8,6,0,12,3,2] [] Required := by
  refine splitGap ?_ step154866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154867⟩, True.intro⟩, step154868⟩, True.intro⟩, True.intro⟩, step154869⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74151 : Forces 14 118 12 [1,9,11,7,0,4,0,8,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step121526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121527⟩, True.intro⟩, step121528⟩, True.intro⟩, True.intro⟩, step121529⟩, step121530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74152 : Forces 14 118 12 [1,9,0,7,11,4,0,8,6,0,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x36d9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step74153 : Forces 14 118 12 [1,9,0,7,0,4,11,8,6,0,0,3,2] [] Required := by
  refine priced 9997 [(175,p 0x36d9aa48d5205a8e29462649483c618830c2),(1053,p 0xdb6529229481e314824418820c2),(351,p 0x6d729491e314824318818c2)] ?_
  decide +kernel

theorem step74154 : Forces 14 118 12 [1,9,0,7,0,4,0,8,6,11,0,3,2] [] Required := by
  refine priced 5002 [(278,p 0x366ad435691ab41528e626394834618830c2),(185,p 0x1b356a1ab49524e61e31482c418820c2),(185,p 0x739c18c6)] ?_
  decide +kernel

theorem step74155 : Forces 14 118 12 [1,9,0,7,0,4,0,8,6,0,11,3,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step38940 : Forces 14 118 11 [1,9,0,7,0,4,0,8,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step74150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74151⟩, True.intro⟩, step74152⟩, True.intro⟩, step74153⟩, True.intro⟩, True.intro⟩, step74154⟩, step74155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20966 : Forces 14 118 10 [1,9,0,7,0,4,0,8,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step38940
  decide +kernel

theorem step20967 : Forces 14 118 10 [1,0,9,7,0,4,0,8,6,0,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x6db2d4914a41324e61e314818a3122082)] ?_
  decide +kernel

theorem step20968 : Forces 14 118 10 [1,0,0,7,9,4,0,8,6,0,0,3,2] [] Required := by
  refine priced 5002 [(435,p 0x6db354916a41524e61072873906962882),(217,p 0x36529444739838e1882)] ?_
  decide +kernel

theorem step20969 : Forces 14 118 10 [1,0,0,7,0,4,9,8,6,0,0,3,2] [] Required := by
  refine priced 10000 [(263,p 0x6db35491aa40a51c528c4c929089a3082),(1053,p 0x1b6ca52452903c62904922082)] ?_
  decide +kernel

theorem step20970 : Forces 14 118 10 [1,0,0,7,0,4,0,8,6,9,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a86ad22d682a49cc4472906962882),(1,p 0x1b356a2641cc3c62904922082)] ?_
  decide +kernel

theorem step20971 : Forces 14 118 10 [1,0,0,7,0,4,0,8,6,0,9,3,2] [] Required := by
  refine collision 7 9 10 13 14 ?_
  decide +kernel

theorem step11175 : Forces 14 118 9 [1,0,0,7,0,4,0,8,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step20965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20966⟩, step20967⟩, True.intro⟩, step20968⟩, True.intro⟩, step20969⟩, True.intro⟩, True.intro⟩, step20970⟩, step20971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11176 : Forces 14 118 9 [1,0,0,7,0,4,0,0,6,8,0,3,2] [] Required := by
  refine priced 49 [(4,p 0xd9ab50d5a4baa49cc4472906962882),(1,p 0xd9ab50d5a4aaa49cc3462905922082),(1,p 0x44f1ce60a1082)] ?_
  decide +kernel

theorem step11177 : Forces 14 118 9 [1,0,0,7,0,4,0,0,6,0,8,3,2] [] Required := by
  refine priced 10006 [(132,p 0x6cd524daa49cc4c829079a3082),(263,p 0x6cd524aa649cc3c72906962882),(658,p 0x6cd524aa649cc3c72906922082),(394,p 0x4c739c38a1082),(527,p 0x111ce70a1082),(394,p 0x21080a1082)] ?_
  decide +kernel

theorem step4749 : Forces 14 118 8 [1,0,0,7,0,4,0,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step11170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11171⟩, step11172⟩, True.intro⟩, step11173⟩, True.intro⟩, step11174⟩, step11175⟩, True.intro⟩, step11176⟩, step11177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4750 : Forces 14 118 8 [1,0,0,0,7,4,0,0,6,0,0,3,2] [] Required := by
  refine priced 9999 [(417,p 0x1b6cd524daa49cc24e51e69a3082),(208,p 0x1b6cd524aa649cc24e51e6962882),(208,p 0x1b6cd524aa649cc24e51e6922082),(417,p 0x1b54a52499e39cc1ce51238e1882)] ?_
  decide +kernel

theorem step11178 : Forces 14 118 9 [1,0,0,0,0,4,7,0,6,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524b94838941889e6962882),(2,p 0x1b6ca524a92838841879a4922082),(2,p 0x3652944c841c69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step38941 : Forces 14 118 11 [1,8,0,0,0,4,7,0,6,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step121531 : Forces 14 118 13 [1,8,10,0,0,4,7,0,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step154870 : Forces 14 118 14 [1,8,10,12,0,4,7,0,6,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step154871 : Forces 14 118 14 [1,8,10,12,13,4,7,0,6,0,0,3,2] [] Required := by
  refine priced 10002 [(80,p 0x1b6cd524d9483894184a0a),(16,p 0x1b6cd524b9483894184a0a),(605,p 0x1b6cd524b948389418420a),(127,p 0xdb6629254941c4a0c),(159,p 0xdb25a924c941c4a0c),(32,p 0x6d52949264a0e),(255,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step154872 : Forces 14 118 14 [1,8,10,12,0,4,7,13,6,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step154873 : Forces 14 118 14 [1,8,10,12,0,4,7,0,6,13,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step154874 : Forces 14 118 14 [1,8,10,12,0,4,7,0,6,0,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step121532 : Forces 14 118 13 [1,8,10,12,0,4,7,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step154870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154871⟩, True.intro⟩, True.intro⟩, step154872⟩, True.intro⟩, step154873⟩, step154874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121533 : Forces 14 118 13 [1,8,10,0,12,4,7,0,6,0,0,3,2] [] Required := by
  refine priced 10002 [(270,p 0x36d9aa495290714830941478e41862083102),(90,p 0x36d9aa495290712830841478c41842082102),(451,p 0x36d9aa495250712830841478c41842082102),(90,p 0x36d9aa495250712830841478a41842082102),(631,p 0xdaa52924c841c2108)] ?_
  decide +kernel

theorem step121534 : Forces 14 118 13 [1,8,10,0,0,4,7,12,6,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step121535 : Forces 14 118 13 [1,8,10,0,0,4,7,0,6,12,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step154875 : Forces 14 118 14 [1,8,10,0,0,4,7,0,6,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e25062278c41852082902),(2,p 0x1b29492a4a0e21061e68841842082102),(2,p 0x14a51321071a2108)] ?_
  decide +kernel

theorem step170767 : Forces 14 118 15 [1,8,10,13,0,4,7,0,6,0,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa49729071283111ca40c51852882942),(2,p 0x1b29492a4a0e21061e3148),(2,p 0x52944c841c314a)] ?_
  decide +kernel

theorem step170768 : Forces 14 118 15 [1,8,10,13,14,4,7,0,6,0,12,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step170769 : Forces 14 118 15 [1,8,10,13,0,4,7,14,6,0,12,3,2] [] Required := by
  refine collision 1 4 5 9 31 ?_
  decide +kernel

theorem step170770 : Forces 14 118 15 [1,8,10,13,0,4,7,0,6,14,12,3,2] [] Required := by
  refine collision 1 4 9 13 31 ?_
  decide +kernel

theorem step154876 : Forces 14 118 14 [1,8,10,13,0,4,7,0,6,0,12,3,2] [] Required := by
  refine splitGap ?_ step170767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170768⟩, True.intro⟩, True.intro⟩, step170769⟩, True.intro⟩, step170770⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154877 : Forces 14 118 14 [1,8,10,0,13,4,7,0,6,0,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step154878 : Forces 14 118 14 [1,8,10,0,0,4,7,13,6,0,12,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step154879 : Forces 14 118 14 [1,8,10,0,0,4,7,0,6,13,12,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step121536 : Forces 14 118 13 [1,8,10,0,0,4,7,0,6,0,12,3,2] [] Required := by
  refine splitGap ?_ step154875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154876⟩, step154877⟩, True.intro⟩, True.intro⟩, step154878⟩, True.intro⟩, step154879⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74156 : Forces 14 118 12 [1,8,10,0,0,4,7,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step121531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121532⟩, step121533⟩, True.intro⟩, True.intro⟩, step121534⟩, True.intro⟩, step121535⟩, step121536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38942 : Forces 14 118 11 [1,8,10,0,0,4,7,0,6,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step74156
  decide +kernel

theorem step121537 : Forces 14 118 13 [1,8,0,10,0,4,7,0,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step154880 : Forces 14 118 14 [1,8,12,10,0,4,7,0,6,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step154881 : Forces 14 118 14 [1,8,12,10,13,4,7,0,6,0,0,3,2] [] Required := by
  refine priced 10002 [(80,p 0x1b6cd524d9483894184a0a),(16,p 0x1b6cd524b9483894184a0a),(605,p 0x1b6cd524b948389418420a),(127,p 0xdb6629254941c4a0c),(159,p 0xdb25a924c941c4a0c),(32,p 0x6d52949264a0e),(255,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step154882 : Forces 14 118 14 [1,8,12,10,0,4,7,13,6,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step154883 : Forces 14 118 14 [1,8,12,10,0,4,7,0,6,13,0,3,2] [] Required := by
  refine priced 10002 [(313,p 0x1b356a1ab49529071483111ca40e51852882942),(312,p 0x6cd5a86ad254a41c4a0c3c72903146),(625,p 0x6cd5a85ad254941c4a0c3c62902946)] ?_
  decide +kernel

theorem step154884 : Forces 14 118 14 [1,8,12,10,0,4,7,0,6,0,13,3,2] [] Required := by
  refine priced 10002 [(714,p 0x366a9254941c4a0c4472903146),(715,p 0x1b2949264a0e25061e3148)] ?_
  decide +kernel

theorem step121538 : Forces 14 118 13 [1,8,12,10,0,4,7,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step154880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154881⟩, True.intro⟩, True.intro⟩, step154882⟩, True.intro⟩, step154883⟩, step154884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121539 : Forces 14 118 13 [1,8,0,10,12,4,7,0,6,0,0,3,2] [] Required := by
  refine priced 10004 [(417,p 0x36d9aa495290714830941442083c618830c2),(416,p 0x1b6cd524a928389418420a34418820c2),(209,p 0x1b6cc524a928389418420a24418820c2)] ?_
  decide +kernel

theorem step121540 : Forces 14 118 13 [1,8,0,10,0,4,7,12,6,0,0,3,2] [] Required := by
  refine priced 9998 [(66,p 0x36d9aa48a520528e29462641483c618830c2),(662,p 0xdb65a92294822394824418820c2),(729,p 0xdb6529229481e314824418820c2),(132,p 0x6d529491e314824418820c2)] ?_
  decide +kernel

theorem step121541 : Forces 14 118 13 [1,8,0,10,0,4,7,0,6,12,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e250622394834418820c2)] ?_
  decide +kernel

theorem step121542 : Forces 14 118 13 [1,8,0,10,0,4,7,0,6,0,12,3,2] [] Required := by
  refine priced 6 [(1,p 0x1b2d49264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step74157 : Forces 14 118 12 [1,8,0,10,0,4,7,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step121537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121538⟩, True.intro⟩, step121539⟩, True.intro⟩, True.intro⟩, step121540⟩, True.intro⟩, step121541⟩, step121542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38943 : Forces 14 118 11 [1,8,0,10,0,4,7,0,6,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step74157
  decide +kernel

theorem step38944 : Forces 14 118 11 [1,8,0,0,10,4,7,0,6,0,0,3,2] [] Required := by
  refine priced 9999 [(333,p 0x6db35492a520e290612828f34518828c2),(667,p 0x6db35492a4a0e250610828f34418820c2),(333,p 0x6ca52899083891c318818c2),(334,p 0x18c6)] ?_
  decide +kernel

theorem step38945 : Forces 14 118 11 [1,8,0,0,0,4,7,10,6,0,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x1b6ca524529044d24418820c2),(1,p 0x1b6ca52452903cd24418820c2),(1,p 0x1b5ca52452903cd24318818c2)] ?_
  decide +kernel

theorem step38946 : Forces 14 118 11 [1,8,0,0,0,4,7,0,6,10,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c4a0c44f34418820c2)] ?_
  decide +kernel

theorem step38947 : Forces 14 118 11 [1,8,0,0,0,4,7,0,6,0,10,3,2] [] Required := by
  refine priced 10003 [(1429,p 0x3662924c941c4a0c3cd24418820c2),(1428,p 0x842069218c6)] ?_
  decide +kernel

theorem step20972 : Forces 14 118 10 [1,8,0,0,0,4,7,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step38941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38942⟩, step38943⟩, step38944⟩, True.intro⟩, True.intro⟩, step38945⟩, True.intro⟩, step38946⟩, step38947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11179 : Forces 14 118 9 [1,8,0,0,0,4,7,0,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20972
  decide +kernel

theorem step20973 : Forces 14 118 10 [1,0,8,0,0,4,7,0,6,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f1883162882),(2,p 0xdb6529254941c420c3cd1083122082),(2,p 0x6ca528990838d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step121543 : Forces 14 118 13 [1,9,8,0,0,4,7,0,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step154885 : Forces 14 118 14 [1,9,8,12,0,4,7,0,6,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step154886 : Forces 14 118 14 [1,9,8,12,13,4,7,0,6,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step154887 : Forces 14 118 14 [1,9,8,12,0,4,7,13,6,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step154888 : Forces 14 118 14 [1,9,8,12,0,4,7,0,6,13,0,3,2] [] Required := by
  refine priced 10002 [(313,p 0x1b356a1ab49529071483111ca40e51852882942),(312,p 0x6cd5a86ad254a41c4a0c3c72903146),(625,p 0x6cd5a85ad254941c4a0c3c62902946)] ?_
  decide +kernel

theorem step154889 : Forces 14 118 14 [1,9,8,12,0,4,7,0,6,0,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step121544 : Forces 14 118 13 [1,9,8,12,0,4,7,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step154885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154886⟩, True.intro⟩, True.intro⟩, step154887⟩, True.intro⟩, step154888⟩, step154889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121545 : Forces 14 118 13 [1,9,8,0,12,4,7,0,6,0,0,3,2] [] Required := by
  refine priced 10002 [(270,p 0x36d9aa495290714830941478e41862083102),(90,p 0x36d9aa495290712830841478c41842082102),(451,p 0x36d9aa495250712830841478c41842082102),(90,p 0x36d9aa495250712830841478a41842082102),(631,p 0xdaa52924c841c2108)] ?_
  decide +kernel

theorem step121546 : Forces 14 118 13 [1,9,8,0,0,4,7,12,6,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step121547 : Forces 14 118 13 [1,9,8,0,0,4,7,0,6,12,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step121548 : Forces 14 118 13 [1,9,8,0,0,4,7,0,6,0,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step74158 : Forces 14 118 12 [1,9,8,0,0,4,7,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step121543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121544⟩, step121545⟩, True.intro⟩, True.intro⟩, step121546⟩, True.intro⟩, step121547⟩, step121548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38948 : Forces 14 118 11 [1,9,8,0,0,4,7,0,6,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step74158
  decide +kernel

theorem step20974 : Forces 14 118 10 [1,9,8,0,0,4,7,0,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step38948
  decide +kernel

theorem step20975 : Forces 14 118 10 [1,0,8,9,0,4,7,0,6,0,0,3,2] [] Required := by
  refine priced 9999 [(254,p 0x6db35492a520e29062239481ca31a3082),(28,p 0x6db35492a4a0e25061e394818a3162882),(650,p 0x6db35492a4a0e25061e314818a3122082),(537,p 0x36a94a493250710830d14a4122082),(28,p 0x529421080e1882)] ?_
  decide +kernel

theorem step20976 : Forces 14 118 10 [1,0,8,0,9,4,7,0,6,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e250612828f1883162882),(417,p 0x1b54a524990838910830e1882),(417,p 0xdaa529221080e1882)] ?_
  decide +kernel

theorem step20977 : Forces 14 118 10 [1,0,8,0,0,4,7,9,6,0,0,3,2] [] Required := by
  refine priced 10003 [(64,p 0x6db35491aa40c51c528c55324831e3882),(257,p 0x36d9aa48b520528e44f1883162882),(769,p 0x1b6ca52452903cd1083122082),(641,p 0xdaa52923c910830e1882)] ?_
  decide +kernel

theorem step20978 : Forces 14 118 10 [1,0,8,0,0,4,7,0,6,9,0,3,2] [] Required := by
  refine priced 9999 [(333,p 0x6cd5a86ad254a41c520c44f1c83162882),(667,p 0x6cd5a86ad254a41c4a0c44d1883122082),(83,p 0x6cd5a86ad254941c4a0c3cd1483122082),(84,p 0x356b10840d10840e1882)] ?_
  decide +kernel

theorem step20979 : Forces 14 118 10 [1,0,8,0,0,4,7,0,6,0,9,3,2] [] Required := by
  refine priced 40 [(2,p 0x366a9254941c4a0c44f1883122082),(2,p 0x366a9254941c4a0c3cd1483122082),(3,p 0x294a26420e3c910830e1882),(1,p 0xa52842102c910830e1882)] ?_
  decide +kernel

theorem step11180 : Forces 14 118 9 [1,0,8,0,0,4,7,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step20973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20974⟩, True.intro⟩, step20975⟩, step20976⟩, True.intro⟩, True.intro⟩, step20977⟩, True.intro⟩, step20978⟩, step20979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11181 : Forces 14 118 9 [1,0,0,8,0,4,7,0,6,0,0,3,2] [] Required := by
  refine priced 7 [(1,p 0xdb65a9254941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step11182 : Forces 14 118 9 [1,0,0,0,8,4,7,0,6,0,0,3,2] [] Required := by
  refine priced 10000 [(388,p 0xdb66a9254a41c520c25051e7962882),(116,p 0xdb66a9254941c4a0c25051e7962882),(387,p 0xdb66a9254941c4a0c25051e6922082),(156,p 0x6d5294926420e21061238e1882),(310,p 0x36529421081238a1082),(271,p 0xb94a50842038a1082),(310,p 0x5ca52838a1082),(620,p 0xa1082)] ?_
  decide +kernel

theorem step11183 : Forces 14 118 9 [1,0,0,0,0,4,7,8,6,0,0,3,2] [] Required := by
  refine priced 10003 [(65,p 0xdb66a92354814a38a5189a279a3082),(97,p 0xdb66a92354814a38a5189a269a3082),(97,p 0xdb66a92354814a38a51899e69a3082),(65,p 0xdb66a922d4814a38a51899e69a3082),(97,p 0x36d9aa48a52089e69a3082),(420,p 0x36d96a48a52079a4922082),(195,p 0x36d94a48a52079a4922082),(64,p 0x1b6ca52479a4921882),(292,p 0x6ca52869238e1882),(614,p 0x1084)] ?_
  decide +kernel

theorem step11184 : Forces 14 118 9 [1,0,0,0,0,4,7,0,6,8,0,3,2] [] Required := by
  refine priced 9998 [(172,p 0xd9ab50d5a4b94838a41899e6962882),(518,p 0xd9ab50d5a4b94838941889e6962882),(172,p 0xd9ab50d5a4a94838941889e6922082),(172,p 0xd9ab50d5a4a9283894187964922082),(1207,p 0xa1082)] ?_
  decide +kernel

theorem step11185 : Forces 14 118 9 [1,0,0,0,0,4,7,0,6,0,8,3,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step4751 : Forces 14 118 8 [1,0,0,0,0,4,7,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step11178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11179⟩, step11180⟩, step11181⟩, step11182⟩, True.intro⟩, True.intro⟩, step11183⟩, True.intro⟩, step11184⟩, step11185⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
