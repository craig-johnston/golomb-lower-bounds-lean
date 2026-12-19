import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13373 : Forces 14 118 10 [1,6,0,8,0,0,4,0,0,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c9a2394834518828c2),(2,p 0x1b6d554941c89e314824418820c2),(2,p 0x6d54d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step13374 : Forces 14 118 10 [1,6,9,8,0,0,4,0,0,0,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0xdb6daa520e4d11ca40a51852882942),(715,p 0x1b6554c941c89e2948)] ?_
  decide +kernel

theorem step13375 : Forces 14 118 10 [1,6,0,8,9,0,4,0,0,0,0,2,3] [] Required := by
  refine priced 10000 [(859,p 0xdb6daa520e4c831439882c518828c2),(245,p 0xdb6aa64a0e44831439882c418820c2),(123,p 0x1b5534c841c398c24318818c2),(61,p 0x36aa6890838631818c6),(123,p 0x316b264210)] ?_
  decide +kernel

theorem step25430 : Forces 14 118 11 [1,6,0,8,0,9,4,0,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250622394834518828c2),(2,p 0xdb6aaa4a0e21061e314824418820c2),(2,p 0x1b5534c841c314a1c318818c2)] ?_
  decide +kernel

theorem step25431 : Forces 14 118 11 [1,6,10,8,0,9,4,0,0,0,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x6db6d529071283111ca40a51852882942),(715,p 0xdb2aa64a0e21061e2948)] ?_
  decide +kernel

theorem step25432 : Forces 14 118 11 [1,6,0,8,10,9,4,0,0,0,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x36db6a948389418420a2c518828c2),(357,p 0x1b6554c941c420c24418820c2),(358,p 0x1b6554c941c420c24318818c2)] ?_
  decide +kernel

theorem step25433 : Forces 14 118 11 [1,6,0,8,0,9,4,10,0,0,0,2,3] [] Required := by
  refine priced 10002 [(108,p 0x6db6cd4a0524e29262641483c618830c2),(215,p 0x6db5ca4a04a4e25262239482c418820c2),(107,p 0x6db5ca4a04a4e252622394824418820c2),(215,p 0x6db54a4a04a4e252622394824418820c2),(645,p 0x6db54a4a04a4e25261e314824418820c2),(108,p 0x6db5494a04a4e25261e314824418820c2),(107,p 0x36daa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step47157 : Forces 14 118 12 [1,6,0,8,0,9,4,0,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step47158 : Forces 14 118 12 [1,6,11,8,0,9,4,0,10,0,0,2,3] [] Required := by
  refine priced 5 [(1,p 0x6d92949264a0e21061e3148)] ?_
  decide +kernel

theorem step47159 : Forces 14 118 12 [1,6,0,8,11,9,4,0,10,0,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x1b6cd524a948389418420a2c518828c2),(357,p 0xdb252924c941c420c24418820c2),(358,p 0xdb252924c941c420c24318818c2)] ?_
  decide +kernel

theorem step47160 : Forces 14 118 12 [1,6,0,8,0,9,4,11,10,0,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0xdb65292294822394824418820c2),(834,p 0xdb6529229481e314824418820c2)] ?_
  decide +kernel

theorem step47161 : Forces 14 118 12 [1,6,0,8,0,9,4,0,10,11,0,2,3] [] Required := by
  refine priced 10002 [(465,p 0x366ad435692a520e290622394834518828c2),(233,p 0x366ad435692a520e25061e39482c418820c2),(232,p 0x366ad431692a520e25061e39482c418820c2),(233,p 0x366ad431692a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step47162 : Forces 14 118 12 [1,6,0,8,0,9,4,0,10,0,11,2,3] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step25434 : Forces 14 118 11 [1,6,0,8,0,9,4,0,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step47157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47158⟩, True.intro⟩, step47159⟩, True.intro⟩, True.intro⟩, step47160⟩, True.intro⟩, step47161⟩, step47162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25435 : Forces 14 118 11 [1,6,0,8,0,9,4,0,0,10,0,2,3] [] Required := by
  refine priced 10000 [(385,p 0x6cd5a8daa520e250622394834518828c2),(192,p 0x6cd5a8caa520e25062239482c418820c2),(192,p 0x6cd5a8caa520e25061e39482c418820c2),(385,p 0x6cd5a8aaa4a0e21061e314824418820c2),(192,p 0x6cd5a8aa64a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step25436 : Forces 14 118 11 [1,6,0,8,0,9,4,0,0,0,10,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x36ba64a0e21061e394824418820c2),(1666,p 0x264210)] ?_
  decide +kernel

theorem step13376 : Forces 14 118 10 [1,6,0,8,0,9,4,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step25430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25431⟩, True.intro⟩, step25432⟩, True.intro⟩, True.intro⟩, step25433⟩, step25434⟩, step25435⟩, step25436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25437 : Forces 14 118 11 [1,6,0,8,0,0,4,9,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step25438 : Forces 14 118 11 [1,6,10,8,0,0,4,9,0,0,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x6db6ca4a0524e4d11ca40a51852882942),(715,p 0xdb2a92940949c89e2948)] ?_
  decide +kernel

theorem step25439 : Forces 14 118 11 [1,6,0,8,10,0,4,9,0,0,0,2,3] [] Required := by
  refine priced 10003 [(1053,p 0x6db64a4a0524e4c831439882c518828c2),(526,p 0x36a92948631818c6)] ?_
  decide +kernel

theorem step25440 : Forces 14 118 11 [1,6,0,8,0,10,4,9,0,0,0,2,3] [] Required := by
  refine priced 10002 [(108,p 0x6db6cd4a0524e29262641483c618830c2),(215,p 0x6db5ca4a04a4e25262239482c418820c2),(107,p 0x6db5ca4a04a4e252622394824418820c2),(215,p 0x6db54a4a04a4e252622394824418820c2),(645,p 0x6db54a4a04a4e25261e314824418820c2),(108,p 0x6db5494a04a4e25261e314824418820c2),(107,p 0x36daa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step47163 : Forces 14 118 12 [1,6,0,8,0,0,4,9,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step47164 : Forces 14 118 12 [1,6,11,8,0,0,4,9,10,0,0,2,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step47165 : Forces 14 118 12 [1,6,0,8,11,0,4,9,10,0,0,2,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step47166 : Forces 14 118 12 [1,6,0,8,0,11,4,9,10,0,0,2,3] [] Required := by
  refine priced 10001 [(253,p 0x1b6cc524529029472239482c418820c2),(506,p 0xdb6529229482239482c418820c2),(760,p 0xdb6529229481e314824418820c2),(127,p 0xd94a50529418c6)] ?_
  decide +kernel

theorem step47167 : Forces 14 118 12 [1,6,0,8,0,0,4,9,10,11,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0xd9ab50d5a49a239482c518828c2),(666,p 0x6cd5a889e314824418820c2)] ?_
  decide +kernel

theorem step47168 : Forces 14 118 12 [1,6,0,8,0,0,4,9,10,0,11,2,3] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step25441 : Forces 14 118 11 [1,6,0,8,0,0,4,9,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step47163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47164⟩, True.intro⟩, step47165⟩, step47166⟩, True.intro⟩, True.intro⟩, True.intro⟩, step47167⟩, step47168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25442 : Forces 14 118 11 [1,6,0,8,0,0,4,9,0,10,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x6cd5a8d94940a49c9a239482c518828c2),(666,p 0x6cd5a8a94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step25443 : Forces 14 118 11 [1,6,0,8,0,0,4,9,0,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x2a4a5234529418c6)] ?_
  decide +kernel

theorem step13377 : Forces 14 118 10 [1,6,0,8,0,0,4,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step25437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25438⟩, True.intro⟩, step25439⟩, step25440⟩, True.intro⟩, True.intro⟩, step25441⟩, step25442⟩, step25443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25444 : Forces 14 118 11 [1,6,0,8,0,0,4,0,9,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step25445 : Forces 14 118 11 [1,6,10,8,0,0,4,0,9,0,0,2,3] [] Required := by
  refine priced 9999 [(714,p 0x6db31492a520e4cf1ca40c51852882942),(1429,p 0xdaa52924c841c7962948)] ?_
  decide +kernel

theorem step25446 : Forces 14 118 11 [1,6,0,8,10,0,4,0,9,0,0,2,3] [] Required := by
  refine priced 10000 [(847,p 0x6db35492a520e4c831439882c518828c2),(170,p 0x6db31492a4a0e4c831439882c518828c2),(169,p 0xd94a51325071e318a24318818c2),(170,p 0xd5ac890838731818c6)] ?_
  decide +kernel

theorem step47169 : Forces 14 118 12 [1,6,0,8,0,10,4,0,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step47170 : Forces 14 118 12 [1,6,11,8,0,10,4,0,9,0,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x36d9aa49529071283111ca40a51852882942),(715,p 0x6d92949264a0e21061e2948)] ?_
  decide +kernel

theorem step47171 : Forces 14 118 12 [1,6,0,8,11,10,4,0,9,0,0,2,3] [] Required := by
  refine priced 10003 [(526,p 0x36d9aa4952907128309414420834518828c2),(527,p 0x1b6cd524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step47172 : Forces 14 118 12 [1,6,0,8,0,10,4,11,9,0,0,2,3] [] Required := by
  refine priced 13 [(1,p 0x1b6cc524529029472239482c418820c2),(1,p 0x6d929491e314824418820c2)] ?_
  decide +kernel

theorem step47173 : Forces 14 118 12 [1,6,0,8,0,10,4,0,9,11,0,2,3] [] Required := by
  refine priced 10002 [(465,p 0x366ad435692a520e290622394834518828c2),(233,p 0x366ad435692a520e25061e39482c418820c2),(232,p 0x366ad431692a520e25061e39482c418820c2),(233,p 0x366ad431692a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step85651 : Forces 14 118 13 [1,6,0,8,0,10,4,0,9,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step85652 : Forces 14 118 13 [1,6,12,8,0,10,4,0,9,0,11,2,3] [] Required := by
  refine priced 10001 [(714,p 0xd9aa49529071283111ca40a51852882942),(715,p 0x192949264a0e21061e2948)] ?_
  decide +kernel

theorem step85653 : Forces 14 118 13 [1,6,0,8,12,10,4,0,9,0,11,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd524a928389418420a2c518828c2),(1,p 0x4210)] ?_
  decide +kernel

theorem step85654 : Forces 14 118 13 [1,6,0,8,0,10,4,12,9,0,11,2,3] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step85655 : Forces 14 118 13 [1,6,0,8,0,10,4,0,9,12,11,2,3] [] Required := by
  refine priced 10000 [(667,p 0x2a4a0e25062239482c418820c2),(666,p 0x264a0e21061e314824418820c2),(1334,p 0x10840529418c6)] ?_
  decide +kernel

theorem step47174 : Forces 14 118 12 [1,6,0,8,0,10,4,0,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step85651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85652⟩, True.intro⟩, step85653⟩, True.intro⟩, True.intro⟩, step85654⟩, True.intro⟩, step85655⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25447 : Forces 14 118 11 [1,6,0,8,0,10,4,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step47169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47170⟩, True.intro⟩, step47171⟩, True.intro⟩, True.intro⟩, step47172⟩, True.intro⟩, step47173⟩, step47174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47175 : Forces 14 118 12 [1,6,0,8,0,0,4,10,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step47176 : Forces 14 118 12 [1,6,11,8,0,0,4,10,9,0,0,2,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step47177 : Forces 14 118 12 [1,6,0,8,11,0,4,10,9,0,0,2,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step47178 : Forces 14 118 12 [1,6,0,8,0,11,4,10,9,0,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x1b6cc524529029472239482c418820c2),(1,p 0x6d529491a294824318818c2)] ?_
  decide +kernel

theorem step47179 : Forces 14 118 12 [1,6,0,8,0,0,4,10,9,11,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0xd9ab50d5a49a239482c518828c2),(666,p 0x6cd5a889e314824418820c2)] ?_
  decide +kernel

theorem step85656 : Forces 14 118 13 [1,6,0,8,0,0,4,10,9,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step85657 : Forces 14 118 13 [1,6,12,8,0,0,4,10,9,0,11,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step85658 : Forces 14 118 13 [1,6,0,8,12,0,4,10,9,0,11,2,3] [] Required := by
  refine priced 33 [(3,p 0xd9aa48a520528e4c831439882c518828c2),(1,p 0xa528398c24318818c2),(2,p 0x14a50731818c6)] ?_
  decide +kernel

theorem step85659 : Forces 14 118 13 [1,6,0,8,0,12,4,10,9,0,11,2,3] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step85660 : Forces 14 118 13 [1,6,0,8,0,0,4,10,9,12,11,2,3] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step47180 : Forces 14 118 12 [1,6,0,8,0,0,4,10,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step85656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85657⟩, True.intro⟩, step85658⟩, step85659⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85660⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25448 : Forces 14 118 11 [1,6,0,8,0,0,4,10,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step47175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47176⟩, True.intro⟩, step47177⟩, step47178⟩, True.intro⟩, True.intro⟩, True.intro⟩, step47179⟩, step47180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25449 : Forces 14 118 11 [1,6,0,8,0,0,4,0,9,10,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c99e39482c518828c2)] ?_
  decide +kernel

theorem step47181 : Forces 14 118 12 [1,6,0,8,0,0,4,0,9,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step47182 : Forces 14 118 12 [1,6,11,8,0,0,4,0,9,0,10,2,3] [] Required := by
  refine priced 10001 [(714,p 0x1b35492a520e4d11ca40a51852882942),(715,p 0x3252924c941c89e2948)] ?_
  decide +kernel

theorem step132361 : Forces 14 118 14 [1,6,0,8,11,0,4,0,9,0,10,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step132362 : Forces 14 118 14 [1,6,13,8,11,0,4,0,9,0,10,2,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step132363 : Forces 14 118 14 [1,6,0,8,11,13,4,0,9,0,10,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step160429 : Forces 14 118 15 [1,6,0,8,11,0,4,13,9,0,10,2,3] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step160430 : Forces 14 118 15 [1,6,14,8,11,0,4,13,9,0,10,2,3] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step180637 : Forces 14 118 17 [1,6,0,8,11,14,4,13,9,0,10,2,3] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180638 : Forces 14 118 17 [1,6,16,8,11,14,4,13,9,0,10,2,3] [] Required := by
  refine collision 1 3 7 9 22 ?_
  decide +kernel

theorem step180639 : Forces 14 118 17 [1,6,0,8,11,14,4,13,9,16,10,2,3] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step173571 : Forces 14 118 16 [1,6,0,8,11,14,4,13,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step180637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180638⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180639⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160431 : Forces 14 118 15 [1,6,0,8,11,14,4,13,9,0,10,2,3] [] Required := by
  refine advance 10 13 ?_ step173571
  decide +kernel

theorem step160432 : Forces 14 118 15 [1,6,0,8,11,0,4,13,9,14,10,2,3] [] Required := by
  refine collision 6 9 9 12 26 ?_
  decide +kernel

theorem step132364 : Forces 14 118 14 [1,6,0,8,11,0,4,13,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step160429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160430⟩, True.intro⟩, True.intro⟩, step160431⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160432⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132365 : Forces 14 118 14 [1,6,0,8,11,0,4,0,9,13,10,2,3] [] Required := by
  refine priced 10001 [(376,p 0x2e520e4c831439882c518828c2),(422,p 0x2a520e4c831439882c518828c2),(94,p 0x264a0e447314318824418820c2),(235,p 0x13250722398a24418820c2),(141,p 0x13210722398a1c318818c2),(47,p 0x1321071e318a1c318818c2),(93,p 0x8420398c1c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step85661 : Forces 14 118 13 [1,6,0,8,11,0,4,0,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step132361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132362⟩, True.intro⟩, True.intro⟩, step132363⟩, True.intro⟩, step132364⟩, True.intro⟩, step132365⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47183 : Forces 14 118 12 [1,6,0,8,11,0,4,0,9,0,10,2,3] [] Required := by
  refine advance 10 12 ?_ step85661
  decide +kernel

theorem step47184 : Forces 14 118 12 [1,6,0,8,0,11,4,0,9,0,10,2,3] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step47185 : Forces 14 118 12 [1,6,0,8,0,0,4,11,9,0,10,2,3] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step47186 : Forces 14 118 12 [1,6,0,8,0,0,4,0,9,11,10,2,3] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step25450 : Forces 14 118 11 [1,6,0,8,0,0,4,0,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step47181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47182⟩, True.intro⟩, step47183⟩, step47184⟩, True.intro⟩, step47185⟩, True.intro⟩, step47186⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13378 : Forces 14 118 10 [1,6,0,8,0,0,4,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step25444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25445⟩, True.intro⟩, step25446⟩, step25447⟩, True.intro⟩, step25448⟩, True.intro⟩, step25449⟩, step25450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13379 : Forces 14 118 10 [1,6,0,8,0,0,4,0,0,9,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0xd9ab51b54a41c9a239482c518828c2),(666,p 0xd9ab51554941c89e314824418820c2)] ?_
  decide +kernel

theorem step25451 : Forces 14 118 11 [1,6,0,8,0,0,4,0,0,0,9,2,3] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c9a2394834518828c2),(2,p 0x6d554941c89e314824418820c2),(2,p 0x154d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step25452 : Forces 14 118 11 [1,6,10,8,0,0,4,0,0,0,9,2,3] [] Required := by
  refine priced 10001 [(714,p 0x36daa520e4d11ca40a51852882942),(715,p 0x6554c941c89e2948)] ?_
  decide +kernel

theorem step25453 : Forces 14 118 11 [1,6,0,8,10,0,4,0,0,0,9,2,3] [] Required := by
  refine priced 10001 [(556,p 0x36daa520e44831439882c518828c2),(555,p 0x36ba64a0e44731431882c418820c2),(1111,p 0xaa6890838731818c6),(556,p 0x264210)] ?_
  decide +kernel

theorem step25454 : Forces 14 118 11 [1,6,0,8,0,10,4,0,0,0,9,2,3] [] Required := by
  refine collision 5 7 10 13 14 ?_
  decide +kernel

theorem step25455 : Forces 14 118 11 [1,6,0,8,0,0,4,10,0,0,9,2,3] [] Required := by
  refine collision 6 8 10 13 14 ?_
  decide +kernel

theorem step85662 : Forces 14 118 13 [1,6,0,8,0,0,4,0,10,0,9,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step85663 : Forces 14 118 13 [1,6,12,8,0,0,4,0,10,0,9,2,3] [] Required := by
  refine priced 10001 [(714,p 0x1b35492a520e4d11ca40a51852882942),(715,p 0x3252924c941c89e2948)] ?_
  decide +kernel

theorem step132366 : Forces 14 118 14 [1,6,0,8,12,0,4,0,10,0,9,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step132367 : Forces 14 118 14 [1,6,13,8,12,0,4,0,10,0,9,2,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step132368 : Forces 14 118 14 [1,6,0,8,12,13,4,0,10,0,9,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd524a928389418420a2c518828c2),(1,p 0x4210)] ?_
  decide +kernel

theorem step173572 : Forces 14 118 16 [1,6,0,8,12,0,4,13,10,0,9,2,3] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step173573 : Forces 14 118 16 [1,6,15,8,12,0,4,13,10,0,9,2,3] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step173574 : Forces 14 118 16 [1,6,0,8,12,15,4,13,10,0,9,2,3] [] Required := by
  refine collision 4 6 6 9 27 ?_
  decide +kernel

theorem step173575 : Forces 14 118 16 [1,6,0,8,12,0,4,13,10,15,9,2,3] [] Required := by
  refine priced 7 [(1,p 0x44731439882c418820c2)] ?_
  decide +kernel

theorem step160433 : Forces 14 118 15 [1,6,0,8,12,0,4,13,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step173572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173573⟩, True.intro⟩, True.intro⟩, step173574⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173575⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132369 : Forces 14 118 14 [1,6,0,8,12,0,4,13,10,0,9,2,3] [] Required := by
  refine advance 10 13 ?_ step160433
  decide +kernel

theorem step132370 : Forces 14 118 14 [1,6,0,8,12,0,4,0,10,13,9,2,3] [] Required := by
  refine priced 10001 [(376,p 0x2e520e4c831439882c518828c2),(422,p 0x2a520e4c831439882c518828c2),(94,p 0x264a0e447314318824418820c2),(235,p 0x13250722398a24418820c2),(141,p 0x13210722398a1c318818c2),(47,p 0x1321071e318a1c318818c2),(93,p 0x8420398c1c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step85664 : Forces 14 118 13 [1,6,0,8,12,0,4,0,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step132366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132367⟩, True.intro⟩, True.intro⟩, step132368⟩, True.intro⟩, step132369⟩, True.intro⟩, step132370⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85665 : Forces 14 118 13 [1,6,0,8,0,12,4,0,10,0,9,2,3] [] Required := by
  refine priced 10000 [(667,p 0x1b35492a4a0e25062239482c418820c2),(666,p 0x1b2d49264a0e21061e314824418820c2),(1334,p 0x10840529418c6)] ?_
  decide +kernel

theorem step85666 : Forces 14 118 13 [1,6,0,8,0,0,4,12,10,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0x529434529418c6)] ?_
  decide +kernel

theorem step85667 : Forces 14 118 13 [1,6,0,8,0,0,4,0,10,12,9,2,3] [] Required := by
  refine priced 10001 [(376,p 0x5ca41c9a239482c518828c2),(422,p 0x54a41c9a239482c518828c2),(94,p 0x4c941c89e314824418820c2),(235,p 0x4c941c89e294824418820c2),(141,p 0x13210722394a1c318818c2),(47,p 0x1321071e314a1c318818c2),(93,p 0x21081e294a1c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step47187 : Forces 14 118 12 [1,6,0,8,0,0,4,0,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step85662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85663⟩, True.intro⟩, step85664⟩, step85665⟩, True.intro⟩, step85666⟩, True.intro⟩, step85667⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25456 : Forces 14 118 11 [1,6,0,8,0,0,4,0,10,0,9,2,3] [] Required := by
  refine advance 10 12 ?_ step47187
  decide +kernel

theorem step25457 : Forces 14 118 11 [1,6,0,8,0,0,4,0,0,10,9,2,3] [] Required := by
  refine priced 10001 [(714,p 0x1b54a41c9a239482c518828c2),(357,p 0x154c941c89e294824418820c2),(358,p 0x154c941c89e294824318818c2)] ?_
  decide +kernel

theorem step13380 : Forces 14 118 10 [1,6,0,8,0,0,4,0,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step25451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25452⟩, True.intro⟩, step25453⟩, step25454⟩, True.intro⟩, step25455⟩, step25456⟩, step25457⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6345 : Forces 14 118 9 [1,6,0,8,0,0,4,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step13373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13374⟩, True.intro⟩, step13375⟩, step13376⟩, True.intro⟩, step13377⟩, step13378⟩, step13379⟩, step13380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13381 : Forces 14 118 10 [1,6,0,0,8,0,4,0,0,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c990628f34518828c2),(2,p 0x1b6d554941c88e628d24418820c2),(2,p 0x1b5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step25458 : Forces 14 118 11 [1,6,9,0,8,0,4,0,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c831478c41852082902),(2,p 0xdb6aaa4a0e44731468841842082102),(2,p 0xdaa9a6420e3c63142108)] ?_
  decide +kernel

theorem step25459 : Forces 14 118 11 [1,6,9,10,8,0,4,0,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c99062873103186),(2,p 0xdb6aaa4a0e4473143188),(2,p 0x6d54d321071e318a)] ?_
  decide +kernel

theorem step25460 : Forces 14 118 11 [1,6,9,0,8,10,4,0,0,0,0,2,3] [] Required := by
  refine priced 9999 [(769,p 0x6db6d5290712830841478c41852082902),(769,p 0x1b55544841c2108),(770,p 0x1755344841c2108)] ?_
  decide +kernel

theorem step47188 : Forces 14 118 12 [1,6,9,0,8,0,4,10,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step47189 : Forces 14 118 12 [1,6,9,11,8,0,4,10,0,0,0,2,3] [] Required := by
  refine priced 10001 [(376,p 0x6db6cb4a0524e4c83143988),(422,p 0x6db64a4a0524e4c83143988),(94,p 0x6db5c94a04a4e4473143188),(235,p 0x36caa4a50252722398a),(141,p 0x1b5d5252822398a),(47,p 0x1b55325281e318a),(93,p 0x1b5494a4398c),(47,p 0x16b5894a4318c)] ?_
  decide +kernel

theorem step47190 : Forces 14 118 12 [1,6,9,0,8,11,4,10,0,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step85668 : Forces 14 118 13 [1,6,9,0,8,0,4,10,11,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step85669 : Forces 14 118 13 [1,6,9,12,8,0,4,10,11,0,0,2,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step85670 : Forces 14 118 13 [1,6,9,0,8,12,4,10,11,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step132371 : Forces 14 118 14 [1,6,9,0,8,0,4,10,11,12,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step132372 : Forces 14 118 14 [1,6,9,13,8,0,4,10,11,12,0,2,3] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step132373 : Forces 14 118 14 [1,6,9,0,8,13,4,10,11,12,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step132374 : Forces 14 118 14 [1,6,9,0,8,0,4,10,11,12,13,2,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step85671 : Forces 14 118 13 [1,6,9,0,8,0,4,10,11,12,0,2,3] [] Required := by
  refine splitGap ?_ step132371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132372⟩, True.intro⟩, step132373⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85672 : Forces 14 118 13 [1,6,9,0,8,0,4,10,11,0,12,2,3] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step47191 : Forces 14 118 12 [1,6,9,0,8,0,4,10,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step85668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85669⟩, True.intro⟩, step85670⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85671⟩, step85672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85673 : Forces 14 118 13 [1,6,9,0,8,0,4,10,0,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step85674 : Forces 14 118 13 [1,6,9,12,8,0,4,10,0,11,0,2,3] [] Required := by
  refine priced 9998 [(361,p 0x366ad46cc4a0524e4c83144188),(844,p 0x366ad454a4a0524e4483143188),(120,p 0x1b356a2a5250252722318a)] ?_
  decide +kernel

theorem step85675 : Forces 14 118 13 [1,6,9,0,8,12,4,10,0,11,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step132375 : Forces 14 118 14 [1,6,9,0,8,0,4,10,12,11,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step132376 : Forces 14 118 14 [1,6,9,13,8,0,4,10,12,11,0,2,3] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step186406 : Forces 14 118 19 [1,6,9,0,8,13,4,10,12,11,0,2,3] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186407 : Forces 14 118 19 [1,6,9,18,8,13,4,10,12,11,0,2,3] [] Required := by
  refine collision 1 4 7 10 33 ?_
  decide +kernel

theorem step186408 : Forces 14 118 19 [1,6,9,0,8,13,4,10,12,11,18,2,3] [] Required := by
  refine collision 8 10 10 13 23 ?_
  decide +kernel

theorem step184878 : Forces 14 118 18 [1,6,9,0,8,13,4,10,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step186406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186407⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180640 : Forces 14 118 17 [1,6,9,0,8,13,4,10,12,11,0,2,3] [] Required := by
  refine advance 5 7 ?_ step184878
  decide +kernel

theorem step173576 : Forces 14 118 16 [1,6,9,0,8,13,4,10,12,11,0,2,3] [] Required := by
  refine advance 0 3 ?_ step180640
  decide +kernel

theorem step160434 : Forces 14 118 15 [1,6,9,0,8,13,4,10,12,11,0,2,3] [] Required := by
  refine advance 1 3 ?_ step173576
  decide +kernel

theorem step132377 : Forces 14 118 14 [1,6,9,0,8,13,4,10,12,11,0,2,3] [] Required := by
  refine advance 6 8 ?_ step160434
  decide +kernel

theorem step132378 : Forces 14 118 14 [1,6,9,0,8,0,4,10,12,11,13,2,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step85676 : Forces 14 118 13 [1,6,9,0,8,0,4,10,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step132375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132376⟩, True.intro⟩, step132377⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85677 : Forces 14 118 13 [1,6,9,0,8,0,4,10,0,11,12,2,3] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step47192 : Forces 14 118 12 [1,6,9,0,8,0,4,10,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step85673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85674⟩, True.intro⟩, step85675⟩, True.intro⟩, True.intro⟩, step85676⟩, True.intro⟩, step85677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47193 : Forces 14 118 12 [1,6,9,0,8,0,4,10,0,0,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step25461 : Forces 14 118 11 [1,6,9,0,8,0,4,10,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step47188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47189⟩, True.intro⟩, step47190⟩, True.intro⟩, True.intro⟩, step47191⟩, step47192⟩, step47193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47194 : Forces 14 118 12 [1,6,9,0,8,0,4,0,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step47195 : Forces 14 118 12 [1,6,9,11,8,0,4,0,10,0,0,2,3] [] Required := by
  refine priced 10001 [(376,p 0x6db35492e520e4c83143988),(422,p 0x6db31492a520e4c83143988),(94,p 0x6db2d49264a0e4473143188),(235,p 0x36c94a493250722398a),(141,p 0x36b94a493210722398a),(47,p 0xd94a51321071e318a),(93,p 0xd94a508420398c),(47,p 0xb5ac318c)] ?_
  decide +kernel

theorem step47196 : Forces 14 118 12 [1,6,9,0,8,11,4,0,10,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step47197 : Forces 14 118 12 [1,6,9,0,8,0,4,11,10,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step85678 : Forces 14 118 13 [1,6,9,0,8,0,4,0,10,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step85679 : Forces 14 118 13 [1,6,9,12,8,0,4,0,10,11,0,2,3] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step85680 : Forces 14 118 13 [1,6,9,0,8,12,4,0,10,11,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step85681 : Forces 14 118 13 [1,6,9,0,8,0,4,12,10,11,0,2,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step85682 : Forces 14 118 13 [1,6,9,0,8,0,4,0,10,11,12,2,3] [] Required := by
  refine priced 9998 [(645,p 0x2a4a0e44831478a41852082902),(968,p 0x992838f1cc5162106),(322,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step47198 : Forces 14 118 12 [1,6,9,0,8,0,4,0,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step85678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85679⟩, True.intro⟩, step85680⟩, True.intro⟩, step85681⟩, True.intro⟩, True.intro⟩, step85682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47199 : Forces 14 118 12 [1,6,9,0,8,0,4,0,10,0,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step25462 : Forces 14 118 11 [1,6,9,0,8,0,4,0,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step47194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47195⟩, True.intro⟩, step47196⟩, True.intro⟩, step47197⟩, True.intro⟩, step47198⟩, step47199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47200 : Forces 14 118 12 [1,6,9,0,8,0,4,0,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step47201 : Forces 14 118 12 [1,6,9,11,8,0,4,0,0,10,0,2,3] [] Required := by
  refine priced 10001 [(376,p 0x6cd5a8dae520e4c83143988),(422,p 0x6cd5a8caa520e4c83143988),(94,p 0x6cd5a8ba64a0e4473143188),(235,p 0x3662d4553250722398a),(141,p 0x365ad4553210722398a),(47,p 0x6ad64d321071e318a),(93,p 0x6ad64c8420398c),(47,p 0x16b5894a4318c)] ?_
  decide +kernel

theorem step47202 : Forces 14 118 12 [1,6,9,0,8,11,4,0,0,10,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step47203 : Forces 14 118 12 [1,6,9,0,8,0,4,11,0,10,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step85683 : Forces 14 118 13 [1,6,9,0,8,0,4,0,11,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step85684 : Forces 14 118 13 [1,6,9,12,8,0,4,0,11,10,0,2,3] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step85685 : Forces 14 118 13 [1,6,9,0,8,12,4,0,11,10,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step85686 : Forces 14 118 13 [1,6,9,0,8,0,4,12,11,10,0,2,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step85687 : Forces 14 118 13 [1,6,9,0,8,0,4,0,11,10,12,2,3] [] Required := by
  refine priced 9998 [(645,p 0x2a4a0e44831478a41852082902),(968,p 0x992838f1cc5162106),(322,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step47204 : Forces 14 118 12 [1,6,9,0,8,0,4,0,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step85683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85684⟩, True.intro⟩, step85685⟩, True.intro⟩, step85686⟩, True.intro⟩, True.intro⟩, step85687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47205 : Forces 14 118 12 [1,6,9,0,8,0,4,0,0,10,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step25463 : Forces 14 118 11 [1,6,9,0,8,0,4,0,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step47200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47201⟩, True.intro⟩, step47202⟩, True.intro⟩, step47203⟩, step47204⟩, True.intro⟩, step47205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25464 : Forces 14 118 11 [1,6,9,0,8,0,4,0,0,0,10,2,3] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step13382 : Forces 14 118 10 [1,6,9,0,8,0,4,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step25458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25459⟩, True.intro⟩, step25460⟩, True.intro⟩, step25461⟩, step25462⟩, step25463⟩, step25464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13383 : Forces 14 118 10 [1,6,0,9,8,0,4,0,0,0,0,2,3] [] Required := by
  refine priced 9999 [(860,p 0xdb6daa520e4c831439882c518828c2),(108,p 0xdb6aa64a0e44831439882c418820c2),(107,p 0xdb6aa64a0e44731431882c418820c2),(215,p 0x6d54d321071e318a1c318818c2),(108,p 0x36aa6890838631818c6)] ?_
  decide +kernel

theorem step25465 : Forces 14 118 11 [1,6,0,0,8,9,4,0,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250610828f34518828c2),(2,p 0x6db555250710830d24418820c2),(2,p 0x36aa699083891c318818c2)] ?_
  decide +kernel

theorem step25466 : Forces 14 118 11 [1,6,10,0,8,9,4,0,0,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step25467 : Forces 14 118 11 [1,6,0,10,8,9,4,0,0,0,0,2,3] [] Required := by
  refine priced 10000 [(380,p 0x6db6d5290712830941442083c618830c2),(126,p 0x6db6d52907128309414420834518828c2),(380,p 0x6db6d52507128308414420834518828c2),(1013,p 0x32aa64210)] ?_
  decide +kernel

theorem step25468 : Forces 14 118 11 [1,6,0,0,8,9,4,10,0,0,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x36daa5250292712930f2c418820c2),(370,p 0x1b6d5252812938b1c318818c2),(371,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step25469 : Forces 14 118 11 [1,6,0,0,8,9,4,0,10,0,0,2,3] [] Required := by
  refine priced 10001 [(556,p 0x6db35492a520e250612828f34518828c2),(277,p 0x6db35492a520e250610828f2c418820c2),(278,p 0x1b54a524990838b1c318818c2),(556,p 0x1b54a524890838b1c318818c2)] ?_
  decide +kernel

theorem step47206 : Forces 14 118 12 [1,6,0,0,8,9,4,0,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step47207 : Forces 14 118 12 [1,6,11,0,8,9,4,0,0,10,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step47208 : Forces 14 118 12 [1,6,0,11,8,9,4,0,0,10,0,2,3] [] Required := by
  refine priced 10000 [(526,p 0x366ad46d7290714830941442083c618830c2),(790,p 0xd9ab5154c841c420c24318818c2),(789,p 0x4a52)] ?_
  decide +kernel

theorem step47209 : Forces 14 118 12 [1,6,0,0,8,9,4,11,0,10,0,2,3] [] Required := by
  refine priced 10000 [(870,p 0x1b356a2e5250292712930f2c418820c2),(434,p 0xd9ab515292812938d24418820c2),(435,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step47210 : Forces 14 118 12 [1,6,0,0,8,9,4,0,11,10,0,2,3] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step47211 : Forces 14 118 12 [1,6,0,0,8,9,4,0,0,10,11,2,3] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step25470 : Forces 14 118 11 [1,6,0,0,8,9,4,0,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step47206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47207⟩, step47208⟩, True.intro⟩, True.intro⟩, True.intro⟩, step47209⟩, step47210⟩, True.intro⟩, step47211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25471 : Forces 14 118 11 [1,6,0,0,8,9,4,0,0,0,10,2,3] [] Required := by
  refine priced 5000 [(96,p 0x36ca64a0e210610828f34518828c2),(481,p 0x1b553210710830d1c318818c2),(673,p 0xba6890838b1c318818c2),(577,p 0x154d121071618c6)] ?_
  decide +kernel

theorem step13384 : Forces 14 118 10 [1,6,0,0,8,9,4,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step25465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25466⟩, step25467⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25468⟩, step25469⟩, step25470⟩, step25471⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
