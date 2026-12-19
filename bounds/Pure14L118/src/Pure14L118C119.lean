import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13389 : Forces 14 118 10 [1,6,0,0,0,8,4,0,0,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c4a0c44f34518828c2),(2,p 0x1b6d554941c420c3cd24418820c2),(2,p 0xdaa9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step25500 : Forces 14 118 11 [1,6,9,0,0,8,4,0,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e25062278c41852082902),(2,p 0xdb6aaa4a0e21061e68841842082102),(2,p 0x6d54d321071a2108)] ?_
  decide +kernel

theorem step25501 : Forces 14 118 11 [1,6,9,10,0,8,4,0,0,0,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x6db6d529071283111ca40a51852882942),(715,p 0xdb2aa64a0e21061e2948)] ?_
  decide +kernel

theorem step25502 : Forces 14 118 11 [1,6,9,0,10,8,4,0,0,0,0,2,3] [] Required := by
  refine priced 9999 [(769,p 0x6db6d5290712830841478c41852082902),(769,p 0x1b55544841c2108),(770,p 0x1755344841c2108)] ?_
  decide +kernel

theorem step25503 : Forces 14 118 11 [1,6,9,0,0,8,4,10,0,0,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x6db54a4a04a4e25262268a41842082102),(1,p 0x6d55494a06922106)] ?_
  decide +kernel

theorem step47267 : Forces 14 118 12 [1,6,9,0,0,8,4,0,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step47268 : Forces 14 118 12 [1,6,9,11,0,8,4,0,10,0,0,2,3] [] Required := by
  refine priced 5 [(1,p 0x6d92949264a0e21061e3148)] ?_
  decide +kernel

theorem step47269 : Forces 14 118 12 [1,6,9,0,11,8,4,0,10,0,0,2,3] [] Required := by
  refine priced 10002 [(741,p 0x36d9aa495290712830841478c41852082902),(370,p 0x6d52949264a0e2106162106),(741,p 0xdaa529244841c2108),(370,p 0x5294)] ?_
  decide +kernel

theorem step47270 : Forces 14 118 12 [1,6,9,0,0,8,4,11,10,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step132413 : Forces 14 118 14 [1,6,9,0,0,8,4,0,10,11,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step132414 : Forces 14 118 14 [1,6,9,13,0,8,4,0,10,11,0,2,3] [] Required := by
  refine priced 9999 [(526,p 0x1b356a1ab49529071283111ca40c51852882942),(1053,p 0x1b316a264a0e21061e2948)] ?_
  decide +kernel

theorem step132415 : Forces 14 118 14 [1,6,9,0,13,8,4,0,10,11,0,2,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step132416 : Forces 14 118 14 [1,6,9,0,0,8,4,13,10,11,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x1b356a1e58841842082102),(1,p 0xd5ac7922106),(2,p 0x162108)] ?_
  decide +kernel

theorem step132417 : Forces 14 118 14 [1,6,9,0,0,8,4,0,10,11,13,2,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step85760 : Forces 14 118 13 [1,6,9,0,0,8,4,0,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step132413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132414⟩, step132415⟩, True.intro⟩, True.intro⟩, step132416⟩, True.intro⟩, True.intro⟩, step132417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47271 : Forces 14 118 12 [1,6,9,0,0,8,4,0,10,11,0,2,3] [] Required := by
  refine advance 5 7 ?_ step85760
  decide +kernel

theorem step47272 : Forces 14 118 12 [1,6,9,0,0,8,4,0,10,0,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step25504 : Forces 14 118 11 [1,6,9,0,0,8,4,0,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step47267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47268⟩, step47269⟩, True.intro⟩, True.intro⟩, step47270⟩, True.intro⟩, step47271⟩, step47272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47273 : Forces 14 118 12 [1,6,9,0,0,8,4,0,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step47274 : Forces 14 118 12 [1,6,9,11,0,8,4,0,0,10,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x366ad46d529071283111ca40a51852882942),(715,p 0x6cc5a8aa64a0e21061e2948)] ?_
  decide +kernel

theorem step47275 : Forces 14 118 12 [1,6,9,0,11,8,4,0,0,10,0,2,3] [] Required := by
  refine priced 9999 [(769,p 0x366ad46d5290712830841478c41852082902),(1539,p 0x18b59344841c2108),(769,p 0x4a52)] ?_
  decide +kernel

theorem step47276 : Forces 14 118 12 [1,6,9,0,0,8,4,11,0,10,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step132418 : Forces 14 118 14 [1,6,9,0,0,8,4,0,11,10,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step132419 : Forces 14 118 14 [1,6,9,13,0,8,4,0,11,10,0,2,3] [] Required := by
  refine priced 9999 [(526,p 0x1b356a1ab49529071283111ca40c51852882942),(1053,p 0x1b316a264a0e21061e2948)] ?_
  decide +kernel

theorem step132420 : Forces 14 118 14 [1,6,9,0,13,8,4,0,11,10,0,2,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step132421 : Forces 14 118 14 [1,6,9,0,0,8,4,13,11,10,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x1b356a1e58841842082102),(1,p 0xd5ac7922106),(2,p 0x162108)] ?_
  decide +kernel

theorem step132422 : Forces 14 118 14 [1,6,9,0,0,8,4,0,11,10,13,2,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step85761 : Forces 14 118 13 [1,6,9,0,0,8,4,0,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step132418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132419⟩, step132420⟩, True.intro⟩, True.intro⟩, step132421⟩, True.intro⟩, True.intro⟩, step132422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47277 : Forces 14 118 12 [1,6,9,0,0,8,4,0,11,10,0,2,3] [] Required := by
  refine advance 5 7 ?_ step85761
  decide +kernel

theorem step47278 : Forces 14 118 12 [1,6,9,0,0,8,4,0,0,10,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step25505 : Forces 14 118 11 [1,6,9,0,0,8,4,0,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step47273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47274⟩, step47275⟩, True.intro⟩, True.intro⟩, step47276⟩, step47277⟩, True.intro⟩, step47278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25506 : Forces 14 118 11 [1,6,9,0,0,8,4,0,0,0,10,2,3] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step13390 : Forces 14 118 10 [1,6,9,0,0,8,4,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step25500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25501⟩, step25502⟩, True.intro⟩, True.intro⟩, step25503⟩, step25504⟩, step25505⟩, step25506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25507 : Forces 14 118 11 [1,6,0,9,0,8,4,0,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250622394834518828c2),(2,p 0xdb6aaa4a0e21061e314824418820c2),(2,p 0x1b5534c841c314a1c318818c2)] ?_
  decide +kernel

theorem step25508 : Forces 14 118 11 [1,6,10,9,0,8,4,0,0,0,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x6db6d529071283111ca40a51852882942),(715,p 0xdb2aa64a0e21061e2948)] ?_
  decide +kernel

theorem step25509 : Forces 14 118 11 [1,6,0,9,10,8,4,0,0,0,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x36db6a948389418420a2c518828c2),(357,p 0x1b6554c941c420c24418820c2),(358,p 0x1b6554c941c420c24318818c2)] ?_
  decide +kernel

theorem step25510 : Forces 14 118 11 [1,6,0,9,0,8,4,10,0,0,0,2,3] [] Required := by
  refine priced 10002 [(108,p 0x6db6cd4a0524e29262641483c618830c2),(215,p 0x6db5ca4a04a4e25262239482c418820c2),(107,p 0x6db5ca4a04a4e252622394824418820c2),(215,p 0x6db54a4a04a4e252622394824418820c2),(645,p 0x6db54a4a04a4e25261e314824418820c2),(108,p 0x6db5494a04a4e25261e314824418820c2),(107,p 0x36daa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step47279 : Forces 14 118 12 [1,6,0,9,0,8,4,0,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step47280 : Forces 14 118 12 [1,6,11,9,0,8,4,0,10,0,0,2,3] [] Required := by
  refine priced 5 [(1,p 0x6d92949264a0e21061e3148)] ?_
  decide +kernel

theorem step47281 : Forces 14 118 12 [1,6,0,9,11,8,4,0,10,0,0,2,3] [] Required := by
  refine priced 10003 [(526,p 0x36d9aa4952907128309414420834518828c2),(527,p 0x1b6cd524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step47282 : Forces 14 118 12 [1,6,0,9,0,8,4,11,10,0,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x1b6cc524529029472239482c418820c2),(1,p 0x6d529491a294824318818c2)] ?_
  decide +kernel

theorem step47283 : Forces 14 118 12 [1,6,0,9,0,8,4,0,10,11,0,2,3] [] Required := by
  refine priced 10002 [(465,p 0x366ad435692a520e290622394834518828c2),(233,p 0x366ad435692a520e25061e39482c418820c2),(232,p 0x366ad431692a520e25061e39482c418820c2),(233,p 0x366ad431692a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step47284 : Forces 14 118 12 [1,6,0,9,0,8,4,0,10,0,11,2,3] [] Required := by
  refine priced 1 [(1,p 0x294a10840529418c6)] ?_
  decide +kernel

theorem step25511 : Forces 14 118 11 [1,6,0,9,0,8,4,0,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step47279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47280⟩, True.intro⟩, step47281⟩, True.intro⟩, True.intro⟩, step47282⟩, True.intro⟩, step47283⟩, step47284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25512 : Forces 14 118 11 [1,6,0,9,0,8,4,0,0,10,0,2,3] [] Required := by
  refine priced 10000 [(385,p 0x6cd5a8daa520e250622394834518828c2),(192,p 0x6cd5a8caa520e25062239482c418820c2),(192,p 0x6cd5a8caa520e25061e39482c418820c2),(385,p 0x6cd5a8aaa4a0e21061e314824418820c2),(192,p 0x6cd5a8aa64a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step25513 : Forces 14 118 11 [1,6,0,9,0,8,4,0,0,0,10,2,3] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step13391 : Forces 14 118 10 [1,6,0,9,0,8,4,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step25507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25508⟩, True.intro⟩, step25509⟩, True.intro⟩, True.intro⟩, step25510⟩, step25511⟩, step25512⟩, step25513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25514 : Forces 14 118 11 [1,6,0,0,9,8,4,0,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250610828f34518828c2),(2,p 0x6db555250710830d24418820c2),(2,p 0x36aa699083891c318818c2)] ?_
  decide +kernel

theorem step25515 : Forces 14 118 11 [1,6,10,0,9,8,4,0,0,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step25516 : Forces 14 118 11 [1,6,0,10,9,8,4,0,0,0,0,2,3] [] Required := by
  refine priced 10000 [(380,p 0x6db6d5290712830941442083c618830c2),(126,p 0x6db6d52907128309414420834518828c2),(380,p 0x6db6d52507128308414420834518828c2),(1013,p 0x32aa64210)] ?_
  decide +kernel

theorem step25517 : Forces 14 118 11 [1,6,0,0,9,8,4,10,0,0,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x36daa5250292712930f2c418820c2),(370,p 0x1b6d5252812938b1c318818c2),(371,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step25518 : Forces 14 118 11 [1,6,0,0,9,8,4,0,10,0,0,2,3] [] Required := by
  refine priced 10001 [(556,p 0x6db35492a520e250612828f34518828c2),(277,p 0x6db35492a520e250610828f2c418820c2),(278,p 0x1b54a524990838b1c318818c2),(556,p 0x1b54a524890838b1c318818c2)] ?_
  decide +kernel

theorem step47285 : Forces 14 118 12 [1,6,0,0,9,8,4,0,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step47286 : Forces 14 118 12 [1,6,11,0,9,8,4,0,0,10,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step47287 : Forces 14 118 12 [1,6,0,11,9,8,4,0,0,10,0,2,3] [] Required := by
  refine priced 10003 [(667,p 0x366ad46d52907128308414420834518828c2),(111,p 0x1b356a36a948389418420a2c418820c2),(333,p 0x1b356a329928388418420a2c418820c2),(56,p 0x1b356a2a9928388418420a24318818c2)] ?_
  decide +kernel

theorem step47288 : Forces 14 118 12 [1,6,0,0,9,8,4,11,0,10,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x1b356a2a5250292712930f2c418820c2),(1,p 0xd98b515252812938b24318818c2)] ?_
  decide +kernel

theorem step47289 : Forces 14 118 12 [1,6,0,0,9,8,4,0,11,10,0,2,3] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step47290 : Forces 14 118 12 [1,6,0,0,9,8,4,0,0,10,11,2,3] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step25519 : Forces 14 118 11 [1,6,0,0,9,8,4,0,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step47285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47286⟩, step47287⟩, True.intro⟩, True.intro⟩, True.intro⟩, step47288⟩, step47289⟩, True.intro⟩, step47290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25520 : Forces 14 118 11 [1,6,0,0,9,8,4,0,0,0,10,2,3] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step13392 : Forces 14 118 10 [1,6,0,0,9,8,4,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step25514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25515⟩, step25516⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25517⟩, step25518⟩, step25519⟩, step25520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13393 : Forces 14 118 10 [1,6,0,0,0,8,4,9,0,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0xdb6a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

theorem step25521 : Forces 14 118 11 [1,6,0,0,0,8,4,0,9,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step47291 : Forces 14 118 12 [1,6,10,0,0,8,4,0,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step47292 : Forces 14 118 12 [1,6,10,11,0,8,4,0,9,0,0,2,3] [] Required := by
  refine priced 9999 [(526,p 0x36d9aa49529071283111ca40c51852882942),(1053,p 0x6d92949264a0e21061e2948),(526,p 0x5294)] ?_
  decide +kernel

theorem step132423 : Forces 14 118 14 [1,6,10,0,11,8,4,0,9,0,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step132424 : Forces 14 118 14 [1,6,10,13,11,8,4,0,9,0,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step132425 : Forces 14 118 14 [1,6,10,0,11,8,4,13,9,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step160453 : Forces 14 118 15 [1,6,10,0,11,8,4,0,9,13,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step160454 : Forces 14 118 15 [1,6,10,14,11,8,4,0,9,13,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0xd9ab50d5a4a948389418420a),(715,p 0x3662d44c941c420c)] ?_
  decide +kernel

theorem step160455 : Forces 14 118 15 [1,6,10,0,11,8,4,14,9,13,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step160456 : Forces 14 118 15 [1,6,10,0,11,8,4,0,9,13,14,2,3] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step132426 : Forces 14 118 14 [1,6,10,0,11,8,4,0,9,13,0,2,3] [] Required := by
  refine splitGap ?_ step160453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160454⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160455⟩, True.intro⟩, True.intro⟩, step160456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132427 : Forces 14 118 14 [1,6,10,0,11,8,4,0,9,0,13,2,3] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step85762 : Forces 14 118 13 [1,6,10,0,11,8,4,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step132423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132424⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132425⟩, True.intro⟩, step132426⟩, step132427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47293 : Forces 14 118 12 [1,6,10,0,11,8,4,0,9,0,0,2,3] [] Required := by
  refine advance 5 7 ?_ step85762
  decide +kernel

theorem step47294 : Forces 14 118 12 [1,6,10,0,0,8,4,11,9,0,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x1b6ca524529029472278841842082102),(666,p 0xdb6529229481e68841842082102),(667,p 0x6d529491e2108)] ?_
  decide +kernel

theorem step132428 : Forces 14 118 14 [1,6,10,0,0,8,4,0,9,11,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step160457 : Forces 14 118 15 [1,6,10,13,0,8,4,0,9,11,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step160458 : Forces 14 118 15 [1,6,10,13,14,8,4,0,9,11,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step160459 : Forces 14 118 15 [1,6,10,13,0,8,4,14,9,11,0,2,3] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step160460 : Forces 14 118 15 [1,6,10,13,0,8,4,0,9,11,14,2,3] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step132429 : Forces 14 118 14 [1,6,10,13,0,8,4,0,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step160457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160458⟩, True.intro⟩, True.intro⟩, step160459⟩, True.intro⟩, True.intro⟩, step160460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160461 : Forces 14 118 15 [1,6,10,0,13,8,4,0,9,11,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step160462 : Forces 14 118 15 [1,6,10,14,13,8,4,0,9,11,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step173587 : Forces 14 118 16 [1,6,10,0,13,8,4,14,9,11,0,2,3] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step173588 : Forces 14 118 16 [1,6,10,15,13,8,4,14,9,11,0,2,3] [] Required := by
  refine collision 2 5 6 10 38 ?_
  decide +kernel

theorem step173589 : Forces 14 118 16 [1,6,10,0,13,8,4,14,9,11,15,2,3] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step160463 : Forces 14 118 15 [1,6,10,0,13,8,4,14,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step173587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160464 : Forces 14 118 15 [1,6,10,0,13,8,4,0,9,11,14,2,3] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step132430 : Forces 14 118 14 [1,6,10,0,13,8,4,0,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step160461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160462⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160463⟩, True.intro⟩, True.intro⟩, step160464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132431 : Forces 14 118 14 [1,6,10,0,0,8,4,13,9,11,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step132432 : Forces 14 118 14 [1,6,10,0,0,8,4,0,9,11,13,2,3] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e68841842082102)] ?_
  decide +kernel

theorem step85763 : Forces 14 118 13 [1,6,10,0,0,8,4,0,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step132428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132429⟩, step132430⟩, True.intro⟩, True.intro⟩, step132431⟩, True.intro⟩, True.intro⟩, step132432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47295 : Forces 14 118 12 [1,6,10,0,0,8,4,0,9,11,0,2,3] [] Required := by
  refine advance 5 7 ?_ step85763
  decide +kernel

theorem step47296 : Forces 14 118 12 [1,6,10,0,0,8,4,0,9,0,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step25522 : Forces 14 118 11 [1,6,10,0,0,8,4,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step47291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47292⟩, step47293⟩, True.intro⟩, True.intro⟩, step47294⟩, True.intro⟩, step47295⟩, step47296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47297 : Forces 14 118 12 [1,6,0,10,0,8,4,0,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step47298 : Forces 14 118 12 [1,6,11,10,0,8,4,0,9,0,0,2,3] [] Required := by
  refine priced 9999 [(526,p 0x36d9aa49529071283111ca40c51852882942),(1053,p 0x6d92949264a0e21061e2948),(526,p 0x5294)] ?_
  decide +kernel

theorem step47299 : Forces 14 118 12 [1,6,0,10,11,8,4,0,9,0,0,2,3] [] Required := by
  refine priced 10003 [(526,p 0x36d9aa4952907128309414420834518828c2),(527,p 0x1b6cd524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step47300 : Forces 14 118 12 [1,6,0,10,0,8,4,11,9,0,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x1b6cc524529029472239482c418820c2),(1,p 0x6d529491a294824318818c2)] ?_
  decide +kernel

theorem step47301 : Forces 14 118 12 [1,6,0,10,0,8,4,0,9,11,0,2,3] [] Required := by
  refine priced 10002 [(465,p 0x366ad435692a520e290622394834518828c2),(233,p 0x366ad435692a520e25061e39482c418820c2),(232,p 0x366ad431692a520e25061e39482c418820c2),(233,p 0x366ad431692a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step47302 : Forces 14 118 12 [1,6,0,10,0,8,4,0,9,0,11,2,3] [] Required := by
  refine priced 1 [(1,p 0x294a10840529418c6)] ?_
  decide +kernel

theorem step25523 : Forces 14 118 11 [1,6,0,10,0,8,4,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step47297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47298⟩, True.intro⟩, step47299⟩, True.intro⟩, True.intro⟩, step47300⟩, True.intro⟩, step47301⟩, step47302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47303 : Forces 14 118 12 [1,6,0,0,10,8,4,0,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step47304 : Forces 14 118 12 [1,6,11,0,10,8,4,0,9,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step47305 : Forces 14 118 12 [1,6,0,11,10,8,4,0,9,0,0,2,3] [] Required := by
  refine priced 10003 [(526,p 0x36d9aa4952907128309414420834518828c2),(527,p 0x1b6cd524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step47306 : Forces 14 118 12 [1,6,0,0,10,8,4,11,9,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step47307 : Forces 14 118 12 [1,6,0,0,10,8,4,0,9,11,0,2,3] [] Required := by
  refine priced 9999 [(952,p 0x366ad435692a520e250610828f2c518828c2),(477,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step47308 : Forces 14 118 12 [1,6,0,0,10,8,4,0,9,0,11,2,3] [] Required := by
  refine priced 10 [(1,p 0x1b35492a4a0e250610828f2c418820c2),(1,p 0xa528890838b1c318818c2)] ?_
  decide +kernel

theorem step25524 : Forces 14 118 11 [1,6,0,0,10,8,4,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step47303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47304⟩, step47305⟩, True.intro⟩, True.intro⟩, True.intro⟩, step47306⟩, True.intro⟩, step47307⟩, step47308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25525 : Forces 14 118 11 [1,6,0,0,0,8,4,10,9,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1b6ca524529044d24418820c2)] ?_
  decide +kernel

theorem step25526 : Forces 14 118 11 [1,6,0,0,0,8,4,0,9,10,0,2,3] [] Required := by
  refine priced 9999 [(370,p 0x6cd5a86ad254a41c4a0c44f34518828c2),(741,p 0x6cd5a86ad254a41c4a0c44f2c418820c2)] ?_
  decide +kernel

theorem step25527 : Forces 14 118 11 [1,6,0,0,0,8,4,0,9,0,10,2,3] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step13394 : Forces 14 118 10 [1,6,0,0,0,8,4,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step25521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25522⟩, step25523⟩, step25524⟩, True.intro⟩, True.intro⟩, step25525⟩, True.intro⟩, step25526⟩, step25527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25528 : Forces 14 118 11 [1,6,0,0,0,8,4,0,0,9,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step47309 : Forces 14 118 12 [1,6,10,0,0,8,4,0,0,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step47310 : Forces 14 118 12 [1,6,10,11,0,8,4,0,0,9,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0xd9ab51554941c420c3c62902946),(1666,p 0x4a52)] ?_
  decide +kernel

theorem step132433 : Forces 14 118 14 [1,6,10,0,11,8,4,0,0,9,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step132434 : Forces 14 118 14 [1,6,10,13,11,8,4,0,0,9,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step132435 : Forces 14 118 14 [1,6,10,0,11,8,4,13,0,9,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step160465 : Forces 14 118 15 [1,6,10,0,11,8,4,0,13,9,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step160466 : Forces 14 118 15 [1,6,10,14,11,8,4,0,13,9,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0xd9ab50d5a4a948389418420a),(715,p 0x3662d44c941c420c)] ?_
  decide +kernel

theorem step173590 : Forces 14 118 16 [1,6,10,0,11,8,4,14,13,9,0,2,3] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step173591 : Forces 14 118 16 [1,6,10,15,11,8,4,14,13,9,0,2,3] [] Required := by
  refine collision 2 5 7 10 36 ?_
  decide +kernel

theorem step173592 : Forces 14 118 16 [1,6,10,0,11,8,4,14,13,9,15,2,3] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step160467 : Forces 14 118 15 [1,6,10,0,11,8,4,14,13,9,0,2,3] [] Required := by
  refine splitGap ?_ step173590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173591⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160468 : Forces 14 118 15 [1,6,10,0,11,8,4,0,13,9,14,2,3] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step132436 : Forces 14 118 14 [1,6,10,0,11,8,4,0,13,9,0,2,3] [] Required := by
  refine splitGap ?_ step160465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160466⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160467⟩, True.intro⟩, True.intro⟩, step160468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132437 : Forces 14 118 14 [1,6,10,0,11,8,4,0,0,9,13,2,3] [] Required := by
  refine priced 10000 [(588,p 0x32a92838841858a41852082102),(1177,p 0xaa6420e2c420c2104),(1176,p 0x1544841c2108)] ?_
  decide +kernel

theorem step85764 : Forces 14 118 13 [1,6,10,0,11,8,4,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step132433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132434⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132435⟩, step132436⟩, True.intro⟩, step132437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47311 : Forces 14 118 12 [1,6,10,0,11,8,4,0,0,9,0,2,3] [] Required := by
  refine advance 5 7 ?_ step85764
  decide +kernel

theorem step47312 : Forces 14 118 12 [1,6,10,0,0,8,4,11,0,9,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e25262268841842082102)] ?_
  decide +kernel

theorem step132438 : Forces 14 118 14 [1,6,10,0,0,8,4,0,11,9,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step160469 : Forces 14 118 15 [1,6,10,13,0,8,4,0,11,9,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step160470 : Forces 14 118 15 [1,6,10,13,14,8,4,0,11,9,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step160471 : Forces 14 118 15 [1,6,10,13,0,8,4,14,11,9,0,2,3] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step160472 : Forces 14 118 15 [1,6,10,13,0,8,4,0,11,9,14,2,3] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step132439 : Forces 14 118 14 [1,6,10,13,0,8,4,0,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step160469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160470⟩, True.intro⟩, True.intro⟩, step160471⟩, True.intro⟩, True.intro⟩, step160472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160473 : Forces 14 118 15 [1,6,10,0,13,8,4,0,11,9,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step160474 : Forces 14 118 15 [1,6,10,14,13,8,4,0,11,9,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step160475 : Forces 14 118 15 [1,6,10,0,13,8,4,14,11,9,0,2,3] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step160476 : Forces 14 118 15 [1,6,10,0,13,8,4,0,11,9,14,2,3] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step132440 : Forces 14 118 14 [1,6,10,0,13,8,4,0,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step160473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160474⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160475⟩, True.intro⟩, True.intro⟩, step160476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132441 : Forces 14 118 14 [1,6,10,0,0,8,4,13,11,9,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step132442 : Forces 14 118 14 [1,6,10,0,0,8,4,0,11,9,13,2,3] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e68841842082102)] ?_
  decide +kernel

theorem step85765 : Forces 14 118 13 [1,6,10,0,0,8,4,0,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step132438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132439⟩, step132440⟩, True.intro⟩, True.intro⟩, step132441⟩, True.intro⟩, True.intro⟩, step132442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47313 : Forces 14 118 12 [1,6,10,0,0,8,4,0,11,9,0,2,3] [] Required := by
  refine advance 5 7 ?_ step85765
  decide +kernel

theorem step47314 : Forces 14 118 12 [1,6,10,0,0,8,4,0,0,9,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step25529 : Forces 14 118 11 [1,6,10,0,0,8,4,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step47309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47310⟩, step47311⟩, True.intro⟩, True.intro⟩, step47312⟩, step47313⟩, True.intro⟩, step47314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25530 : Forces 14 118 11 [1,6,0,10,0,8,4,0,0,9,0,2,3] [] Required := by
  refine priced 10000 [(385,p 0x6cd5a8daa520e250622394834518828c2),(192,p 0x6cd5a8caa520e25062239482c418820c2),(192,p 0x6cd5a8caa520e25061e39482c418820c2),(385,p 0x6cd5a8aaa4a0e21061e314824418820c2),(192,p 0x6cd5a8aa64a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step47315 : Forces 14 118 12 [1,6,0,0,10,8,4,0,0,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step47316 : Forces 14 118 12 [1,6,11,0,10,8,4,0,0,9,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step47317 : Forces 14 118 12 [1,6,0,11,10,8,4,0,0,9,0,2,3] [] Required := by
  refine priced 10003 [(667,p 0x366ad46d52907128308414420834518828c2),(111,p 0x1b356a36a948389418420a2c418820c2),(333,p 0x1b356a329928388418420a2c418820c2),(56,p 0x1b356a2a9928388418420a24318818c2)] ?_
  decide +kernel

theorem step47318 : Forces 14 118 12 [1,6,0,0,10,8,4,11,0,9,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x1b356a2a5250292712930f2c418820c2),(1,p 0xd98b515252812938b24318818c2)] ?_
  decide +kernel

theorem step47319 : Forces 14 118 12 [1,6,0,0,10,8,4,0,11,9,0,2,3] [] Required := by
  refine priced 9999 [(370,p 0x366ad435692a520e250610828f34518828c2),(741,p 0x366ad435692a520e250610828f2c418820c2),(1111,p 0x18c6)] ?_
  decide +kernel

theorem step47320 : Forces 14 118 12 [1,6,0,0,10,8,4,0,0,9,11,2,3] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step25531 : Forces 14 118 11 [1,6,0,0,10,8,4,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step47315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47316⟩, step47317⟩, True.intro⟩, True.intro⟩, True.intro⟩, step47318⟩, step47319⟩, True.intro⟩, step47320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25532 : Forces 14 118 11 [1,6,0,0,0,8,4,10,0,9,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c44d24418820c2),(834,p 0x366ad454a4a04a4e3cd24418820c2)] ?_
  decide +kernel

theorem step25533 : Forces 14 118 11 [1,6,0,0,0,8,4,0,10,9,0,2,3] [] Required := by
  refine priced 9999 [(370,p 0x6cd5a86ad254a41c4a0c44f34518828c2),(741,p 0x6cd5a86ad254a41c4a0c44f2c418820c2)] ?_
  decide +kernel

theorem step25534 : Forces 14 118 11 [1,6,0,0,0,8,4,0,0,9,10,2,3] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step13395 : Forces 14 118 10 [1,6,0,0,0,8,4,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step25528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25529⟩, step25530⟩, step25531⟩, True.intro⟩, True.intro⟩, step25532⟩, step25533⟩, True.intro⟩, step25534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13396 : Forces 14 118 10 [1,6,0,0,0,8,4,0,0,0,9,2,3] [] Required := by
  refine priced 10002 [(435,p 0x6db54941c4a0c3cf24418820c2),(652,p 0x36aa2420e3cb24318818c2),(2826,p 0x55344841c59218c6),(1957,p 0x94a459218c6)] ?_
  decide +kernel

theorem step6347 : Forces 14 118 9 [1,6,0,0,0,8,4,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step13389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13390⟩, step13391⟩, step13392⟩, True.intro⟩, True.intro⟩, step13393⟩, step13394⟩, step13395⟩, step13396⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
