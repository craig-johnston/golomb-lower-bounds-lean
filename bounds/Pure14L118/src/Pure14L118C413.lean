import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31714 : Forces 14 118 11 [1,3,0,6,0,0,0,0,9,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa9a2394834518828c2),(2,p 0x6ca524aa689e314824418820c2),(2,p 0x294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step31715 : Forces 14 118 11 [1,3,10,6,0,0,0,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step31716 : Forces 14 118 11 [1,3,0,6,10,0,0,0,9,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x366a9255344731439882c518828c2),(2,p 0x89e318c)] ?_
  decide +kernel

theorem step58476 : Forces 14 118 12 [1,3,0,6,0,10,0,0,9,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step58477 : Forces 14 118 12 [1,3,11,6,0,10,0,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step100256 : Forces 14 118 13 [1,3,0,6,11,10,0,0,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step100257 : Forces 14 118 13 [1,3,12,6,11,10,0,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step100258 : Forces 14 118 13 [1,3,0,6,11,10,12,0,9,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c420c2c518828c2),(3,p 0x4210)] ?_
  decide +kernel

theorem step100259 : Forces 14 118 13 [1,3,0,6,11,10,0,12,9,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step100260 : Forces 14 118 13 [1,3,0,6,11,10,0,0,9,12,8,5,2] [] Required := by
  refine collision 3 6 9 13 27 ?_
  decide +kernel

theorem step58478 : Forces 14 118 12 [1,3,0,6,11,10,0,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step100256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100257⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100258⟩, step100259⟩, True.intro⟩, step100260⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100261 : Forces 14 118 13 [1,3,0,6,0,10,11,0,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step100262 : Forces 14 118 13 [1,3,12,6,0,10,11,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165454 : Forces 14 118 15 [1,3,0,6,12,10,11,0,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step165455 : Forces 14 118 15 [1,3,14,6,12,10,11,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step182052 : Forces 14 118 17 [1,3,0,6,12,10,11,14,9,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182053 : Forces 14 118 17 [1,3,16,6,12,10,11,14,9,0,8,5,2] [] Required := by
  refine collision 2 5 6 9 34 ?_
  decide +kernel

theorem step182054 : Forces 14 118 17 [1,3,0,6,12,10,11,14,9,16,8,5,2] [] Required := by
  refine collision 4 7 8 11 33 ?_
  decide +kernel

theorem step175896 : Forces 14 118 16 [1,3,0,6,12,10,11,14,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step182052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182053⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182054⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165456 : Forces 14 118 15 [1,3,0,6,12,10,11,14,9,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step175896
  decide +kernel

theorem step165457 : Forces 14 118 15 [1,3,0,6,12,10,11,0,9,14,8,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step140920 : Forces 14 118 14 [1,3,0,6,12,10,11,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step165454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165455⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165456⟩, True.intro⟩, step165457⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100263 : Forces 14 118 13 [1,3,0,6,12,10,11,0,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140920
  decide +kernel

theorem step100264 : Forces 14 118 13 [1,3,0,6,0,10,11,12,9,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step100265 : Forces 14 118 13 [1,3,0,6,0,10,11,0,9,12,8,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step58479 : Forces 14 118 12 [1,3,0,6,0,10,11,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step100261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100262⟩, True.intro⟩, step100263⟩, True.intro⟩, True.intro⟩, step100264⟩, True.intro⟩, step100265⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100266 : Forces 14 118 13 [1,3,0,6,0,10,0,11,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step100267 : Forces 14 118 13 [1,3,12,6,0,10,0,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165458 : Forces 14 118 15 [1,3,0,6,12,10,0,11,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step165459 : Forces 14 118 15 [1,3,14,6,12,10,0,11,9,0,8,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step182055 : Forces 14 118 17 [1,3,0,6,12,10,14,11,9,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182056 : Forces 14 118 17 [1,3,16,6,12,10,14,11,9,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step182057 : Forces 14 118 17 [1,3,0,6,12,10,14,11,9,16,8,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step175897 : Forces 14 118 16 [1,3,0,6,12,10,14,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step182055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182056⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182057⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165460 : Forces 14 118 15 [1,3,0,6,12,10,14,11,9,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step175897
  decide +kernel

theorem step165461 : Forces 14 118 15 [1,3,0,6,12,10,0,11,9,14,8,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step140921 : Forces 14 118 14 [1,3,0,6,12,10,0,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step165458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165459⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165460⟩, True.intro⟩, True.intro⟩, step165461⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100268 : Forces 14 118 13 [1,3,0,6,12,10,0,11,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140921
  decide +kernel

theorem step165462 : Forces 14 118 15 [1,3,0,6,0,10,12,11,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step165463 : Forces 14 118 15 [1,3,14,6,0,10,12,11,9,0,8,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step165464 : Forces 14 118 15 [1,3,0,6,14,10,12,11,9,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step165465 : Forces 14 118 15 [1,3,0,6,0,10,12,11,9,14,8,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step140922 : Forces 14 118 14 [1,3,0,6,0,10,12,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step165462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165463⟩, True.intro⟩, step165464⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165465⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100269 : Forces 14 118 13 [1,3,0,6,0,10,12,11,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140922
  decide +kernel

theorem step100270 : Forces 14 118 13 [1,3,0,6,0,10,0,11,9,12,8,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step58480 : Forces 14 118 12 [1,3,0,6,0,10,0,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step100266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100267⟩, True.intro⟩, step100268⟩, True.intro⟩, step100269⟩, True.intro⟩, True.intro⟩, step100270⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58481 : Forces 14 118 12 [1,3,0,6,0,10,0,0,9,11,8,5,2] [] Required := by
  refine priced 10000 [(175,p 0x5d524e622414834518828c2),(351,p 0x5d524e622394834518828c2),(176,p 0x55324e61e39482c518828c2),(351,p 0x55320e61e314824418820c2),(175,p 0x4d320e61a314824418820c2),(176,p 0x2239ce),(175,p 0x4210)] ?_
  decide +kernel

theorem step31717 : Forces 14 118 11 [1,3,0,6,0,10,0,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step58476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58477⟩, True.intro⟩, step58478⟩, True.intro⟩, step58479⟩, step58480⟩, True.intro⟩, step58481⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58482 : Forces 14 118 12 [1,3,0,6,0,0,10,0,9,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step58483 : Forces 14 118 12 [1,3,11,6,0,0,10,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step100271 : Forces 14 118 13 [1,3,0,6,11,0,10,0,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step100272 : Forces 14 118 13 [1,3,12,6,11,0,10,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step100273 : Forces 14 118 13 [1,3,0,6,11,12,10,0,9,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c420c2c518828c2),(3,p 0x4210)] ?_
  decide +kernel

theorem step165466 : Forces 14 118 15 [1,3,0,6,11,0,10,12,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step165467 : Forces 14 118 15 [1,3,14,6,11,0,10,12,9,0,8,5,2] [] Required := by
  refine collision 2 5 6 9 31 ?_
  decide +kernel

theorem step165468 : Forces 14 118 15 [1,3,0,6,11,14,10,12,9,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step165469 : Forces 14 118 15 [1,3,0,6,11,0,10,12,9,14,8,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step140923 : Forces 14 118 14 [1,3,0,6,11,0,10,12,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step165466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165467⟩, True.intro⟩, True.intro⟩, step165468⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165469⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100274 : Forces 14 118 13 [1,3,0,6,11,0,10,12,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140923
  decide +kernel

theorem step100275 : Forces 14 118 13 [1,3,0,6,11,0,10,0,9,12,8,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2e520e4c831439882c518828c2),(370,p 0x2a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step58484 : Forces 14 118 12 [1,3,0,6,11,0,10,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step100271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100272⟩, True.intro⟩, True.intro⟩, step100273⟩, True.intro⟩, step100274⟩, True.intro⟩, step100275⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100276 : Forces 14 118 13 [1,3,0,6,0,11,10,0,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step100277 : Forces 14 118 13 [1,3,12,6,0,11,10,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165470 : Forces 14 118 15 [1,3,0,6,12,11,10,0,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step165471 : Forces 14 118 15 [1,3,14,6,12,11,10,0,9,0,8,5,2] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step165472 : Forces 14 118 15 [1,3,0,6,12,11,10,14,9,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step165473 : Forces 14 118 15 [1,3,0,6,12,11,10,0,9,14,8,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step140924 : Forces 14 118 14 [1,3,0,6,12,11,10,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step165470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165471⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165472⟩, True.intro⟩, step165473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100278 : Forces 14 118 13 [1,3,0,6,12,11,10,0,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140924
  decide +kernel

theorem step100279 : Forces 14 118 13 [1,3,0,6,0,11,10,12,9,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step100280 : Forces 14 118 13 [1,3,0,6,0,11,10,0,9,12,8,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step58485 : Forces 14 118 12 [1,3,0,6,0,11,10,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step100276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100277⟩, True.intro⟩, step100278⟩, True.intro⟩, True.intro⟩, step100279⟩, True.intro⟩, step100280⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100281 : Forces 14 118 13 [1,3,0,6,0,0,10,11,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step100282 : Forces 14 118 13 [1,3,12,6,0,0,10,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165474 : Forces 14 118 15 [1,3,0,6,12,0,10,11,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step165475 : Forces 14 118 15 [1,3,14,6,12,0,10,11,9,0,8,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step182058 : Forces 14 118 17 [1,3,0,6,12,14,10,11,9,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182059 : Forces 14 118 17 [1,3,16,6,12,14,10,11,9,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step182060 : Forces 14 118 17 [1,3,0,6,12,14,10,11,9,16,8,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step175898 : Forces 14 118 16 [1,3,0,6,12,14,10,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step182058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182059⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182060⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165476 : Forces 14 118 15 [1,3,0,6,12,14,10,11,9,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step175898
  decide +kernel

theorem step165477 : Forces 14 118 15 [1,3,0,6,12,0,10,11,9,14,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] ?_
  decide +kernel

theorem step140925 : Forces 14 118 14 [1,3,0,6,12,0,10,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step165474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165475⟩, True.intro⟩, True.intro⟩, step165476⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165477⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100283 : Forces 14 118 13 [1,3,0,6,12,0,10,11,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140925
  decide +kernel

theorem step165478 : Forces 14 118 15 [1,3,0,6,0,12,10,11,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step165479 : Forces 14 118 15 [1,3,14,6,0,12,10,11,9,0,8,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step165480 : Forces 14 118 15 [1,3,0,6,14,12,10,11,9,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step165481 : Forces 14 118 15 [1,3,0,6,0,12,10,11,9,14,8,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step140926 : Forces 14 118 14 [1,3,0,6,0,12,10,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step165478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165479⟩, True.intro⟩, step165480⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165481⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100284 : Forces 14 118 13 [1,3,0,6,0,12,10,11,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140926
  decide +kernel

theorem step100285 : Forces 14 118 13 [1,3,0,6,0,0,10,11,9,12,8,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step58486 : Forces 14 118 12 [1,3,0,6,0,0,10,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step100281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100282⟩, True.intro⟩, step100283⟩, step100284⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100285⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58487 : Forces 14 118 12 [1,3,0,6,0,0,10,0,9,11,8,5,2] [] Required := by
  refine priced 10002 [(31,p 0x5ca41caa2394834518828c2),(550,p 0x5ca41c9a2394834518828c2),(31,p 0x54a41c9a231482c418820c2),(137,p 0x54941c89e31482c418820c2),(352,p 0x54941c89e314824418820c2),(107,p 0x54841c89e294824318818c2),(31,p 0x21081e294a1c318818c2),(351,p 0x421034529418c6),(31,p 0x10840631818c6)] ?_
  decide +kernel

theorem step31718 : Forces 14 118 11 [1,3,0,6,0,0,10,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step58482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58483⟩, True.intro⟩, step58484⟩, step58485⟩, True.intro⟩, step58486⟩, True.intro⟩, step58487⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58488 : Forces 14 118 12 [1,3,0,6,0,0,0,10,9,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step58489 : Forces 14 118 12 [1,3,11,6,0,0,0,10,9,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step100286 : Forces 14 118 13 [1,3,0,6,11,0,0,10,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step100287 : Forces 14 118 13 [1,3,12,6,11,0,0,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165482 : Forces 14 118 15 [1,3,0,6,11,12,0,10,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step165483 : Forces 14 118 15 [1,3,14,6,11,12,0,10,9,0,8,5,2] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step182061 : Forces 14 118 17 [1,3,0,6,11,12,14,10,9,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182062 : Forces 14 118 17 [1,3,16,6,11,12,14,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step182063 : Forces 14 118 17 [1,3,0,6,11,12,14,10,9,16,8,5,2] [] Required := by
  refine collision 3 6 9 12 29 ?_
  decide +kernel

theorem step175899 : Forces 14 118 16 [1,3,0,6,11,12,14,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step182061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182062⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182063⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165484 : Forces 14 118 15 [1,3,0,6,11,12,14,10,9,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step175899
  decide +kernel

theorem step165485 : Forces 14 118 15 [1,3,0,6,11,12,0,10,9,14,8,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step140927 : Forces 14 118 14 [1,3,0,6,11,12,0,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step165482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165483⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165484⟩, True.intro⟩, True.intro⟩, step165485⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100288 : Forces 14 118 13 [1,3,0,6,11,12,0,10,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140927
  decide +kernel

theorem step165486 : Forces 14 118 15 [1,3,0,6,11,0,12,10,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step165487 : Forces 14 118 15 [1,3,14,6,11,0,12,10,9,0,8,5,2] [] Required := by
  refine collision 2 5 6 9 31 ?_
  decide +kernel

theorem step165488 : Forces 14 118 15 [1,3,0,6,11,14,12,10,9,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step165489 : Forces 14 118 15 [1,3,0,6,11,0,12,10,9,14,8,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step140928 : Forces 14 118 14 [1,3,0,6,11,0,12,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step165486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165487⟩, True.intro⟩, True.intro⟩, step165488⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165489⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100289 : Forces 14 118 13 [1,3,0,6,11,0,12,10,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140928
  decide +kernel

theorem step100290 : Forces 14 118 13 [1,3,0,6,11,0,0,10,9,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x154c8314398834518828c2),(2,p 0x13447314318824418820c2),(2,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step58490 : Forces 14 118 12 [1,3,0,6,11,0,0,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step100286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100287⟩, True.intro⟩, True.intro⟩, step100288⟩, step100289⟩, True.intro⟩, True.intro⟩, step100290⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100291 : Forces 14 118 13 [1,3,0,6,0,11,0,10,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step100292 : Forces 14 118 13 [1,3,12,6,0,11,0,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165490 : Forces 14 118 15 [1,3,0,6,12,11,0,10,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step165491 : Forces 14 118 15 [1,3,14,6,12,11,0,10,9,0,8,5,2] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step182064 : Forces 14 118 17 [1,3,0,6,12,11,14,10,9,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182065 : Forces 14 118 17 [1,3,16,6,12,11,14,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step182066 : Forces 14 118 17 [1,3,0,6,12,11,14,10,9,16,8,5,2] [] Required := by
  refine collision 3 6 9 12 29 ?_
  decide +kernel

theorem step175900 : Forces 14 118 16 [1,3,0,6,12,11,14,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step182064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182065⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182066⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165492 : Forces 14 118 15 [1,3,0,6,12,11,14,10,9,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step175900
  decide +kernel

theorem step165493 : Forces 14 118 15 [1,3,0,6,12,11,0,10,9,14,8,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step140929 : Forces 14 118 14 [1,3,0,6,12,11,0,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step165490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165491⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165492⟩, True.intro⟩, True.intro⟩, step165493⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100293 : Forces 14 118 13 [1,3,0,6,12,11,0,10,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140929
  decide +kernel

theorem step165494 : Forces 14 118 15 [1,3,0,6,0,11,12,10,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step165495 : Forces 14 118 15 [1,3,14,6,0,11,12,10,9,0,8,5,2] [] Required := by
  refine collision 1 4 5 7 23 ?_
  decide +kernel

theorem step165496 : Forces 14 118 15 [1,3,0,6,14,11,12,10,9,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step165497 : Forces 14 118 15 [1,3,0,6,0,11,12,10,9,14,8,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step140930 : Forces 14 118 14 [1,3,0,6,0,11,12,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step165494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165495⟩, True.intro⟩, step165496⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165497⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100294 : Forces 14 118 13 [1,3,0,6,0,11,12,10,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140930
  decide +kernel

theorem step100295 : Forces 14 118 13 [1,3,0,6,0,11,0,10,9,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step58491 : Forces 14 118 12 [1,3,0,6,0,11,0,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step100291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100292⟩, True.intro⟩, step100293⟩, True.intro⟩, step100294⟩, True.intro⟩, True.intro⟩, step100295⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100296 : Forces 14 118 13 [1,3,0,6,0,0,11,10,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step100297 : Forces 14 118 13 [1,3,12,6,0,0,11,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165498 : Forces 14 118 15 [1,3,0,6,12,0,11,10,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step165499 : Forces 14 118 15 [1,3,14,6,12,0,11,10,9,0,8,5,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step182067 : Forces 14 118 17 [1,3,0,6,12,14,11,10,9,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182068 : Forces 14 118 17 [1,3,16,6,12,14,11,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step182069 : Forces 14 118 17 [1,3,0,6,12,14,11,10,9,16,8,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step175901 : Forces 14 118 16 [1,3,0,6,12,14,11,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step182067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182068⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182069⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165500 : Forces 14 118 15 [1,3,0,6,12,14,11,10,9,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step175901
  decide +kernel

theorem step165501 : Forces 14 118 15 [1,3,0,6,12,0,11,10,9,14,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] ?_
  decide +kernel

theorem step140931 : Forces 14 118 14 [1,3,0,6,12,0,11,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step165498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165499⟩, True.intro⟩, True.intro⟩, step165500⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165501⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100298 : Forces 14 118 13 [1,3,0,6,12,0,11,10,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140931
  decide +kernel

theorem step165502 : Forces 14 118 15 [1,3,0,6,0,12,11,10,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step165503 : Forces 14 118 15 [1,3,14,6,0,12,11,10,9,0,8,5,2] [] Required := by
  refine collision 1 4 5 7 23 ?_
  decide +kernel

theorem step182070 : Forces 14 118 17 [1,3,0,6,14,12,11,10,9,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182071 : Forces 14 118 17 [1,3,16,6,14,12,11,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step182072 : Forces 14 118 17 [1,3,0,6,14,12,11,10,9,16,8,5,2] [] Required := by
  refine collision 5 8 8 11 33 ?_
  decide +kernel

theorem step175902 : Forces 14 118 16 [1,3,0,6,14,12,11,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step182070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182072⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165504 : Forces 14 118 15 [1,3,0,6,14,12,11,10,9,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step175902
  decide +kernel

theorem step165505 : Forces 14 118 15 [1,3,0,6,0,12,11,10,9,14,8,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step140932 : Forces 14 118 14 [1,3,0,6,0,12,11,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step165502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165503⟩, True.intro⟩, step165504⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165505⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100299 : Forces 14 118 13 [1,3,0,6,0,12,11,10,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140932
  decide +kernel

theorem step100300 : Forces 14 118 13 [1,3,0,6,0,0,11,10,9,12,8,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step58492 : Forces 14 118 12 [1,3,0,6,0,0,11,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step100296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100297⟩, True.intro⟩, step100298⟩, step100299⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100300⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58493 : Forces 14 118 12 [1,3,0,6,0,0,0,10,9,11,8,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step31719 : Forces 14 118 11 [1,3,0,6,0,0,0,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step58488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58489⟩, True.intro⟩, step58490⟩, step58491⟩, step58492⟩, True.intro⟩, True.intro⟩, step58493⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31720 : Forces 14 118 11 [1,3,0,6,0,0,0,0,9,10,8,5,2] [] Required := by
  refine priced 10002 [(517,p 0xbaa9a2394834518828c2),(62,p 0xaa68a239482c518828c2),(27,p 0xaa689e31482c518828c2),(418,p 0xaa689e314824418820c2),(27,p 0x9a679e314824418820c2),(10,p 0x9a279a31481c318818c2),(99,p 0x9a279a29481c318818c2),(275,p 0x2689e314a1c318818c2),(10,p 0x2689a314a1c318818c2),(79,p 0x1344d18a50e18c4),(10,p 0x1144d14a50e18c4),(179,p 0x2279a294a)] ?_
  decide +kernel

theorem step17310 : Forces 14 118 10 [1,3,0,6,0,0,0,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step31714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31715⟩, True.intro⟩, step31716⟩, step31717⟩, step31718⟩, step31719⟩, True.intro⟩, step31720⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17311 : Forces 14 118 10 [1,3,0,6,0,0,0,0,0,9,8,5,2] [] Required := by
  refine priced 10003 [(556,p 0x36aa689e314824418820c2),(1111,p 0x2eaa289e314824418820c2),(1111,p 0x44739c294a)] ?_
  decide +kernel

theorem step8370 : Forces 14 118 9 [1,3,0,0,6,0,0,0,0,0,0,5,2] [8] Required := by
  refine priced 58 [(4,p 0x36db6baa990628f34518828c2),(2,p 0x36daaaa688e628d24418820c2),(2,p 0x36aa69a278c62891c318818c2)] ?_
  decide +kernel

theorem step8371 : Forces 14 118 9 [1,3,8,0,6,0,0,0,0,0,0,5,2] [] Required := by
  refine priced 10000 [(370,p 0x1b6d955344831468a41852082902),(371,p 0x1b6d555344831468a41852082902),(370,p 0x1b6d555344731468a41852082902),(2593,p 0x2eaa689e318c)] ?_
  decide +kernel

theorem step17312 : Forces 14 118 10 [1,3,0,8,6,0,0,0,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5d54c8314398834518828c2),(2,p 0x1b6d5553447314318824418820c2),(2,p 0xdaa9a689e318a1c318818c2)] ?_
  decide +kernel

theorem step17313 : Forces 14 118 10 [1,3,9,8,6,0,0,0,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x36db6baa99062873103186),(2,p 0x1b6d55534473143188),(2,p 0xdaa9a689e318a)] ?_
  decide +kernel

theorem step17314 : Forces 14 118 10 [1,3,0,8,6,9,0,0,0,0,0,5,2] [] Required := by
  refine priced 9998 [(833,p 0xdb6daea92730839441c834618830c2),(417,p 0xdaa9a239ce),(417,p 0xbaa9a239ce)] ?_
  decide +kernel

theorem step31721 : Forces 14 118 11 [1,3,0,8,6,0,9,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c8314398834518828c2),(2,p 0xdb6aaa4a0e447314318824418820c2),(2,p 0x6d54d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step31722 : Forces 14 118 11 [1,3,10,8,6,0,9,0,0,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step31723 : Forces 14 118 11 [1,3,0,8,6,10,9,0,0,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6db6d5250712830841442082c518828c2)] ?_
  decide +kernel

theorem step58494 : Forces 14 118 12 [1,3,0,8,6,0,9,10,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step58495 : Forces 14 118 12 [1,3,11,8,6,0,9,10,0,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step58496 : Forces 14 118 12 [1,3,0,8,6,11,9,10,0,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xdb6d94940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step100301 : Forces 14 118 13 [1,3,0,8,6,0,9,10,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step100302 : Forces 14 118 13 [1,3,12,8,6,0,9,10,11,0,0,5,2] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step100303 : Forces 14 118 13 [1,3,0,8,6,12,9,10,11,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step100304 : Forces 14 118 13 [1,3,0,8,6,0,9,10,11,12,0,5,2] [] Required := by
  refine priced 28 [(1,p 0xd9ab50d5a45ad04c8314418834518828c2),(1,p 0xd9ab50d5a45ad04c831439882c518828c2),(1,p 0x6cd5a862d244831439882c518828c2)] ?_
  decide +kernel

theorem step100305 : Forces 14 118 13 [1,3,0,8,6,0,9,10,11,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step58497 : Forces 14 118 12 [1,3,0,8,6,0,9,10,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step100301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100302⟩, True.intro⟩, True.intro⟩, step100303⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100304⟩, step100305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58498 : Forces 14 118 12 [1,3,0,8,6,0,9,10,0,11,0,5,2] [] Required := by
  refine priced 10001 [(556,p 0x366ad46cb4a0524e4c831441882c518828c2),(555,p 0x366ad464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step100306 : Forces 14 118 13 [1,3,0,8,6,0,9,10,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step100307 : Forces 14 118 13 [1,3,12,8,6,0,9,10,0,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step100308 : Forces 14 118 13 [1,3,0,8,6,12,9,10,0,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step140933 : Forces 14 118 14 [1,3,0,8,6,0,9,10,12,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step140934 : Forces 14 118 14 [1,3,13,8,6,0,9,10,12,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step140935 : Forces 14 118 14 [1,3,0,8,6,13,9,10,12,0,11,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step140936 : Forces 14 118 14 [1,3,0,8,6,0,9,10,12,13,11,5,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step100309 : Forces 14 118 13 [1,3,0,8,6,0,9,10,12,0,11,5,2] [] Required := by
  refine splitGap ?_ step140933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140934⟩, True.intro⟩, True.intro⟩, step140935⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140936⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140937 : Forces 14 118 14 [1,3,0,8,6,0,9,10,0,12,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step140938 : Forces 14 118 14 [1,3,13,8,6,0,9,10,0,12,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step140939 : Forces 14 118 14 [1,3,0,8,6,13,9,10,0,12,11,5,2] [] Required := by
  refine collision 4 7 9 12 28 ?_
  decide +kernel

theorem step140940 : Forces 14 118 14 [1,3,0,8,6,0,9,10,13,12,11,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step100310 : Forces 14 118 13 [1,3,0,8,6,0,9,10,0,12,11,5,2] [] Required := by
  refine splitGap ?_ step140937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140938⟩, True.intro⟩, True.intro⟩, step140939⟩, True.intro⟩, True.intro⟩, step140940⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58499 : Forces 14 118 12 [1,3,0,8,6,0,9,10,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step100306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100307⟩, True.intro⟩, True.intro⟩, step100308⟩, True.intro⟩, True.intro⟩, step100309⟩, step100310⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31724 : Forces 14 118 11 [1,3,0,8,6,0,9,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step58494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58495⟩, True.intro⟩, True.intro⟩, step58496⟩, True.intro⟩, True.intro⟩, step58497⟩, step58498⟩, step58499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58500 : Forces 14 118 12 [1,3,0,8,6,0,9,0,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step58501 : Forces 14 118 12 [1,3,11,8,6,0,9,0,10,0,0,5,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step58502 : Forces 14 118 12 [1,3,0,8,6,11,9,0,10,0,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x36d9aa4952907128308414420834518828c2),(527,p 0x1b6cd524a928389418420a2c518828c2),(526,p 0xb5ac4210)] ?_
  decide +kernel

theorem step100311 : Forces 14 118 13 [1,3,0,8,6,0,9,11,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step100312 : Forces 14 118 13 [1,3,12,8,6,0,9,11,10,0,0,5,2] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step100313 : Forces 14 118 13 [1,3,0,8,6,12,9,11,10,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step100314 : Forces 14 118 13 [1,3,0,8,6,0,9,11,10,12,0,5,2] [] Required := by
  refine priced 28 [(1,p 0xd9ab50d5a45ad04c8314418834518828c2),(1,p 0xd9ab50d5a45ad04c831439882c518828c2),(1,p 0x6cd5a862d244831439882c518828c2)] ?_
  decide +kernel

theorem step140941 : Forces 14 118 14 [1,3,0,8,6,0,9,11,10,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step140942 : Forces 14 118 14 [1,3,13,8,6,0,9,11,10,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step140943 : Forces 14 118 14 [1,3,0,8,6,13,9,11,10,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step140944 : Forces 14 118 14 [1,3,0,8,6,0,9,11,10,13,12,5,2] [] Required := by
  refine collision 6 9 9 12 30 ?_
  decide +kernel

theorem step100315 : Forces 14 118 13 [1,3,0,8,6,0,9,11,10,0,12,5,2] [] Required := by
  refine splitGap ?_ step140941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140942⟩, True.intro⟩, True.intro⟩, step140943⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140944⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58503 : Forces 14 118 12 [1,3,0,8,6,0,9,11,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step100311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100312⟩, True.intro⟩, True.intro⟩, step100313⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100314⟩, step100315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58504 : Forces 14 118 12 [1,3,0,8,6,0,9,0,10,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step100316 : Forces 14 118 13 [1,3,0,8,6,0,9,0,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step100317 : Forces 14 118 13 [1,3,12,8,6,0,9,0,10,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step100318 : Forces 14 118 13 [1,3,0,8,6,12,9,0,10,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step140945 : Forces 14 118 14 [1,3,0,8,6,0,9,12,10,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step140946 : Forces 14 118 14 [1,3,13,8,6,0,9,12,10,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step140947 : Forces 14 118 14 [1,3,0,8,6,13,9,12,10,0,11,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step140948 : Forces 14 118 14 [1,3,0,8,6,0,9,12,10,13,11,5,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step100319 : Forces 14 118 13 [1,3,0,8,6,0,9,12,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step140945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140946⟩, True.intro⟩, True.intro⟩, step140947⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140948⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100320 : Forces 14 118 13 [1,3,0,8,6,0,9,0,10,12,11,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2e520e4c831439882c518828c2),(370,p 0x2a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step58505 : Forces 14 118 12 [1,3,0,8,6,0,9,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step100316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100317⟩, True.intro⟩, True.intro⟩, step100318⟩, True.intro⟩, step100319⟩, True.intro⟩, step100320⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31725 : Forces 14 118 11 [1,3,0,8,6,0,9,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step58500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58501⟩, True.intro⟩, True.intro⟩, step58502⟩, True.intro⟩, step58503⟩, True.intro⟩, step58504⟩, step58505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31726 : Forces 14 118 11 [1,3,0,8,6,0,9,0,0,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8daa520e44831439882c518828c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step58506 : Forces 14 118 12 [1,3,0,8,6,0,9,0,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36dae520e4c8314398834518828c2),(2,p 0x36aaa4a0e447314318824418820c2),(2,p 0x154d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step58507 : Forces 14 118 12 [1,3,11,8,6,0,9,0,0,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step58508 : Forces 14 118 12 [1,3,0,8,6,11,9,0,0,0,10,5,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step100321 : Forces 14 118 13 [1,3,0,8,6,0,9,11,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step100322 : Forces 14 118 13 [1,3,12,8,6,0,9,11,0,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step100323 : Forces 14 118 13 [1,3,0,8,6,12,9,11,0,0,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x1b5ca4a04a4e2c518828c2),(2,p 0x2a4a52)] ?_
  decide +kernel

theorem step140949 : Forces 14 118 14 [1,3,0,8,6,0,9,11,12,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step140950 : Forces 14 118 14 [1,3,13,8,6,0,9,11,12,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step182073 : Forces 14 118 17 [1,3,0,8,6,13,9,11,12,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182074 : Forces 14 118 17 [1,3,16,8,6,13,9,11,12,0,10,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step182075 : Forces 14 118 17 [1,3,0,8,6,13,9,11,12,16,10,5,2] [] Required := by
  refine collision 5 8 9 13 33 ?_
  decide +kernel

theorem step175903 : Forces 14 118 16 [1,3,0,8,6,13,9,11,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step182073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182075⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165506 : Forces 14 118 15 [1,3,0,8,6,13,9,11,12,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step175903
  decide +kernel

theorem step140951 : Forces 14 118 14 [1,3,0,8,6,13,9,11,12,0,10,5,2] [] Required := by
  refine advance 3 5 ?_ step165506
  decide +kernel

theorem step140952 : Forces 14 118 14 [1,3,0,8,6,0,9,11,12,13,10,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step100324 : Forces 14 118 13 [1,3,0,8,6,0,9,11,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step140949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140950⟩, True.intro⟩, True.intro⟩, step140951⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140952⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100325 : Forces 14 118 13 [1,3,0,8,6,0,9,11,0,12,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x6ca4a04a4e44831439882c518828c2),(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step58509 : Forces 14 118 12 [1,3,0,8,6,0,9,11,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step100321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100322⟩, True.intro⟩, True.intro⟩, step100323⟩, True.intro⟩, True.intro⟩, step100324⟩, step100325⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100326 : Forces 14 118 13 [1,3,0,8,6,0,9,0,11,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step100327 : Forces 14 118 13 [1,3,12,8,6,0,9,0,11,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step100328 : Forces 14 118 13 [1,3,0,8,6,12,9,0,11,0,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cc524a928388418420a2c518828c2),(1,p 0xa5284210)] ?_
  decide +kernel

theorem step140953 : Forces 14 118 14 [1,3,0,8,6,0,9,12,11,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step140954 : Forces 14 118 14 [1,3,13,8,6,0,9,12,11,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step182076 : Forces 14 118 17 [1,3,0,8,6,13,9,12,11,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182077 : Forces 14 118 17 [1,3,16,8,6,13,9,12,11,0,10,5,2] [] Required := by
  refine collision 0 5 5 8 34 ?_
  decide +kernel

theorem step182078 : Forces 14 118 17 [1,3,0,8,6,13,9,12,11,16,10,5,2] [] Required := by
  refine collision 3 6 8 10 27 ?_
  decide +kernel

theorem step175904 : Forces 14 118 16 [1,3,0,8,6,13,9,12,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step182076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182077⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182078⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165507 : Forces 14 118 15 [1,3,0,8,6,13,9,12,11,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step175904
  decide +kernel

theorem step140955 : Forces 14 118 14 [1,3,0,8,6,13,9,12,11,0,10,5,2] [] Required := by
  refine advance 3 5 ?_ step165507
  decide +kernel

theorem step140956 : Forces 14 118 14 [1,3,0,8,6,0,9,12,11,13,10,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step100329 : Forces 14 118 13 [1,3,0,8,6,0,9,12,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step140953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140954⟩, True.intro⟩, True.intro⟩, step140955⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140956⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100330 : Forces 14 118 13 [1,3,0,8,6,0,9,0,11,12,10,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2e520e4c831439882c518828c2),(370,p 0x2a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step58510 : Forces 14 118 12 [1,3,0,8,6,0,9,0,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step100326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100327⟩, True.intro⟩, True.intro⟩, step100328⟩, True.intro⟩, step100329⟩, True.intro⟩, step100330⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58511 : Forces 14 118 12 [1,3,0,8,6,0,9,0,0,11,10,5,2] [] Required := by
  refine priced 9 [(1,p 0xdaa4a0e44831439882c518828c2),(1,p 0x4c8420318c)] ?_
  decide +kernel

theorem step31727 : Forces 14 118 11 [1,3,0,8,6,0,9,0,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step58506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58507⟩, True.intro⟩, True.intro⟩, step58508⟩, True.intro⟩, step58509⟩, step58510⟩, step58511⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17315 : Forces 14 118 10 [1,3,0,8,6,0,9,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step31721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31722⟩, True.intro⟩, True.intro⟩, step31723⟩, True.intro⟩, step31724⟩, step31725⟩, step31726⟩, step31727⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
