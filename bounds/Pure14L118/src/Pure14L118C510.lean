import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32869 : Forces 14 118 11 [1,3,0,0,8,0,0,0,6,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4baa990628f34518828c2),(2,p 0x6cd5a8aa688e628d24418820c2),(2,p 0xd5ac9a278c62891c318818c2)] ?_
  decide +kernel

theorem step32870 : Forces 14 118 11 [1,3,10,0,8,0,0,0,6,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5913c63182108)] ?_
  decide +kernel

theorem step32871 : Forces 14 118 11 [1,3,0,10,8,0,0,0,6,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25d54c8314398834518828c2)] ?_
  decide +kernel

theorem step62472 : Forces 14 118 12 [1,3,0,0,8,10,0,0,6,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step62473 : Forces 14 118 12 [1,3,11,0,8,10,0,0,6,9,0,5,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step62474 : Forces 14 118 12 [1,3,0,11,8,10,0,0,6,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step108379 : Forces 14 118 13 [1,3,0,0,8,10,11,0,6,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step108380 : Forces 14 118 13 [1,3,12,0,8,10,11,0,6,9,0,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step108381 : Forces 14 118 13 [1,3,0,12,8,10,11,0,6,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step108382 : Forces 14 118 13 [1,3,0,0,8,10,11,12,6,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step108383 : Forces 14 118 13 [1,3,0,0,8,10,11,0,6,9,12,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step62475 : Forces 14 118 12 [1,3,0,0,8,10,11,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step108379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108380⟩, step108381⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108382⟩, True.intro⟩, True.intro⟩, step108383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62476 : Forces 14 118 12 [1,3,0,0,8,10,0,11,6,9,0,5,2] [] Required := by
  refine priced 10001 [(455,p 0x366ad435691ab41528e612728f34618830c2),(454,p 0x366ad4356916b41524e610728d2c518828c2),(455,p 0x739c18c6)] ?_
  decide +kernel

theorem step62477 : Forces 14 118 12 [1,3,0,0,8,10,0,0,6,9,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step32872 : Forces 14 118 11 [1,3,0,0,8,10,0,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step62472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62473⟩, step62474⟩, True.intro⟩, True.intro⟩, step62475⟩, step62476⟩, True.intro⟩, True.intro⟩, step62477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62478 : Forces 14 118 12 [1,3,0,0,8,0,10,0,6,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step62479 : Forces 14 118 12 [1,3,11,0,8,0,10,0,6,9,0,5,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step62480 : Forces 14 118 12 [1,3,0,11,8,0,10,0,6,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step108384 : Forces 14 118 13 [1,3,0,0,8,11,10,0,6,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step108385 : Forces 14 118 13 [1,3,12,0,8,11,10,0,6,9,0,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step108386 : Forces 14 118 13 [1,3,0,12,8,11,10,0,6,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step147644 : Forces 14 118 14 [1,3,0,0,8,11,10,12,6,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step167011 : Forces 14 118 15 [1,3,13,0,8,11,10,12,6,9,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step167012 : Forces 14 118 15 [1,3,13,14,8,11,10,12,6,9,0,5,2] [] Required := by
  refine collision 2 4 7 10 27 ?_
  decide +kernel

theorem step167013 : Forces 14 118 15 [1,3,13,0,8,11,10,12,6,9,14,5,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step147645 : Forces 14 118 14 [1,3,13,0,8,11,10,12,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step167011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167012⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147646 : Forces 14 118 14 [1,3,0,13,8,11,10,12,6,9,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step147647 : Forces 14 118 14 [1,3,0,0,8,11,10,12,6,9,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step108387 : Forces 14 118 13 [1,3,0,0,8,11,10,12,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step147644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147645⟩, step147646⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108388 : Forces 14 118 13 [1,3,0,0,8,11,10,0,6,9,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step62481 : Forces 14 118 12 [1,3,0,0,8,11,10,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step108384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108385⟩, step108386⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108387⟩, True.intro⟩, True.intro⟩, step108388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108389 : Forces 14 118 13 [1,3,0,0,8,0,10,11,6,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step108390 : Forces 14 118 13 [1,3,12,0,8,0,10,11,6,9,0,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step108391 : Forces 14 118 13 [1,3,0,12,8,0,10,11,6,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step108392 : Forces 14 118 13 [1,3,0,0,8,12,10,11,6,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b40f2c518828c2)] ?_
  decide +kernel

theorem step108393 : Forces 14 118 13 [1,3,0,0,8,0,10,11,6,9,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step62482 : Forces 14 118 12 [1,3,0,0,8,0,10,11,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step108389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108390⟩, step108391⟩, True.intro⟩, step108392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62483 : Forces 14 118 12 [1,3,0,0,8,0,10,0,6,9,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step32873 : Forces 14 118 11 [1,3,0,0,8,0,10,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step62478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62479⟩, step62480⟩, True.intro⟩, step62481⟩, True.intro⟩, step62482⟩, True.intro⟩, True.intro⟩, step62483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32874 : Forces 14 118 11 [1,3,0,0,8,0,0,10,6,9,0,5,2] [] Required := by
  refine priced 10001 [(395,p 0x6cd5a86ad235682aa92628f34618830c2),(526,p 0x6cd5a86ad22d682a990628d2c518828c2),(132,p 0x78c63091c318818c2),(131,p 0x3c631818c6)] ?_
  decide +kernel

theorem step32875 : Forces 14 118 11 [1,3,0,0,8,0,0,0,6,9,10,5,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step17550 : Forces 14 118 10 [1,3,0,0,8,0,0,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step32869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32870⟩, step32871⟩, True.intro⟩, step32872⟩, step32873⟩, step32874⟩, True.intro⟩, True.intro⟩, step32875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32876 : Forces 14 118 11 [1,3,0,0,8,0,0,0,6,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa990628f34518828c2),(2,p 0x6ca524aa688e628d24418820c2),(2,p 0xa5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step32877 : Forces 14 118 11 [1,3,10,0,8,0,0,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step62484 : Forces 14 118 12 [1,3,0,10,8,0,0,0,6,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d54c8314398834518828c2),(2,p 0x365292553447314318824418820c2),(2,p 0x294a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step62485 : Forces 14 118 12 [1,3,11,10,8,0,0,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step108394 : Forces 14 118 13 [1,3,0,10,8,11,0,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step108395 : Forces 14 118 13 [1,3,12,10,8,11,0,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step147648 : Forces 14 118 14 [1,3,0,10,8,11,12,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step147649 : Forces 14 118 14 [1,3,13,10,8,11,12,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step147650 : Forces 14 118 14 [1,3,0,10,8,11,12,13,6,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step147651 : Forces 14 118 14 [1,3,0,10,8,11,12,0,6,13,9,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step108396 : Forces 14 118 13 [1,3,0,10,8,11,12,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step147648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147649⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147650⟩, True.intro⟩, step147651⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108397 : Forces 14 118 13 [1,3,0,10,8,11,0,12,6,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step108398 : Forces 14 118 13 [1,3,0,10,8,11,0,0,6,12,9,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step62486 : Forces 14 118 12 [1,3,0,10,8,11,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step108394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108395⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108396⟩, step108397⟩, True.intro⟩, step108398⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108399 : Forces 14 118 13 [1,3,0,10,8,0,11,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step108400 : Forces 14 118 13 [1,3,12,10,8,0,11,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step147652 : Forces 14 118 14 [1,3,0,10,8,12,11,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step147653 : Forces 14 118 14 [1,3,13,10,8,12,11,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step147654 : Forces 14 118 14 [1,3,0,10,8,12,11,13,6,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step147655 : Forces 14 118 14 [1,3,0,10,8,12,11,0,6,13,9,5,2] [] Required := by
  refine priced 6 [(1,p 0x54941c420c24418820c2)] ?_
  decide +kernel

theorem step108401 : Forces 14 118 13 [1,3,0,10,8,12,11,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step147652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147654⟩, True.intro⟩, step147655⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108402 : Forces 14 118 13 [1,3,0,10,8,0,11,12,6,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step108403 : Forces 14 118 13 [1,3,0,10,8,0,11,0,6,12,9,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step62487 : Forces 14 118 12 [1,3,0,10,8,0,11,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step108399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108400⟩, True.intro⟩, True.intro⟩, step108401⟩, True.intro⟩, step108402⟩, True.intro⟩, step108403⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108404 : Forces 14 118 13 [1,3,0,10,8,0,0,11,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step108405 : Forces 14 118 13 [1,3,12,10,8,0,0,11,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step147656 : Forces 14 118 14 [1,3,0,10,8,12,0,11,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step147657 : Forces 14 118 14 [1,3,13,10,8,12,0,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step147658 : Forces 14 118 14 [1,3,0,10,8,12,13,11,6,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step147659 : Forces 14 118 14 [1,3,0,10,8,12,0,11,6,13,9,5,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step108406 : Forces 14 118 13 [1,3,0,10,8,12,0,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step147656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147657⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147658⟩, True.intro⟩, True.intro⟩, step147659⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147660 : Forces 14 118 14 [1,3,0,10,8,0,12,11,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step147661 : Forces 14 118 14 [1,3,13,10,8,0,12,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step176992 : Forces 14 118 16 [1,3,0,10,8,13,12,11,6,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step176993 : Forces 14 118 16 [1,3,15,10,8,13,12,11,6,0,9,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step176994 : Forces 14 118 16 [1,3,0,10,8,13,12,11,6,15,9,5,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step167014 : Forces 14 118 15 [1,3,0,10,8,13,12,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step176992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176993⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147662 : Forces 14 118 14 [1,3,0,10,8,13,12,11,6,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step167014
  decide +kernel

theorem step147663 : Forces 14 118 14 [1,3,0,10,8,0,12,11,6,13,9,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step108407 : Forces 14 118 13 [1,3,0,10,8,0,12,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step147660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147661⟩, True.intro⟩, True.intro⟩, step147662⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147663⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108408 : Forces 14 118 13 [1,3,0,10,8,0,0,11,6,12,9,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step62488 : Forces 14 118 12 [1,3,0,10,8,0,0,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step108404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108405⟩, True.intro⟩, True.intro⟩, step108406⟩, step108407⟩, True.intro⟩, True.intro⟩, step108408⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62489 : Forces 14 118 12 [1,3,0,10,8,0,0,0,6,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d54c8314398834518828c2),(2,p 0x553447314318824418820c2),(2,p 0x2689e318a1c318818c2)] ?_
  decide +kernel

theorem step32878 : Forces 14 118 11 [1,3,0,10,8,0,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step62484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62485⟩, True.intro⟩, True.intro⟩, step62486⟩, step62487⟩, step62488⟩, True.intro⟩, step62489⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62490 : Forces 14 118 12 [1,3,0,0,8,10,0,0,6,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step62491 : Forces 14 118 12 [1,3,11,0,8,10,0,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step108409 : Forces 14 118 13 [1,3,0,11,8,10,0,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step108410 : Forces 14 118 13 [1,3,12,11,8,10,0,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step147664 : Forces 14 118 14 [1,3,0,11,8,10,12,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step147665 : Forces 14 118 14 [1,3,13,11,8,10,12,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step147666 : Forces 14 118 14 [1,3,0,11,8,10,12,13,6,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step147667 : Forces 14 118 14 [1,3,0,11,8,10,12,0,6,13,9,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step108411 : Forces 14 118 13 [1,3,0,11,8,10,12,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step147664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147665⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147666⟩, True.intro⟩, step147667⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108412 : Forces 14 118 13 [1,3,0,11,8,10,0,12,6,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step108413 : Forces 14 118 13 [1,3,0,11,8,10,0,0,6,12,9,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step62492 : Forces 14 118 12 [1,3,0,11,8,10,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step108409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108410⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108411⟩, step108412⟩, True.intro⟩, step108413⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108414 : Forces 14 118 13 [1,3,0,0,8,10,11,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step108415 : Forces 14 118 13 [1,3,12,0,8,10,11,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step147668 : Forces 14 118 14 [1,3,0,12,8,10,11,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step147669 : Forces 14 118 14 [1,3,13,12,8,10,11,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step147670 : Forces 14 118 14 [1,3,0,12,8,10,11,13,6,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step147671 : Forces 14 118 14 [1,3,0,12,8,10,11,0,6,13,9,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step108416 : Forces 14 118 13 [1,3,0,12,8,10,11,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step147668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147669⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147670⟩, True.intro⟩, step147671⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108417 : Forces 14 118 13 [1,3,0,0,8,10,11,12,6,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step108418 : Forces 14 118 13 [1,3,0,0,8,10,11,0,6,12,9,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step62493 : Forces 14 118 12 [1,3,0,0,8,10,11,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step108414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108415⟩, step108416⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108417⟩, True.intro⟩, step108418⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108419 : Forces 14 118 13 [1,3,0,0,8,10,0,11,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step108420 : Forces 14 118 13 [1,3,12,0,8,10,0,11,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step147672 : Forces 14 118 14 [1,3,0,12,8,10,0,11,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step147673 : Forces 14 118 14 [1,3,13,12,8,10,0,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step147674 : Forces 14 118 14 [1,3,0,12,8,10,13,11,6,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step147675 : Forces 14 118 14 [1,3,0,12,8,10,0,11,6,13,9,5,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step108421 : Forces 14 118 13 [1,3,0,12,8,10,0,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step147672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147673⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147674⟩, True.intro⟩, True.intro⟩, step147675⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147676 : Forces 14 118 14 [1,3,0,0,8,10,12,11,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step147677 : Forces 14 118 14 [1,3,13,0,8,10,12,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step176995 : Forces 14 118 16 [1,3,0,13,8,10,12,11,6,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step176996 : Forces 14 118 16 [1,3,15,13,8,10,12,11,6,0,9,5,2] [] Required := by
  refine collision 1 5 5 9 39 ?_
  decide +kernel

theorem step176997 : Forces 14 118 16 [1,3,0,13,8,10,12,11,6,15,9,5,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step167015 : Forces 14 118 15 [1,3,0,13,8,10,12,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step176995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176997⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147678 : Forces 14 118 14 [1,3,0,13,8,10,12,11,6,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step167015
  decide +kernel

theorem step147679 : Forces 14 118 14 [1,3,0,0,8,10,12,11,6,13,9,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step108422 : Forces 14 118 13 [1,3,0,0,8,10,12,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step147676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147677⟩, step147678⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147679⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108423 : Forces 14 118 13 [1,3,0,0,8,10,0,11,6,12,9,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step62494 : Forces 14 118 12 [1,3,0,0,8,10,0,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step108419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108420⟩, step108421⟩, True.intro⟩, True.intro⟩, step108422⟩, True.intro⟩, True.intro⟩, step108423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62495 : Forces 14 118 12 [1,3,0,0,8,10,0,0,6,11,9,5,2] [] Required := by
  refine priced 9999 [(593,p 0x5d324e610728f2c518828c2),(85,p 0x5d324e60e728d2c418820c2),(169,p 0x55324e60e728d24418820c2),(170,p 0x4d320e60e728d24418820c2),(169,p 0x2688e730b24318818c2),(424,p 0x2688e730b1c318818c2),(85,p 0x131ce71218c6)] ?_
  decide +kernel

theorem step32879 : Forces 14 118 11 [1,3,0,0,8,10,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step62490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62491⟩, step62492⟩, True.intro⟩, True.intro⟩, step62493⟩, step62494⟩, True.intro⟩, step62495⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62496 : Forces 14 118 12 [1,3,0,0,8,0,10,0,6,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step62497 : Forces 14 118 12 [1,3,11,0,8,0,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step108424 : Forces 14 118 13 [1,3,0,11,8,0,10,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step108425 : Forces 14 118 13 [1,3,12,11,8,0,10,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step147680 : Forces 14 118 14 [1,3,0,11,8,12,10,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step147681 : Forces 14 118 14 [1,3,13,11,8,12,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step147682 : Forces 14 118 14 [1,3,0,11,8,12,10,13,6,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step147683 : Forces 14 118 14 [1,3,0,11,8,12,10,0,6,13,9,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step108426 : Forces 14 118 13 [1,3,0,11,8,12,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step147680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147681⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147682⟩, True.intro⟩, step147683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147684 : Forces 14 118 14 [1,3,0,11,8,0,10,12,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step147685 : Forces 14 118 14 [1,3,13,11,8,0,10,12,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step176998 : Forces 14 118 16 [1,3,0,11,8,13,10,12,6,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step176999 : Forces 14 118 16 [1,3,15,11,8,13,10,12,6,0,9,5,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step177000 : Forces 14 118 16 [1,3,0,11,8,13,10,12,6,15,9,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step167016 : Forces 14 118 15 [1,3,0,11,8,13,10,12,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step176998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176999⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177000⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147686 : Forces 14 118 14 [1,3,0,11,8,13,10,12,6,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step167016
  decide +kernel

theorem step147687 : Forces 14 118 14 [1,3,0,11,8,0,10,12,6,13,9,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step108427 : Forces 14 118 13 [1,3,0,11,8,0,10,12,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step147684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147685⟩, True.intro⟩, True.intro⟩, step147686⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147687⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108428 : Forces 14 118 13 [1,3,0,11,8,0,10,0,6,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step62498 : Forces 14 118 12 [1,3,0,11,8,0,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step108424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108425⟩, True.intro⟩, True.intro⟩, step108426⟩, True.intro⟩, step108427⟩, True.intro⟩, step108428⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108429 : Forces 14 118 13 [1,3,0,0,8,11,10,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step108430 : Forces 14 118 13 [1,3,12,0,8,11,10,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step147688 : Forces 14 118 14 [1,3,0,12,8,11,10,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step147689 : Forces 14 118 14 [1,3,13,12,8,11,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step147690 : Forces 14 118 14 [1,3,0,12,8,11,10,13,6,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step147691 : Forces 14 118 14 [1,3,0,12,8,11,10,0,6,13,9,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step108431 : Forces 14 118 13 [1,3,0,12,8,11,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step147688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147689⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147690⟩, True.intro⟩, step147691⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147692 : Forces 14 118 14 [1,3,0,0,8,11,10,12,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step147693 : Forces 14 118 14 [1,3,13,0,8,11,10,12,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step147694 : Forces 14 118 14 [1,3,0,13,8,11,10,12,6,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step147695 : Forces 14 118 14 [1,3,0,0,8,11,10,12,6,13,9,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step108432 : Forces 14 118 13 [1,3,0,0,8,11,10,12,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step147692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147693⟩, step147694⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147695⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108433 : Forces 14 118 13 [1,3,0,0,8,11,10,0,6,12,9,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step62499 : Forces 14 118 12 [1,3,0,0,8,11,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step108429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108430⟩, step108431⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108432⟩, True.intro⟩, step108433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108434 : Forces 14 118 13 [1,3,0,0,8,0,10,11,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step108435 : Forces 14 118 13 [1,3,12,0,8,0,10,11,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step147696 : Forces 14 118 14 [1,3,0,12,8,0,10,11,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step147697 : Forces 14 118 14 [1,3,13,12,8,0,10,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step147698 : Forces 14 118 14 [1,3,0,12,8,13,10,11,6,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step147699 : Forces 14 118 14 [1,3,0,12,8,0,10,11,6,13,9,5,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step108436 : Forces 14 118 13 [1,3,0,12,8,0,10,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step147696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147697⟩, True.intro⟩, True.intro⟩, step147698⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147699⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147700 : Forces 14 118 14 [1,3,0,0,8,12,10,11,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step147701 : Forces 14 118 14 [1,3,13,0,8,12,10,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step147702 : Forces 14 118 14 [1,3,0,13,8,12,10,11,6,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step147703 : Forces 14 118 14 [1,3,0,0,8,12,10,11,6,13,9,5,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step108437 : Forces 14 118 13 [1,3,0,0,8,12,10,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step147700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147701⟩, step147702⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147703⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108438 : Forces 14 118 13 [1,3,0,0,8,0,10,11,6,12,9,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step62500 : Forces 14 118 12 [1,3,0,0,8,0,10,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step108434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108435⟩, step108436⟩, True.intro⟩, step108437⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62501 : Forces 14 118 12 [1,3,0,0,8,0,10,0,6,11,9,5,2] [] Required := by
  refine priced 10001 [(526,p 0x5ca41c990628f2c518828c2),(527,p 0x54941c88e628d2c418820c2),(526,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step32880 : Forces 14 118 11 [1,3,0,0,8,0,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step62496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62497⟩, step62498⟩, True.intro⟩, step62499⟩, True.intro⟩, step62500⟩, True.intro⟩, step62501⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32881 : Forces 14 118 11 [1,3,0,0,8,0,0,10,6,0,9,5,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step32882 : Forces 14 118 11 [1,3,0,0,8,0,0,0,6,10,9,5,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step17551 : Forces 14 118 10 [1,3,0,0,8,0,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step32876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32877⟩, step32878⟩, True.intro⟩, step32879⟩, step32880⟩, step32881⟩, True.intro⟩, step32882⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17552 : Forces 14 118 10 [1,3,0,0,0,8,0,0,6,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa49cc44f34518828c2),(2,p 0x1b6ca524aa641cc3cd24418820c2),(2,p 0x6ca5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step32883 : Forces 14 118 11 [1,3,9,0,0,8,0,0,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e62278c41852082902),(2,p 0xdb6529255320e61e68841842082102),(2,p 0x3652944d11ce61a2108)] ?_
  decide +kernel

theorem step32884 : Forces 14 118 11 [1,3,9,10,0,8,0,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(1667,p 0xdae52924d11ce61a2948),(1666,p 0xcaa52924d11ce61a2948)] ?_
  decide +kernel

theorem step62502 : Forces 14 118 12 [1,3,9,0,10,8,0,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839478c41852082902),(2,p 0x6db29492a990730739468841842082102),(2,p 0xd94a5134473982108)] ?_
  decide +kernel

theorem step62503 : Forces 14 118 12 [1,3,9,11,10,8,0,0,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c8),(2,p 0x36d94a4954c839839ca),(2,p 0x6ca5289a239cc)] ?_
  decide +kernel

theorem step167017 : Forces 14 118 15 [1,3,9,0,10,8,11,0,6,0,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step167018 : Forces 14 118 15 [1,3,9,14,10,8,11,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1b6cd524a948389418420a),(834,p 0x6d5294926420e)] ?_
  decide +kernel

theorem step177001 : Forces 14 118 16 [1,3,9,0,10,8,11,14,6,0,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step177002 : Forces 14 118 16 [1,3,9,15,10,8,11,14,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step182821 : Forces 14 118 17 [1,3,9,0,10,8,11,14,6,15,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182822 : Forces 14 118 17 [1,3,9,16,10,8,11,14,6,15,0,5,2] [] Required := by
  refine collision 2 5 7 10 35 ?_
  decide +kernel

theorem step182823 : Forces 14 118 17 [1,3,9,0,10,8,11,14,6,15,16,5,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step177003 : Forces 14 118 16 [1,3,9,0,10,8,11,14,6,15,0,5,2] [] Required := by
  refine splitGap ?_ step182821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182822⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177004 : Forces 14 118 16 [1,3,9,0,10,8,11,14,6,0,15,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step167019 : Forces 14 118 15 [1,3,9,0,10,8,11,14,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step177001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177003⟩, step177004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177005 : Forces 14 118 16 [1,3,9,0,10,8,11,0,6,14,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step177006 : Forces 14 118 16 [1,3,9,15,10,8,11,0,6,14,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4a9483894184a0a)] ?_
  decide +kernel

theorem step182824 : Forces 14 118 17 [1,3,9,0,10,8,11,15,6,14,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182825 : Forces 14 118 17 [1,3,9,16,10,8,11,15,6,14,0,5,2] [] Required := by
  refine collision 2 5 7 10 35 ?_
  decide +kernel

theorem step182826 : Forces 14 118 17 [1,3,9,0,10,8,11,15,6,14,16,5,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step177007 : Forces 14 118 16 [1,3,9,0,10,8,11,15,6,14,0,5,2] [] Required := by
  refine splitGap ?_ step182824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182825⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177008 : Forces 14 118 16 [1,3,9,0,10,8,11,0,6,14,15,5,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step167020 : Forces 14 118 15 [1,3,9,0,10,8,11,0,6,14,0,5,2] [] Required := by
  refine splitGap ?_ step177005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177006⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177007⟩, True.intro⟩, True.intro⟩, step177008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167021 : Forces 14 118 15 [1,3,9,0,10,8,11,0,6,0,14,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step147704 : Forces 14 118 14 [1,3,9,0,10,8,11,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step167017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167018⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167019⟩, True.intro⟩, step167020⟩, step167021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108439 : Forces 14 118 13 [1,3,9,0,10,8,11,0,6,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step147704
  decide +kernel

theorem step62504 : Forces 14 118 12 [1,3,9,0,10,8,11,0,6,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step108439
  decide +kernel

theorem step62505 : Forces 14 118 12 [1,3,9,0,10,8,0,11,6,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xb94a50739c2108)] ?_
  decide +kernel

theorem step62506 : Forces 14 118 12 [1,3,9,0,10,8,0,0,6,11,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ad644739c2108)] ?_
  decide +kernel

theorem step62507 : Forces 14 118 12 [1,3,9,0,10,8,0,0,6,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step32885 : Forces 14 118 11 [1,3,9,0,10,8,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step62503⟩, True.intro⟩, True.intro⟩, step62504⟩, step62505⟩, True.intro⟩, step62506⟩, step62507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62508 : Forces 14 118 12 [1,3,9,0,0,8,10,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step62509 : Forces 14 118 12 [1,3,9,11,0,8,10,0,6,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x36a94a49321071a2948)] ?_
  decide +kernel

theorem step167022 : Forces 14 118 15 [1,3,9,0,11,8,10,0,6,0,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step167023 : Forces 14 118 15 [1,3,9,14,11,8,10,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1b6cd524a948389418420a),(834,p 0x6d5294926420e)] ?_
  decide +kernel

theorem step177009 : Forces 14 118 16 [1,3,9,0,11,8,10,14,6,0,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step177010 : Forces 14 118 16 [1,3,9,15,11,8,10,14,6,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step182827 : Forces 14 118 17 [1,3,9,0,11,8,10,14,6,15,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182828 : Forces 14 118 17 [1,3,9,16,11,8,10,14,6,15,0,5,2] [] Required := by
  refine collision 3 6 7 10 35 ?_
  decide +kernel

theorem step182829 : Forces 14 118 17 [1,3,9,0,11,8,10,14,6,15,16,5,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step177011 : Forces 14 118 16 [1,3,9,0,11,8,10,14,6,15,0,5,2] [] Required := by
  refine splitGap ?_ step182827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182828⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177012 : Forces 14 118 16 [1,3,9,0,11,8,10,14,6,0,15,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step167024 : Forces 14 118 15 [1,3,9,0,11,8,10,14,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step177009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177010⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177011⟩, step177012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177013 : Forces 14 118 16 [1,3,9,0,11,8,10,0,6,14,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step182830 : Forces 14 118 17 [1,3,9,15,11,8,10,0,6,14,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step182831 : Forces 14 118 17 [1,3,9,15,11,8,10,16,6,14,0,5,2] [] Required := by
  refine collision 1 6 6 10 46 ?_
  decide +kernel

theorem step182832 : Forces 14 118 17 [1,3,9,15,11,8,10,0,6,14,16,5,2] [] Required := by
  refine collision 2 5 9 12 35 ?_
  decide +kernel

theorem step177014 : Forces 14 118 16 [1,3,9,15,11,8,10,0,6,14,0,5,2] [] Required := by
  refine splitGap ?_ step182830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182831⟩, True.intro⟩, True.intro⟩, step182832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182833 : Forces 14 118 17 [1,3,9,0,11,8,10,15,6,14,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182834 : Forces 14 118 17 [1,3,9,16,11,8,10,15,6,14,0,5,2] [] Required := by
  refine collision 3 6 7 10 35 ?_
  decide +kernel

theorem step182835 : Forces 14 118 17 [1,3,9,0,11,8,10,15,6,14,16,5,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step177015 : Forces 14 118 16 [1,3,9,0,11,8,10,15,6,14,0,5,2] [] Required := by
  refine splitGap ?_ step182833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182834⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177016 : Forces 14 118 16 [1,3,9,0,11,8,10,0,6,14,15,5,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step167025 : Forces 14 118 15 [1,3,9,0,11,8,10,0,6,14,0,5,2] [] Required := by
  refine splitGap ?_ step177013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177014⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177015⟩, True.intro⟩, True.intro⟩, step177016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167026 : Forces 14 118 15 [1,3,9,0,11,8,10,0,6,0,14,5,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step147705 : Forces 14 118 14 [1,3,9,0,11,8,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step167022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167023⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167024⟩, True.intro⟩, step167025⟩, step167026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108440 : Forces 14 118 13 [1,3,9,0,11,8,10,0,6,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step147705
  decide +kernel

theorem step62510 : Forces 14 118 12 [1,3,9,0,11,8,10,0,6,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step108440
  decide +kernel

theorem step62511 : Forces 14 118 12 [1,3,9,0,0,8,10,11,6,0,0,5,2] [] Required := by
  refine priced 10001 [(1667,p 0xdae529229481e58841842082102),(833,p 0x6d529491a2108),(833,p 0x5d529491a2108)] ?_
  decide +kernel

theorem step62512 : Forces 14 118 12 [1,3,9,0,0,8,10,0,6,11,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step62513 : Forces 14 118 12 [1,3,9,0,0,8,10,0,6,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step32886 : Forces 14 118 11 [1,3,9,0,0,8,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step62509⟩, step62510⟩, True.intro⟩, True.intro⟩, step62511⟩, True.intro⟩, step62512⟩, step62513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32887 : Forces 14 118 11 [1,3,9,0,0,8,0,10,6,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2e52941ce7162108)] ?_
  decide +kernel

theorem step32888 : Forces 14 118 11 [1,3,9,0,0,8,0,0,6,10,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5911ce7162108)] ?_
  decide +kernel

theorem step32889 : Forces 14 118 11 [1,3,9,0,0,8,0,0,6,0,10,5,2] [] Required := by
  refine priced 10000 [(1538,p 0x2e52924d11ce61a58841842082102),(770,p 0x2e52924d11ce61a2108),(769,p 0x2e52924cf1ce61a2108),(769,p 0x52944cf1ce61a2108)] ?_
  decide +kernel

theorem step17553 : Forces 14 118 10 [1,3,9,0,0,8,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step32883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32884⟩, step32885⟩, True.intro⟩, step32886⟩, step32887⟩, True.intro⟩, step32888⟩, step32889⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
