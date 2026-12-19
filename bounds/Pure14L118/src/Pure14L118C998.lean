import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22423 : Forces 14 118 10 [3,1,0,0,6,0,0,0,0,8,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa990628f34518828c2),(2,p 0x1b356a2aaa688e628d24418820c2),(2,p 0x356b269a278c62891c318818c2)] ?_
  decide +kernel

theorem step22424 : Forces 14 118 10 [3,1,9,0,6,0,0,0,0,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab51755344831468a41852082902),(2,p 0x2d6b2689e318c)] ?_
  decide +kernel

theorem step22425 : Forces 14 118 10 [3,1,0,9,6,0,0,0,0,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab51b55544831439882c518828c2)] ?_
  decide +kernel

theorem step42156 : Forces 14 118 11 [3,1,0,0,6,9,0,0,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step42157 : Forces 14 118 11 [3,1,10,0,6,9,0,0,0,8,0,5,2] [] Required := by
  refine priced 10002 [(455,p 0x6cd5a8daea92730839478c41862083102),(454,p 0x6cd5a8baa990730839468a41852082902),(2273,p 0xb5ac9a239ce)] ?_
  decide +kernel

theorem step42158 : Forces 14 118 11 [3,1,0,10,6,9,0,0,0,8,0,5,2] [] Required := by
  refine priced 9997 [(196,p 0x6cd5a8daea92730839439c834618828c2),(588,p 0x6cd5a8daea92730839439c834518828c2),(196,p 0x6cd5a8caa990730839439c834518828c2),(589,p 0x2d6b2239ce)] ?_
  decide +kernel

theorem step80565 : Forces 14 118 12 [3,1,0,0,6,9,10,0,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step80566 : Forces 14 118 12 [3,1,11,0,6,9,10,0,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step80567 : Forces 14 118 12 [3,1,0,11,6,9,10,0,0,8,0,5,2] [] Required := by
  refine priced 10003 [(769,p 0x1b356a36b948389418420a34518828c2),(257,p 0x1b356a2ea928388418420a2c518828c2)] ?_
  decide +kernel

theorem step128620 : Forces 14 118 13 [3,1,0,0,6,9,10,11,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step172602 : Forces 14 118 15 [3,1,12,0,6,9,10,11,0,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step172603 : Forces 14 118 15 [3,1,12,14,6,9,10,11,0,8,0,5,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step172604 : Forces 14 118 15 [3,1,12,0,6,9,10,11,14,8,0,5,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step172605 : Forces 14 118 15 [3,1,12,0,6,9,10,11,0,8,14,5,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step158563 : Forces 14 118 14 [3,1,12,0,6,9,10,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step172602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172603⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172604⟩, True.intro⟩, step172605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128621 : Forces 14 118 13 [3,1,12,0,6,9,10,11,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step158563
  decide +kernel

theorem step128622 : Forces 14 118 13 [3,1,0,12,6,9,10,11,0,8,0,5,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a8d96940a49c4a4c34518828c2),(370,p 0x1b356a2e52502c418820c2)] ?_
  decide +kernel

theorem step158564 : Forces 14 118 14 [3,1,0,0,6,9,10,11,12,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step184634 : Forces 14 118 17 [3,1,13,0,6,9,10,11,12,8,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184635 : Forces 14 118 17 [3,1,13,16,6,9,10,11,12,8,0,5,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step184636 : Forces 14 118 17 [3,1,13,0,6,9,10,11,12,8,16,5,2] [] Required := by
  refine collision 7 9 10 13 23 ?_
  decide +kernel

theorem step180275 : Forces 14 118 16 [3,1,13,0,6,9,10,11,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step184634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184635⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172606 : Forces 14 118 15 [3,1,13,0,6,9,10,11,12,8,0,5,2] [] Required := by
  refine advance 4 6 ?_ step180275
  decide +kernel

theorem step158565 : Forces 14 118 14 [3,1,13,0,6,9,10,11,12,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step172606
  decide +kernel

theorem step158566 : Forces 14 118 14 [3,1,0,13,6,9,10,11,12,8,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step158567 : Forces 14 118 14 [3,1,0,0,6,9,10,11,12,8,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step128623 : Forces 14 118 13 [3,1,0,0,6,9,10,11,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step158564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158565⟩, step158566⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128624 : Forces 14 118 13 [3,1,0,0,6,9,10,11,0,8,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step80568 : Forces 14 118 12 [3,1,0,0,6,9,10,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step128620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128621⟩, step128622⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128623⟩, True.intro⟩, step128624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80569 : Forces 14 118 12 [3,1,0,0,6,9,10,0,11,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step80570 : Forces 14 118 12 [3,1,0,0,6,9,10,0,0,8,11,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step42159 : Forces 14 118 11 [3,1,0,0,6,9,10,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step80565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80566⟩, step80567⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80568⟩, step80569⟩, True.intro⟩, step80570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80571 : Forces 14 118 12 [3,1,0,0,6,9,0,10,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step80572 : Forces 14 118 12 [3,1,11,0,6,9,0,10,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step80573 : Forces 14 118 12 [3,1,0,11,6,9,0,10,0,8,0,5,2] [] Required := by
  refine priced 10003 [(667,p 0x366ad46cd4a0a92730839441c834618830c2),(222,p 0x1b356a2e52504c839841ca2c518828c2)] ?_
  decide +kernel

theorem step128625 : Forces 14 118 13 [3,1,0,0,6,9,11,10,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step172607 : Forces 14 118 15 [3,1,12,0,6,9,11,10,0,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step172608 : Forces 14 118 15 [3,1,12,14,6,9,11,10,0,8,0,5,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step186340 : Forces 14 118 18 [3,1,12,0,6,9,11,10,14,8,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186341 : Forces 14 118 18 [3,1,12,17,6,9,11,10,14,8,0,5,2] [] Required := by
  refine collision 3 6 7 10 32 ?_
  decide +kernel

theorem step186342 : Forces 14 118 18 [3,1,12,0,6,9,11,10,14,8,17,5,2] [] Required := by
  refine collision 7 9 10 13 24 ?_
  decide +kernel

theorem step184637 : Forces 14 118 17 [3,1,12,0,6,9,11,10,14,8,0,5,2] [] Required := by
  refine splitGap ?_ step186340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186341⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180276 : Forces 14 118 16 [3,1,12,0,6,9,11,10,14,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step184637
  decide +kernel

theorem step172609 : Forces 14 118 15 [3,1,12,0,6,9,11,10,14,8,0,5,2] [] Required := by
  refine advance 4 6 ?_ step180276
  decide +kernel

theorem step172610 : Forces 14 118 15 [3,1,12,0,6,9,11,10,0,8,14,5,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step158568 : Forces 14 118 14 [3,1,12,0,6,9,11,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step172607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172608⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172609⟩, True.intro⟩, step172610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128626 : Forces 14 118 13 [3,1,12,0,6,9,11,10,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step158568
  decide +kernel

theorem step128627 : Forces 14 118 13 [3,1,0,12,6,9,11,10,0,8,0,5,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a8d96940a49c4a4c34518828c2),(370,p 0x1b356a2e52502c418820c2)] ?_
  decide +kernel

theorem step128628 : Forces 14 118 13 [3,1,0,0,6,9,11,10,12,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step128629 : Forces 14 118 13 [3,1,0,0,6,9,11,10,0,8,12,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step80574 : Forces 14 118 12 [3,1,0,0,6,9,11,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step128625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128626⟩, step128627⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128628⟩, True.intro⟩, step128629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80575 : Forces 14 118 12 [3,1,0,0,6,9,0,10,11,8,0,5,2] [] Required := by
  refine priced 80 [(2,p 0x366ad435691ab41528e612728f34618830c2),(3,p 0x366ad4356918b41528e612728f34618830c2),(1,p 0x366ad4356918b41524e612728f34618828c2),(3,p 0x6cb5a888e73091c318818c2)] ?_
  decide +kernel

theorem step80576 : Forces 14 118 12 [3,1,0,0,6,9,0,10,0,8,11,5,2] [] Required := by
  refine priced 9999 [(172,p 0xd9a941524e612729134618830c2),(345,p 0xd96941324e610728f34618828c2),(690,p 0xa9294111ce60e728d1c318818c2),(690,p 0x5494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step42160 : Forces 14 118 11 [3,1,0,0,6,9,0,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step80571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80572⟩, step80573⟩, True.intro⟩, True.intro⟩, step80574⟩, True.intro⟩, step80575⟩, True.intro⟩, step80576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80577 : Forces 14 118 12 [3,1,0,0,6,9,0,0,10,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step80578 : Forces 14 118 12 [3,1,11,0,6,9,0,0,10,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step80579 : Forces 14 118 12 [3,1,0,11,6,9,0,0,10,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step128630 : Forces 14 118 13 [3,1,0,0,6,9,11,0,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step128631 : Forces 14 118 13 [3,1,12,0,6,9,11,0,10,8,0,5,2] [] Required := by
  refine priced 10002 [(811,p 0x1b356a1ab497290712830941478c41862082902),(270,p 0xd96b5084202108),(811,p 0xb5ac4210)] ?_
  decide +kernel

theorem step128632 : Forces 14 118 13 [3,1,0,12,6,9,11,0,10,8,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step128633 : Forces 14 118 13 [3,1,0,0,6,9,11,12,10,8,0,5,2] [] Required := by
  refine priced 10003 [(755,p 0x366ad435691ab40f34618830c2),(188,p 0xd96b5091c318818c2),(189,p 0x2d6b0e18c4)] ?_
  decide +kernel

theorem step128634 : Forces 14 118 13 [3,1,0,0,6,9,11,0,10,8,12,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step80580 : Forces 14 118 12 [3,1,0,0,6,9,11,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step128630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128631⟩, step128632⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128633⟩, True.intro⟩, True.intro⟩, step128634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80581 : Forces 14 118 12 [3,1,0,0,6,9,0,11,10,8,0,5,2] [] Required := by
  refine priced 80 [(2,p 0x366ad435691ab41528e612728f34618830c2),(3,p 0x366ad4356918b41528e612728f34618830c2),(1,p 0x366ad4356918b41524e612728f34618828c2),(3,p 0x6cb5a888e73091c318818c2)] ?_
  decide +kernel

theorem step80582 : Forces 14 118 12 [3,1,0,0,6,9,0,0,10,8,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step42161 : Forces 14 118 11 [3,1,0,0,6,9,0,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step80577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80578⟩, step80579⟩, True.intro⟩, True.intro⟩, step80580⟩, step80581⟩, True.intro⟩, True.intro⟩, step80582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42162 : Forces 14 118 11 [3,1,0,0,6,9,0,0,0,8,10,5,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step22426 : Forces 14 118 10 [3,1,0,0,6,9,0,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step42156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42157⟩, step42158⟩, True.intro⟩, True.intro⟩, step42159⟩, step42160⟩, step42161⟩, True.intro⟩, step42162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42163 : Forces 14 118 11 [3,1,0,0,6,0,9,0,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step42164 : Forces 14 118 11 [3,1,10,0,6,0,9,0,0,8,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a8daa520e44831478a41852082902),(527,p 0x6cd5a8baa520e44831468a41852082902),(1579,p 0x5ad64c8420318c),(526,p 0x318c)] ?_
  decide +kernel

theorem step42165 : Forces 14 118 11 [3,1,0,10,6,0,9,0,0,8,0,5,2] [] Required := by
  refine priced 10003 [(769,p 0x6cd5a8dae520e4c8314398834518828c2),(257,p 0x6cd5a8baa4a0e44831439882c518828c2),(256,p 0x16b588420318c)] ?_
  decide +kernel

theorem step80583 : Forces 14 118 12 [3,1,0,0,6,10,9,0,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step80584 : Forces 14 118 12 [3,1,11,0,6,10,9,0,0,8,0,5,2] [] Required := by
  refine priced 9997 [(476,p 0x366ad46d7290712830841478c41862082902),(476,p 0x366ad45d5250710830841468a41852082902),(1905,p 0x2d6b264210)] ?_
  decide +kernel

theorem step80585 : Forces 14 118 12 [3,1,0,11,6,10,9,0,0,8,0,5,2] [] Required := by
  refine priced 10003 [(769,p 0x1b356a36b948389418420a34518828c2),(257,p 0x1b356a2ea928388418420a2c518828c2)] ?_
  decide +kernel

theorem step128635 : Forces 14 118 13 [3,1,0,0,6,10,9,11,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step128636 : Forces 14 118 13 [3,1,12,0,6,10,9,11,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step128637 : Forces 14 118 13 [3,1,0,12,6,10,9,11,0,8,0,5,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a8d96940a49c4a4c34518828c2),(370,p 0x1b356a2e52502c418820c2)] ?_
  decide +kernel

theorem step128638 : Forces 14 118 13 [3,1,0,0,6,10,9,11,12,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step128639 : Forces 14 118 13 [3,1,0,0,6,10,9,11,0,8,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step80586 : Forces 14 118 12 [3,1,0,0,6,10,9,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step128635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128636⟩, step128637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128638⟩, True.intro⟩, step128639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80587 : Forces 14 118 12 [3,1,0,0,6,10,9,0,11,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step80588 : Forces 14 118 12 [3,1,0,0,6,10,9,0,0,8,11,5,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step42166 : Forces 14 118 11 [3,1,0,0,6,10,9,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step80583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80584⟩, step80585⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80586⟩, step80587⟩, True.intro⟩, step80588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80589 : Forces 14 118 12 [3,1,0,0,6,0,9,10,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step80590 : Forces 14 118 12 [3,1,11,0,6,0,9,10,0,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad464a4a0524e44831468a41852082902),(1,p 0x16b5894a4318c),(1,p 0x318c)] ?_
  decide +kernel

theorem step80591 : Forces 14 118 12 [3,1,0,11,6,0,9,10,0,8,0,5,2] [] Required := by
  refine priced 10003 [(769,p 0x366ad46cb4a0524e4c8314398834518828c2),(257,p 0x366ad45ca4a04a4e44831439882c518828c2),(256,p 0xb5ac318c)] ?_
  decide +kernel

theorem step128640 : Forces 14 118 13 [3,1,0,0,6,11,9,10,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step172611 : Forces 14 118 15 [3,1,12,0,6,11,9,10,0,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step172612 : Forces 14 118 15 [3,1,12,14,6,11,9,10,0,8,0,5,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step180277 : Forces 14 118 16 [3,1,12,0,6,11,9,10,14,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180278 : Forces 14 118 16 [3,1,12,15,6,11,9,10,14,8,0,5,2] [] Required := by
  refine collision 3 6 7 10 32 ?_
  decide +kernel

theorem step180279 : Forces 14 118 16 [3,1,12,0,6,11,9,10,14,8,15,5,2] [] Required := by
  refine collision 8 10 10 13 22 ?_
  decide +kernel

theorem step172613 : Forces 14 118 15 [3,1,12,0,6,11,9,10,14,8,0,5,2] [] Required := by
  refine splitGap ?_ step180277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172614 : Forces 14 118 15 [3,1,12,0,6,11,9,10,0,8,14,5,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step158569 : Forces 14 118 14 [3,1,12,0,6,11,9,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step172611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172612⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172613⟩, True.intro⟩, step172614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128641 : Forces 14 118 13 [3,1,12,0,6,11,9,10,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step158569
  decide +kernel

theorem step128642 : Forces 14 118 13 [3,1,0,12,6,11,9,10,0,8,0,5,2] [] Required := by
  refine priced 49 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(1,p 0x366ad454a4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step128643 : Forces 14 118 13 [3,1,0,0,6,11,9,10,12,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step128644 : Forces 14 118 13 [3,1,0,0,6,11,9,10,0,8,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step80592 : Forces 14 118 12 [3,1,0,0,6,11,9,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step128640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128641⟩, step128642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128643⟩, True.intro⟩, step128644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80593 : Forces 14 118 12 [3,1,0,0,6,0,9,10,11,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step80594 : Forces 14 118 12 [3,1,0,0,6,0,9,10,0,8,11,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step42167 : Forces 14 118 11 [3,1,0,0,6,0,9,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step80589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80590⟩, step80591⟩, True.intro⟩, step80592⟩, True.intro⟩, True.intro⟩, step80593⟩, True.intro⟩, step80594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42168 : Forces 14 118 11 [3,1,0,0,6,0,9,0,10,8,0,5,2] [] Required := by
  refine priced 9999 [(106,p 0x6cd5a86ad25ca41c992628f2c518828c2),(639,p 0x6cd5a86ad254a41c990628f2c518828c2),(212,p 0x6cd5a86ad254a41c990628d2c518828c2),(320,p 0x365ad44c841c78e628b1c318818c2),(212,p 0x421018c60e18c4)] ?_
  decide +kernel

theorem step42169 : Forces 14 118 11 [3,1,0,0,6,0,9,0,0,8,10,5,2] [] Required := by
  refine priced 10000 [(588,p 0x1b5ca41c890628f2c518828c2),(196,p 0x1754941c890628d2c518828c2),(981,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step22427 : Forces 14 118 10 [3,1,0,0,6,0,9,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step42163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42164⟩, step42165⟩, True.intro⟩, step42166⟩, True.intro⟩, step42167⟩, step42168⟩, True.intro⟩, step42169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42170 : Forces 14 118 11 [3,1,0,0,6,0,0,9,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step42171 : Forces 14 118 11 [3,1,10,0,6,0,0,9,0,8,0,5,2] [] Required := by
  refine priced 10005 [(132,p 0x6cd5a8d9a941554931478c41862083102),(175,p 0x6cd5a8d9694154c831468a41852082902),(88,p 0x6cd5a8b9494154c831468a41852082902),(658,p 0x6cd5a8b94941344831468a41852082902),(1447,p 0x5ad625291e318c)] ?_
  decide +kernel

theorem step42172 : Forces 14 118 11 [3,1,0,10,6,0,0,9,0,8,0,5,2] [] Required := by
  refine priced 10003 [(78,p 0x6cd5a8d9694154c8314418834618830c2),(155,p 0x6cd5a8d9694154c8314418834518828c2),(542,p 0x6cd5a8d9694154c8314398834518828c2),(155,p 0x6cd5a8b94941544831439882c518828c2),(78,p 0x6cd5a8a94941344831439882c518828c2)] ?_
  decide +kernel

theorem step80595 : Forces 14 118 12 [3,1,0,0,6,10,0,9,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step80596 : Forces 14 118 12 [3,1,11,0,6,10,0,9,0,8,0,5,2] [] Required := by
  refine priced 10002 [(455,p 0x366ad46cb4a0a92730839478c41862083102),(454,p 0x366ad45ca4a0990730839468a41852082902),(2273,p 0x16b5894a439ce)] ?_
  decide +kernel

theorem step80597 : Forces 14 118 12 [3,1,0,11,6,10,0,9,0,8,0,5,2] [] Required := by
  refine priced 10003 [(667,p 0x366ad46cd4a0a92730839441c834618830c2),(222,p 0x1b356a2e52504c839841ca2c518828c2)] ?_
  decide +kernel

theorem step128645 : Forces 14 118 13 [3,1,0,0,6,10,11,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step128646 : Forces 14 118 13 [3,1,12,0,6,10,11,9,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step128647 : Forces 14 118 13 [3,1,0,12,6,10,11,9,0,8,0,5,2] [] Required := by
  refine priced 10003 [(769,p 0x6cd5a8d96940a49c4a4c34518828c2),(257,p 0x366ad45ca4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step128648 : Forces 14 118 13 [3,1,0,0,6,10,11,9,12,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step128649 : Forces 14 118 13 [3,1,0,0,6,10,11,9,0,8,12,5,2] [] Required := by
  refine collision 4 7 9 13 27 ?_
  decide +kernel

theorem step80598 : Forces 14 118 12 [3,1,0,0,6,10,11,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step128645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128646⟩, step128647⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128648⟩, True.intro⟩, step128649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80599 : Forces 14 118 12 [3,1,0,0,6,10,0,9,11,8,0,5,2] [] Required := by
  refine priced 80 [(2,p 0x366ad435691ab41528e612728f34618830c2),(3,p 0x366ad4356918b41528e612728f34618830c2),(1,p 0x366ad4356918b41524e612728f34618828c2),(3,p 0x6cb5a888e73091c318818c2)] ?_
  decide +kernel

theorem step80600 : Forces 14 118 12 [3,1,0,0,6,10,0,9,0,8,11,5,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step42173 : Forces 14 118 11 [3,1,0,0,6,10,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step80595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80596⟩, step80597⟩, True.intro⟩, True.intro⟩, step80598⟩, True.intro⟩, step80599⟩, True.intro⟩, step80600⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80601 : Forces 14 118 12 [3,1,0,0,6,0,10,9,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step80602 : Forces 14 118 12 [3,1,11,0,6,0,10,9,0,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad464a4a0524e44831468a41852082902),(1,p 0x16b5894a4318c),(1,p 0x318c)] ?_
  decide +kernel

theorem step80603 : Forces 14 118 12 [3,1,0,11,6,0,10,9,0,8,0,5,2] [] Required := by
  refine priced 10003 [(769,p 0x366ad46cb4a0524e4c8314398834518828c2),(257,p 0x366ad45ca4a04a4e44831439882c518828c2),(256,p 0xb5ac318c)] ?_
  decide +kernel

theorem step128650 : Forces 14 118 13 [3,1,0,0,6,11,10,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step172615 : Forces 14 118 15 [3,1,12,0,6,11,10,9,0,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step172616 : Forces 14 118 15 [3,1,12,14,6,11,10,9,0,8,0,5,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step180280 : Forces 14 118 16 [3,1,12,0,6,11,10,9,14,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180281 : Forces 14 118 16 [3,1,12,15,6,11,10,9,14,8,0,5,2] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step180282 : Forces 14 118 16 [3,1,12,0,6,11,10,9,14,8,15,5,2] [] Required := by
  refine collision 8 10 10 13 22 ?_
  decide +kernel

theorem step172617 : Forces 14 118 15 [3,1,12,0,6,11,10,9,14,8,0,5,2] [] Required := by
  refine splitGap ?_ step180280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172618 : Forces 14 118 15 [3,1,12,0,6,11,10,9,0,8,14,5,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step158570 : Forces 14 118 14 [3,1,12,0,6,11,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step172615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172617⟩, True.intro⟩, step172618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128651 : Forces 14 118 13 [3,1,12,0,6,11,10,9,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step158570
  decide +kernel

theorem step128652 : Forces 14 118 13 [3,1,0,12,6,11,10,9,0,8,0,5,2] [] Required := by
  refine priced 49 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(1,p 0x366ad454a4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step128653 : Forces 14 118 13 [3,1,0,0,6,11,10,9,12,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step128654 : Forces 14 118 13 [3,1,0,0,6,11,10,9,0,8,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step80604 : Forces 14 118 12 [3,1,0,0,6,11,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step128650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128651⟩, step128652⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128653⟩, True.intro⟩, step128654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80605 : Forces 14 118 12 [3,1,0,0,6,0,10,9,11,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step80606 : Forces 14 118 12 [3,1,0,0,6,0,10,9,0,8,11,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step42174 : Forces 14 118 11 [3,1,0,0,6,0,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step80601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80602⟩, step80603⟩, True.intro⟩, step80604⟩, True.intro⟩, True.intro⟩, step80605⟩, True.intro⟩, step80606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42175 : Forces 14 118 11 [3,1,0,0,6,0,0,9,10,8,0,5,2] [] Required := by
  refine priced 42 [(1,p 0x6cd5a86ad235682aa92628f34618830c2),(1,p 0x6cd5a86ad22d682a992628f34518828c2),(1,p 0x6cd5a86ad22d682a992628d2c518828c2),(1,p 0x6cd5a86ad22d682a990628d2c518828c2)] ?_
  decide +kernel

theorem step42176 : Forces 14 118 11 [3,1,0,0,6,0,0,9,0,8,10,5,2] [] Required := by
  refine priced 9999 [(648,p 0x1b2d282a890628f2c518828c2),(185,p 0x1929282688e628d2c518828c2),(93,p 0x1525282288e628d24418820c2),(648,p 0x1525282278e628b1c318818c2)] ?_
  decide +kernel

theorem step22428 : Forces 14 118 10 [3,1,0,0,6,0,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step42170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42171⟩, step42172⟩, True.intro⟩, step42173⟩, step42174⟩, True.intro⟩, step42175⟩, True.intro⟩, step42176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22429 : Forces 14 118 10 [3,1,0,0,6,0,0,0,9,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4aaa990628d2c518828c2)] ?_
  decide +kernel

theorem step22430 : Forces 14 118 10 [3,1,0,0,6,0,0,0,0,8,9,5,2] [] Required := by
  refine priced 10000 [(500,p 0x36baa990628f34518828c2),(167,p 0x36aa6890628f2c518828c2),(166,p 0x32aa688e628d2c518828c2),(667,p 0x2a9a278e628b1c318818c2)] ?_
  decide +kernel

theorem step12129 : Forces 14 118 9 [3,1,0,0,6,0,0,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step22423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22424⟩, step22425⟩, True.intro⟩, step22426⟩, step22427⟩, step22428⟩, step22429⟩, True.intro⟩, step22430⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
