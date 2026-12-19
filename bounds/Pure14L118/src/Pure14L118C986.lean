import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22318 : Forces 14 118 10 [3,1,0,0,7,0,0,0,0,5,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa990628f34518828c2),(2,p 0x1b356a2aaa688e628d24418820c2),(2,p 0x356b269a278c62891c318818c2)] ?_
  decide +kernel

theorem step22319 : Forces 14 118 10 [3,1,9,0,7,0,0,0,0,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab51755344831468a41852082902),(2,p 0x2d6b2689e318c)] ?_
  decide +kernel

theorem step22320 : Forces 14 118 10 [3,1,0,9,7,0,0,0,0,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab51b55544831439882c518828c2)] ?_
  decide +kernel

theorem step41820 : Forces 14 118 11 [3,1,0,0,7,9,0,0,0,5,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step41821 : Forces 14 118 11 [3,1,10,0,7,9,0,0,0,5,0,6,2] [] Required := by
  refine priced 10002 [(455,p 0x6cd5a8daea92730839478c41862083102),(454,p 0x6cd5a8baa990730839468a41852082902),(2273,p 0xb5ac9a239ce)] ?_
  decide +kernel

theorem step41822 : Forces 14 118 11 [3,1,0,10,7,9,0,0,0,5,0,6,2] [] Required := by
  refine priced 10000 [(270,p 0x6cd5a8daea92730839439c834518828c2),(541,p 0x6cd5a8daaa90730839439c834518828c2),(270,p 0x6cd5a8daa990730839439c82c418820c2),(270,p 0x2239ce)] ?_
  decide +kernel

theorem step80012 : Forces 14 118 12 [3,1,0,0,7,9,10,0,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step80013 : Forces 14 118 12 [3,1,11,0,7,9,10,0,0,5,0,6,2] [] Required := by
  refine priced 9997 [(476,p 0x366ad46d7290712830841478c41862082902),(476,p 0x366ad45d5250710830841468a41852082902),(1905,p 0x2d6b264210)] ?_
  decide +kernel

theorem step80014 : Forces 14 118 12 [3,1,0,11,7,9,10,0,0,5,0,6,2] [] Required := by
  refine priced 17 [(1,p 0x1b356a36a948388418420a34518828c2),(1,p 0x1b356a32a948388418420a2c418820c2)] ?_
  decide +kernel

theorem step128059 : Forces 14 118 13 [3,1,0,0,7,9,10,11,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step128060 : Forces 14 118 13 [3,1,12,0,7,9,10,11,0,5,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step128061 : Forces 14 118 13 [3,1,0,12,7,9,10,11,0,5,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step128062 : Forces 14 118 13 [3,1,0,0,7,9,10,11,12,5,0,6,2] [] Required := by
  refine priced 4999 [(345,p 0x366ad4356916b40f34518828c2),(172,p 0x1b356a1ab48d2c418820c2)] ?_
  decide +kernel

theorem step128063 : Forces 14 118 13 [3,1,0,0,7,9,10,11,0,5,12,6,2] [] Required := by
  refine priced 3 [(1,p 0xa92940b1c318818c2)] ?_
  decide +kernel

theorem step80015 : Forces 14 118 12 [3,1,0,0,7,9,10,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step128059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128060⟩, step128061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128062⟩, True.intro⟩, step128063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80016 : Forces 14 118 12 [3,1,0,0,7,9,10,0,11,5,0,6,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step80017 : Forces 14 118 12 [3,1,0,0,7,9,10,0,0,5,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step41823 : Forces 14 118 11 [3,1,0,0,7,9,10,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step80012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80013⟩, step80014⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80015⟩, step80016⟩, True.intro⟩, step80017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80018 : Forces 14 118 12 [3,1,0,0,7,9,0,10,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step80019 : Forces 14 118 12 [3,1,11,0,7,9,0,10,0,5,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x366ad46cb4a0a92730839478c41862082902),(1,p 0x366ad45ca4a0990730839468a41852082102),(3,p 0x16b5894a439ce)] ?_
  decide +kernel

theorem step80020 : Forces 14 118 12 [3,1,0,11,7,9,0,10,0,5,0,6,2] [] Required := by
  refine priced 10003 [(667,p 0x366ad46cd4a0a92730839441c834618830c2),(222,p 0x1b356a2e52504c839841ca2c518828c2)] ?_
  decide +kernel

theorem step128064 : Forces 14 118 13 [3,1,0,0,7,9,11,10,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step128065 : Forces 14 118 13 [3,1,12,0,7,9,11,10,0,5,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step128066 : Forces 14 118 13 [3,1,0,12,7,9,11,10,0,5,0,6,2] [] Required := by
  refine priced 42 [(2,p 0xd9ab51b352814938a4984a4a3c618830c2),(2,p 0x1b356a2a525024418820c2),(1,p 0x1b356a2a525024318818c2)] ?_
  decide +kernel

theorem step128067 : Forces 14 118 13 [3,1,0,0,7,9,11,10,12,5,0,6,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step128068 : Forces 14 118 13 [3,1,0,0,7,9,11,10,0,5,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step80021 : Forces 14 118 12 [3,1,0,0,7,9,11,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step128064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128065⟩, step128066⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128067⟩, True.intro⟩, step128068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80022 : Forces 14 118 12 [3,1,0,0,7,9,0,10,11,5,0,6,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step80023 : Forces 14 118 12 [3,1,0,0,7,9,0,10,0,5,11,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step41824 : Forces 14 118 11 [3,1,0,0,7,9,0,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step80018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80019⟩, step80020⟩, True.intro⟩, True.intro⟩, step80021⟩, True.intro⟩, step80022⟩, True.intro⟩, step80023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41825 : Forces 14 118 11 [3,1,0,0,7,9,0,0,10,5,0,6,2] [] Required := by
  refine priced 10001 [(661,p 0x6cd5a86ad265528e612728f34618830c2),(83,p 0x6cd5a86ad25d524e610728f34518828c2),(82,p 0x6cd5a85ad24d11ce60e728b1c318818c2),(331,p 0x1b2d6a2278e73091c318818c2)] ?_
  decide +kernel

theorem step41826 : Forces 14 118 11 [3,1,0,0,7,9,0,0,0,5,10,6,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step22321 : Forces 14 118 10 [3,1,0,0,7,9,0,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step41820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41821⟩, step41822⟩, True.intro⟩, True.intro⟩, step41823⟩, step41824⟩, step41825⟩, True.intro⟩, step41826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41827 : Forces 14 118 11 [3,1,0,0,7,0,9,0,0,5,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step41828 : Forces 14 118 11 [3,1,10,0,7,0,9,0,0,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8baa520e44831468a41852082902),(1,p 0x5ad64c8420318c),(1,p 0x16b5894a4318c)] ?_
  decide +kernel

theorem step41829 : Forces 14 118 11 [3,1,0,10,7,0,9,0,0,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8daa520e44831439882c518828c2)] ?_
  decide +kernel

theorem step80024 : Forces 14 118 12 [3,1,0,0,7,10,9,0,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step80025 : Forces 14 118 12 [3,1,11,0,7,10,9,0,0,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x366ad46d5290710830841468a41852082902),(1,p 0x4210)] ?_
  decide +kernel

theorem step80026 : Forces 14 118 12 [3,1,0,11,7,10,9,0,0,5,0,6,2] [] Required := by
  refine priced 17 [(1,p 0x1b356a36a948388418420a34518828c2),(1,p 0x1b356a32a948388418420a2c418820c2)] ?_
  decide +kernel

theorem step128069 : Forces 14 118 13 [3,1,0,0,7,10,9,11,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step172499 : Forces 14 118 15 [3,1,12,0,7,10,9,11,0,5,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step172500 : Forces 14 118 15 [3,1,12,14,7,10,9,11,0,5,0,6,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step172501 : Forces 14 118 15 [3,1,12,0,7,10,9,11,14,5,0,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step172502 : Forces 14 118 15 [3,1,12,0,7,10,9,11,0,5,14,6,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step158307 : Forces 14 118 14 [3,1,12,0,7,10,9,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step172499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172500⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172501⟩, True.intro⟩, step172502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128070 : Forces 14 118 13 [3,1,12,0,7,10,9,11,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step158307
  decide +kernel

theorem step128071 : Forces 14 118 13 [3,1,0,12,7,10,9,11,0,5,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step128072 : Forces 14 118 13 [3,1,0,0,7,10,9,11,12,5,0,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step128073 : Forces 14 118 13 [3,1,0,0,7,10,9,11,0,5,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step80027 : Forces 14 118 12 [3,1,0,0,7,10,9,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step128069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128070⟩, step128071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128072⟩, True.intro⟩, step128073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80028 : Forces 14 118 12 [3,1,0,0,7,10,9,0,11,5,0,6,2] [] Required := by
  refine priced 10001 [(382,p 0x366ad435692e520e290612828f34618828c2),(446,p 0x366ad435692e520e250610828f34518828c2),(255,p 0x6cd5a8990838b1c318818c2),(191,p 0xb5ac42101c318818c2)] ?_
  decide +kernel

theorem step80029 : Forces 14 118 12 [3,1,0,0,7,10,9,0,0,5,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step41830 : Forces 14 118 11 [3,1,0,0,7,10,9,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step80024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80025⟩, step80026⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80027⟩, step80028⟩, True.intro⟩, step80029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80030 : Forces 14 118 12 [3,1,0,0,7,0,9,10,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step80031 : Forces 14 118 12 [3,1,11,0,7,0,9,10,0,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x366ad464a4a0524e44831468a41852082902),(1,p 0x16b5894a4318c),(1,p 0x318c)] ?_
  decide +kernel

theorem step80032 : Forces 14 118 12 [3,1,0,11,7,0,9,10,0,5,0,6,2] [] Required := by
  refine priced 10001 [(556,p 0x366ad46cb4a0524e4c8314398834518828c2),(555,p 0x366ad45ca4a0524e44831439882c518820c2)] ?_
  decide +kernel

theorem step128074 : Forces 14 118 13 [3,1,0,0,7,11,9,10,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step172503 : Forces 14 118 15 [3,1,12,0,7,11,9,10,0,5,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step172504 : Forces 14 118 15 [3,1,12,14,7,11,9,10,0,5,0,6,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step172505 : Forces 14 118 15 [3,1,12,0,7,11,9,10,14,5,0,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step172506 : Forces 14 118 15 [3,1,12,0,7,11,9,10,0,5,14,6,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step158308 : Forces 14 118 14 [3,1,12,0,7,11,9,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step172503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172504⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172505⟩, True.intro⟩, step172506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128075 : Forces 14 118 13 [3,1,12,0,7,11,9,10,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step158308
  decide +kernel

theorem step128076 : Forces 14 118 13 [3,1,0,12,7,11,9,10,0,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step128077 : Forces 14 118 13 [3,1,0,0,7,11,9,10,12,5,0,6,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step128078 : Forces 14 118 13 [3,1,0,0,7,11,9,10,0,5,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step80033 : Forces 14 118 12 [3,1,0,0,7,11,9,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step128074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128075⟩, step128076⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128077⟩, True.intro⟩, step128078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80034 : Forces 14 118 12 [3,1,0,0,7,0,9,10,11,5,0,6,2] [] Required := by
  refine priced 10000 [(370,p 0x1b356a1ab48b5a0a92628f2c518828c2),(371,p 0x1b356a1ab48b5a0990628d2c518828c2),(370,p 0xd9ab50b5a4990628d2c518820c2)] ?_
  decide +kernel

theorem step80035 : Forces 14 118 12 [3,1,0,0,7,0,9,10,0,5,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step41831 : Forces 14 118 11 [3,1,0,0,7,0,9,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step80030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80031⟩, step80032⟩, True.intro⟩, step80033⟩, True.intro⟩, True.intro⟩, step80034⟩, True.intro⟩, step80035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41832 : Forces 14 118 11 [3,1,0,0,7,0,9,0,10,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c990628d2c518828c2)] ?_
  decide +kernel

theorem step41833 : Forces 14 118 11 [3,1,0,0,7,0,9,0,0,5,10,6,2] [] Required := by
  refine priced 10000 [(588,p 0x1b5ca41c890628f2c518828c2),(196,p 0x1754941c890628d2c518828c2),(981,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step22322 : Forces 14 118 10 [3,1,0,0,7,0,9,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step41827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41828⟩, step41829⟩, True.intro⟩, step41830⟩, True.intro⟩, step41831⟩, step41832⟩, True.intro⟩, step41833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41834 : Forces 14 118 11 [3,1,0,0,7,0,0,9,0,5,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step41835 : Forces 14 118 11 [3,1,10,0,7,0,0,9,0,5,0,6,2] [] Required := by
  refine priced 10000 [(435,p 0x6cd5a8d9694154c831468a41852082902),(435,p 0x6cd5a8b94941544831468a41852082902),(217,p 0x6cd5a8a94941344731468841842082102),(217,p 0x366ad454a4a09a2398a2c420c2104),(1087,p 0x318c)] ?_
  decide +kernel

theorem step41836 : Forces 14 118 11 [3,1,0,10,7,0,0,9,0,5,0,6,2] [] Required := by
  refine priced 10003 [(78,p 0x6cd5a8d9694154c8314418834618830c2),(155,p 0x6cd5a8d9694154c8314418834518828c2),(542,p 0x6cd5a8d9694154c8314398834518828c2),(155,p 0x6cd5a8b94941544831439882c518828c2),(78,p 0x6cd5a8a94941344831439882c518828c2)] ?_
  decide +kernel

theorem step80036 : Forces 14 118 12 [3,1,0,0,7,10,0,9,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step80037 : Forces 14 118 12 [3,1,11,0,7,10,0,9,0,5,0,6,2] [] Required := by
  refine priced 10000 [(556,p 0x366ad46cb4a0a90730839468a41852082902),(555,p 0x366ad464a4a0a90730839468a41852082902),(1111,p 0x39ce)] ?_
  decide +kernel

theorem step80038 : Forces 14 118 12 [3,1,0,11,7,10,0,9,0,5,0,6,2] [] Required := by
  refine priced 10003 [(667,p 0x366ad46cd4a0a92730839441c834618830c2),(222,p 0x1b356a2e52504c839841ca2c518828c2)] ?_
  decide +kernel

theorem step128079 : Forces 14 118 13 [3,1,0,0,7,10,11,9,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step172507 : Forces 14 118 15 [3,1,12,0,7,10,11,9,0,5,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step172508 : Forces 14 118 15 [3,1,12,14,7,10,11,9,0,5,0,6,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step172509 : Forces 14 118 15 [3,1,12,0,7,10,11,9,14,5,0,6,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step172510 : Forces 14 118 15 [3,1,12,0,7,10,11,9,0,5,14,6,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step158309 : Forces 14 118 14 [3,1,12,0,7,10,11,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step172507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172508⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172509⟩, True.intro⟩, step172510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128080 : Forces 14 118 13 [3,1,12,0,7,10,11,9,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step158309
  decide +kernel

theorem step128081 : Forces 14 118 13 [3,1,0,12,7,10,11,9,0,5,0,6,2] [] Required := by
  refine priced 42 [(2,p 0xd9ab51b352814938a4984a4a3c618830c2),(2,p 0x1b356a2a525024418820c2),(1,p 0x1b356a2a525024318818c2)] ?_
  decide +kernel

theorem step128082 : Forces 14 118 13 [3,1,0,0,7,10,11,9,12,5,0,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step128083 : Forces 14 118 13 [3,1,0,0,7,10,11,9,0,5,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step80039 : Forces 14 118 12 [3,1,0,0,7,10,11,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step128079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128080⟩, step128081⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128082⟩, True.intro⟩, step128083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80040 : Forces 14 118 12 [3,1,0,0,7,10,0,9,11,5,0,6,2] [] Required := by
  refine priced 10006 [(234,p 0x366ad435691ab41528e614728f34518828c2),(79,p 0x366ad435691ab41524e610728f34518828c2),(546,p 0x366ad4356916b41524e610728f34518828c2),(79,p 0x366ad4356916b41524e610728d2c418820c2)] ?_
  decide +kernel

theorem step80041 : Forces 14 118 12 [3,1,0,0,7,10,0,9,0,5,11,6,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step41837 : Forces 14 118 11 [3,1,0,0,7,10,0,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step80036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80037⟩, step80038⟩, True.intro⟩, True.intro⟩, step80039⟩, True.intro⟩, step80040⟩, True.intro⟩, step80041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80042 : Forces 14 118 12 [3,1,0,0,7,0,10,9,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step80043 : Forces 14 118 12 [3,1,11,0,7,0,10,9,0,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x366ad464a4a0524e44831468a41852082902),(1,p 0x16b5894a4318c),(1,p 0x318c)] ?_
  decide +kernel

theorem step80044 : Forces 14 118 12 [3,1,0,11,7,0,10,9,0,5,0,6,2] [] Required := by
  refine priced 10001 [(556,p 0x366ad46cb4a0524e4c8314398834518828c2),(555,p 0x366ad45ca4a0524e44831439882c518820c2)] ?_
  decide +kernel

theorem step128084 : Forces 14 118 13 [3,1,0,0,7,11,10,9,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step128085 : Forces 14 118 13 [3,1,12,0,7,11,10,9,0,5,0,6,2] [] Required := by
  refine priced 9998 [(370,p 0xd9ab51b2d2814938949868a41852082902),(741,p 0x6cd5a8b94940a49c68a41852082102),(185,p 0x1b356a2a52502c420c2104)] ?_
  decide +kernel

theorem step128086 : Forces 14 118 13 [3,1,0,12,7,11,10,9,0,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step128087 : Forces 14 118 13 [3,1,0,0,7,11,10,9,12,5,0,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step128088 : Forces 14 118 13 [3,1,0,0,7,11,10,9,0,5,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step80045 : Forces 14 118 12 [3,1,0,0,7,11,10,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step128084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128085⟩, step128086⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128087⟩, True.intro⟩, step128088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80046 : Forces 14 118 12 [3,1,0,0,7,0,10,9,11,5,0,6,2] [] Required := by
  refine priced 10000 [(370,p 0x1b356a1ab48b5a0a92628f2c518828c2),(371,p 0x1b356a1ab48b5a0990628d2c518828c2),(370,p 0xd9ab50b5a4990628d2c518820c2)] ?_
  decide +kernel

theorem step80047 : Forces 14 118 12 [3,1,0,0,7,0,10,9,0,5,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step41838 : Forces 14 118 11 [3,1,0,0,7,0,10,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step80042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80043⟩, step80044⟩, True.intro⟩, step80045⟩, True.intro⟩, True.intro⟩, step80046⟩, True.intro⟩, step80047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41839 : Forces 14 118 11 [3,1,0,0,7,0,0,9,10,5,0,6,2] [] Required := by
  refine priced 9998 [(294,p 0x6cd5a86ad235682ea94629134618830c2),(235,p 0x6cd5a86ad235682a990628f34518828c2),(59,p 0x6cd5a86ad22d682a990628f34518828c2),(236,p 0x6cd5a86ad22d682a990628d2c518828c2),(58,p 0x366ad42d692a990628d2c518828c2)] ?_
  decide +kernel

theorem step41840 : Forces 14 118 11 [3,1,0,0,7,0,0,9,0,5,10,6,2] [] Required := by
  refine priced 10000 [(172,p 0x1b35282a990629134618828c2),(173,p 0x1b31282a990628f2c518828c2),(517,p 0x17292826890628d2c518820c2),(172,p 0x17292826890628d24418818c2),(518,p 0x1525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step22323 : Forces 14 118 10 [3,1,0,0,7,0,0,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step41834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41835⟩, step41836⟩, True.intro⟩, step41837⟩, step41838⟩, True.intro⟩, step41839⟩, True.intro⟩, step41840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22324 : Forces 14 118 10 [3,1,0,0,7,0,0,0,9,5,0,6,2] [] Required := by
  refine priced 4999 [(345,p 0xd9ab50d5a4baa990628f34518828c2),(172,p 0xd9ab50d5a4aaa88e628d2c418820c2),(345,p 0x113c631818c6)] ?_
  decide +kernel

theorem step22325 : Forces 14 118 10 [3,1,0,0,7,0,0,0,0,5,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x36baa990628f34518828c2),(2,p 0x2aaa688e628d24418820c2),(2,p 0x269a278c62891c318818c2)] ?_
  decide +kernel

theorem step12085 : Forces 14 118 9 [3,1,0,0,7,0,0,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step22318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22319⟩, step22320⟩, True.intro⟩, step22321⟩, step22322⟩, step22323⟩, step22324⟩, True.intro⟩, step22325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5221 : Forces 14 118 8 [3,1,0,0,7,0,0,0,0,5,0,6,2] [] Required := by
  refine advance 11 13 ?_ step12085
  decide +kernel

end Pure14L118
