import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8278 : Forces 13 101 7 [1,0,0,5,0,0,0,3,0,4,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a3262504d34472905962882),(1,p 0x19316a324a504d13c62904922082),(1,p 0x19316a264a5044f34529038e1882)] ?_
  decide +kernel

theorem step39646 : Forces 13 101 9 [1,6,0,5,0,0,0,3,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step39647 : Forces 13 101 9 [1,6,8,5,0,0,0,3,0,4,0,2] [] Required := by
  refine priced 10001 [(893,p 0x64c5a8a94941344d18a40a51852882942),(536,p 0xc98b51529282689a2948),(357,p 0xc98b51529282279a2948),(178,p 0xc98b51325282279a2948),(179,p 0x3262d44c94a089e294a),(357,p 0x3262d44c94a089a294a)] ?_
  decide +kernel

theorem step39648 : Forces 13 101 9 [1,6,0,5,8,0,0,3,0,4,0,2] [] Required := by
  refine priced 61 [(2,p 0x64c5a8c9894154c8314418834618830c2),(1,p 0x64c5a8c989415448314418834518828c2),(2,p 0x64c5a8c98941544831439882c518828c2),(1,p 0x64c5a8c96941544831439882c518828c2),(1,p 0x316b22318c)] ?_
  decide +kernel

theorem step82635 : Forces 13 101 10 [1,6,0,5,0,8,0,3,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step82636 : Forces 13 101 10 [1,6,9,5,0,8,0,3,0,4,0,2] [] Required := by
  refine priced 10001 [(476,p 0xc98b51529282641cc3462902946),(1429,p 0xc98b51529282241cc3462902946),(476,p 0x19316a2a5250448398294a)] ?_
  decide +kernel

theorem step82637 : Forces 13 101 10 [1,6,0,5,9,8,0,3,0,4,0,2] [] Required := by
  refine priced 10000 [(455,p 0x3262d464c4a0a92730839441c834618830c2),(454,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step143424 : Forces 13 101 11 [1,6,0,5,0,8,9,3,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step143425 : Forces 13 101 11 [1,6,10,5,0,8,9,3,0,4,0,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step143426 : Forces 13 101 11 [1,6,0,5,10,8,9,3,0,4,0,2] [] Required := by
  refine priced 10001 [(741,p 0x64c5a8c98940a49c4a4c34518828c2),(370,p 0x3262d454a4a04a4e2c418820c2),(2593,p 0x5ad6)] ?_
  decide +kernel

theorem step143427 : Forces 13 101 11 [1,6,0,5,0,8,9,3,10,4,0,2] [] Required := by
  refine collision 5 7 7 10 17 ?_
  decide +kernel

theorem step143428 : Forces 13 101 11 [1,6,0,5,0,8,9,3,0,4,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step82638 : Forces 13 101 10 [1,6,0,5,0,8,9,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step143424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143425⟩, True.intro⟩, step143426⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143427⟩, True.intro⟩, step143428⟩, True.intro⟩
  decide +kernel

theorem step82639 : Forces 13 101 10 [1,6,0,5,0,8,0,3,9,4,0,2] [] Required := by
  refine priced 84 [(1,p 0x3262d4316918b41930e62a494834518828c2),(5,p 0x3262d4316918b41524e622314834518828c2),(4,p 0x3262d4316918b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step143429 : Forces 13 101 11 [1,6,0,5,0,8,0,3,0,4,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step143430 : Forces 13 101 11 [1,6,10,5,0,8,0,3,0,4,9,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step143431 : Forces 13 101 11 [1,6,0,5,10,8,0,3,0,4,9,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step143432 : Forces 13 101 11 [1,6,0,5,0,8,10,3,0,4,9,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step143433 : Forces 13 101 11 [1,6,0,5,0,8,0,3,10,4,9,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step82640 : Forces 13 101 10 [1,6,0,5,0,8,0,3,0,4,9,2] [] Required := by
  refine splitGap ?_ step143429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143430⟩, True.intro⟩, step143431⟩, True.intro⟩, step143432⟩, True.intro⟩, step143433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39649 : Forces 13 101 9 [1,6,0,5,0,8,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step82635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82636⟩, True.intro⟩, step82637⟩, True.intro⟩, step82638⟩, True.intro⟩, step82639⟩, True.intro⟩, step82640⟩, True.intro⟩
  decide +kernel

theorem step82641 : Forces 13 101 10 [1,6,0,5,0,0,8,3,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step82642 : Forces 13 101 10 [1,6,9,5,0,0,8,3,0,4,0,2] [] Required := by
  refine priced 10002 [(179,p 0x3262d454a4a0524e45118a40a51852882942),(1428,p 0xc98b51529281293913452902946),(893,p 0x3262d44c94a079a2948)] ?_
  decide +kernel

theorem step82643 : Forces 13 101 10 [1,6,0,5,9,0,8,3,0,4,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0524e448314418834518828c2),(1,p 0x3262d464c4a0524e44831441882c518828c2),(1,p 0xc98b50631818c6)] ?_
  decide +kernel

theorem step143434 : Forces 13 101 11 [1,6,0,5,0,9,8,3,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step143435 : Forces 13 101 11 [1,6,10,5,0,9,8,3,0,4,0,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step143436 : Forces 13 101 11 [1,6,0,5,10,9,8,3,0,4,0,2] [] Required := by
  refine priced 10001 [(741,p 0x64c5a8c98940a49c4a4c34518828c2),(370,p 0x3262d454a4a04a4e2c418820c2),(2593,p 0x5ad6)] ?_
  decide +kernel

theorem step143437 : Forces 13 101 11 [1,6,0,5,0,9,8,3,10,4,0,2] [] Required := by
  refine collision 5 7 7 10 17 ?_
  decide +kernel

theorem step385023 : Forces 13 101 14 [1,6,0,5,0,9,8,3,0,4,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step385024 : Forces 13 101 14 [1,6,13,5,0,9,8,3,0,4,10,2] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step440418 : Forces 13 101 16 [1,6,0,5,13,9,8,3,0,4,10,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step440419 : Forces 13 101 16 [1,6,15,5,13,9,8,3,0,4,10,2] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step440420 : Forces 13 101 16 [1,6,0,5,13,9,8,3,15,4,10,2] [] Required := by
  refine collision 4 6 7 10 22 ?_
  decide +kernel

theorem step422614 : Forces 13 101 15 [1,6,0,5,13,9,8,3,0,4,10,2] [] Required := by
  refine splitGap ?_ step440418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440419⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440420⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385025 : Forces 13 101 14 [1,6,0,5,13,9,8,3,0,4,10,2] [] Required := by
  refine advance 9 11 ?_ step422614
  decide +kernel

theorem step385026 : Forces 13 101 14 [1,6,0,5,0,9,8,3,13,4,10,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step314612 : Forces 13 101 13 [1,6,0,5,0,9,8,3,0,4,10,2] [] Required := by
  refine splitGap ?_ step385023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385024⟩, True.intro⟩, step385025⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385026⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221341 : Forces 13 101 12 [1,6,0,5,0,9,8,3,0,4,10,2] [] Required := by
  refine advance 10 12 ?_ step314612
  decide +kernel

theorem step143438 : Forces 13 101 11 [1,6,0,5,0,9,8,3,0,4,10,2] [] Required := by
  refine advance 6 8 ?_ step221341
  decide +kernel

theorem step82644 : Forces 13 101 10 [1,6,0,5,0,9,8,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step143434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143435⟩, True.intro⟩, step143436⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143437⟩, True.intro⟩, step143438⟩, True.intro⟩
  decide +kernel

theorem step82645 : Forces 13 101 10 [1,6,0,5,0,0,8,3,9,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step82646 : Forces 13 101 10 [1,6,0,5,0,0,8,3,0,4,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step39650 : Forces 13 101 9 [1,6,0,5,0,0,8,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step82641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82642⟩, True.intro⟩, step82643⟩, step82644⟩, True.intro⟩, True.intro⟩, step82645⟩, True.intro⟩, step82646⟩, True.intro⟩
  decide +kernel

theorem step39651 : Forces 13 101 9 [1,6,0,5,0,0,0,3,8,4,0,2] [] Required := by
  refine priced 10002 [(91,p 0x64c5a862d2316832aa641482c518828c2),(545,p 0x64c5a862d23168269a239482c518828c2),(91,p 0x64c5a862d23168269a239482c418820c2),(182,p 0x64c5a862d231682689e31482c418820c2),(182,p 0x64c5a862d231682689a31482c418820c2),(182,p 0x3262d431692689a314824418820c2)] ?_
  decide +kernel

theorem step82647 : Forces 13 101 10 [1,6,0,5,0,0,0,3,0,4,8,2] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step82648 : Forces 13 101 10 [1,6,9,5,0,0,0,3,0,4,8,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step82649 : Forces 13 101 10 [1,6,0,5,9,0,0,3,0,4,8,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step221342 : Forces 13 101 12 [1,6,0,5,0,9,0,3,0,4,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step221343 : Forces 13 101 12 [1,6,11,5,0,9,0,3,0,4,8,2] [] Required := by
  refine priced 8 [(1,p 0xb94941120e61a3148),(1,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step385027 : Forces 13 101 14 [1,6,0,5,11,9,0,3,0,4,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step385028 : Forces 13 101 14 [1,6,13,5,11,9,0,3,0,4,8,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step385029 : Forces 13 101 14 [1,6,0,5,11,9,13,3,0,4,8,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step385030 : Forces 13 101 14 [1,6,0,5,11,9,0,3,13,4,8,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step314613 : Forces 13 101 13 [1,6,0,5,11,9,0,3,0,4,8,2] [] Required := by
  refine splitGap ?_ step385027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385028⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385029⟩, True.intro⟩, step385030⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221344 : Forces 13 101 12 [1,6,0,5,11,9,0,3,0,4,8,2] [] Required := by
  refine advance 9 11 ?_ step314613
  decide +kernel

theorem step221345 : Forces 13 101 12 [1,6,0,5,0,9,11,3,0,4,8,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step221346 : Forces 13 101 12 [1,6,0,5,0,9,0,3,11,4,8,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step143439 : Forces 13 101 11 [1,6,0,5,0,9,0,3,0,4,8,2] [] Required := by
  refine splitGap ?_ step221342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221343⟩, True.intro⟩, step221344⟩, True.intro⟩, step221345⟩, True.intro⟩, step221346⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82650 : Forces 13 101 10 [1,6,0,5,0,9,0,3,0,4,8,2] [] Required := by
  refine advance 10 12 ?_ step143439
  decide +kernel

theorem step82651 : Forces 13 101 10 [1,6,0,5,0,0,9,3,0,4,8,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step82652 : Forces 13 101 10 [1,6,0,5,0,0,0,3,9,4,8,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step39652 : Forces 13 101 9 [1,6,0,5,0,0,0,3,0,4,8,2] [] Required := by
  refine splitGap ?_ step82647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82648⟩, True.intro⟩, step82649⟩, step82650⟩, step82651⟩, True.intro⟩, step82652⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17853 : Forces 13 101 8 [1,6,0,5,0,0,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step39646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39647⟩, True.intro⟩, step39648⟩, step39649⟩, step39650⟩, True.intro⟩, step39651⟩, True.intro⟩, step39652⟩, True.intro⟩
  decide +kernel

theorem step8279 : Forces 13 101 7 [1,6,0,5,0,0,0,3,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step17853
  decide +kernel

theorem step8280 : Forces 13 101 7 [1,0,6,5,0,0,0,3,0,4,0,2] [] Required := by
  refine priced 10003 [(413,p 0xc98b51931282eaa2394818a3162882),(46,p 0xc98b5193128268a2314818a3162882),(963,p 0xc98b51529282289a314814a3122082),(92,p 0x64c5a8a94941144b14a4122082)] ?_
  decide +kernel

theorem step8281 : Forces 13 101 7 [1,0,0,5,6,0,0,3,0,4,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b51931282a89062883106962882)] ?_
  decide +kernel

theorem step17854 : Forces 13 101 8 [1,0,0,5,0,6,0,3,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc4472905962882),(1,p 0xc98b51925282641cc3c62904922082),(1,p 0xc98b51325282239cc34529038e1882)] ?_
  decide +kernel

theorem step82653 : Forces 13 101 10 [1,7,0,5,0,6,0,3,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step82654 : Forces 13 101 10 [1,7,9,5,0,6,0,3,0,4,0,2] [] Required := by
  refine priced 10001 [(476,p 0xc98b51529282641cc3462902946),(1429,p 0xc98b51529282241cc3462902946),(476,p 0x19316a2a5250448398294a)] ?_
  decide +kernel

theorem step82655 : Forces 13 101 10 [1,7,0,5,9,6,0,3,0,4,0,2] [] Required := by
  refine priced 10000 [(455,p 0x3262d464c4a0a92730839441c834618830c2),(454,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step82656 : Forces 13 101 10 [1,7,0,5,0,6,9,3,0,4,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d464c4a0524e292622414834518828c2),(1,p 0xc98b51529281a314824418820c2)] ?_
  decide +kernel

theorem step82657 : Forces 13 101 10 [1,7,0,5,0,6,0,3,9,4,0,2] [] Required := by
  refine priced 84 [(1,p 0x3262d4316918b41930e62a494834518828c2),(5,p 0x3262d4316918b41524e622314834518828c2),(4,p 0x3262d4316918b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step143440 : Forces 13 101 11 [1,7,0,5,0,6,0,3,0,4,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step143441 : Forces 13 101 11 [1,7,10,5,0,6,0,3,0,4,9,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step143442 : Forces 13 101 11 [1,7,0,5,10,6,0,3,0,4,9,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step143443 : Forces 13 101 11 [1,7,0,5,0,6,10,3,0,4,9,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step143444 : Forces 13 101 11 [1,7,0,5,0,6,0,3,10,4,9,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step82658 : Forces 13 101 10 [1,7,0,5,0,6,0,3,0,4,9,2] [] Required := by
  refine splitGap ?_ step143440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143441⟩, True.intro⟩, step143442⟩, True.intro⟩, step143443⟩, True.intro⟩, step143444⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39653 : Forces 13 101 9 [1,7,0,5,0,6,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step82653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82654⟩, True.intro⟩, step82655⟩, True.intro⟩, step82656⟩, True.intro⟩, step82657⟩, True.intro⟩, step82658⟩, True.intro⟩
  decide +kernel

theorem step17855 : Forces 13 101 8 [1,7,0,5,0,6,0,3,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step39653
  decide +kernel

theorem step17856 : Forces 13 101 8 [1,0,7,5,0,6,0,3,0,4,0,2] [] Required := by
  refine priced 10002 [(204,p 0x64c5a8c98941930e622414820a31a3082),(102,p 0x64c5a8c98941524e622314818a3122082),(510,p 0x64c5a8b94941120e61e314814a3122082),(204,p 0x3262d45ca4a0890730d18a4122082),(511,p 0x3262d454a4a0890730d18a4122082)] ?_
  decide +kernel

theorem step17857 : Forces 13 101 8 [1,0,0,5,7,6,0,3,0,4,0,2] [] Required := by
  refine priced 9999 [(667,p 0x64c5a8c98941528e612728839069a3082),(166,p 0x64c5a8c98941120e610728839069a3082),(834,p 0x316b0a1082)] ?_
  decide +kernel

theorem step17858 : Forces 13 101 8 [1,0,0,5,0,6,7,3,0,4,0,2] [] Required := by
  refine priced 10002 [(450,p 0x64c5a8c98940c49c5a4c44829079a3082),(181,p 0x64c5a8c98940a49c524c4482906922082),(360,p 0x19316a2a4a503462904922082),(541,p 0x64c5a838a1082)] ?_
  decide +kernel

theorem step17859 : Forces 13 101 8 [1,0,0,5,0,6,0,3,7,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc4472905962882),(1,p 0x3262d431692641cc3c62904922082),(1,p 0x19316a2239cc34529038e1882)] ?_
  decide +kernel

theorem step39654 : Forces 13 101 9 [1,0,0,5,0,6,0,3,0,4,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step39655 : Forces 13 101 9 [1,8,0,5,0,6,0,3,0,4,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step39656 : Forces 13 101 9 [1,0,8,5,0,6,0,3,0,4,7,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step39657 : Forces 13 101 9 [1,0,0,5,8,6,0,3,0,4,7,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step39658 : Forces 13 101 9 [1,0,0,5,0,6,8,3,0,4,7,2] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step39659 : Forces 13 101 9 [1,0,0,5,0,6,0,3,8,4,7,2] [] Required := by
  refine collision 7 9 9 11 11 ?_
  decide +kernel

theorem step17860 : Forces 13 101 8 [1,0,0,5,0,6,0,3,0,4,7,2] [] Required := by
  refine splitGap ?_ step39654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39655⟩, step39656⟩, True.intro⟩, step39657⟩, True.intro⟩, step39658⟩, True.intro⟩, step39659⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8282 : Forces 13 101 7 [1,0,0,5,0,6,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step17854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17855⟩, step17856⟩, True.intro⟩, step17857⟩, True.intro⟩, step17858⟩, True.intro⟩, step17859⟩, True.intro⟩, step17860⟩, True.intro⟩
  decide +kernel

theorem step17861 : Forces 13 101 8 [1,0,0,5,0,0,6,3,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931281293934472905962882),(1,p 0xc98b51925281293913c62904922082),(1,p 0x64c5a8992940f34529038e1882)] ?_
  decide +kernel

theorem step143445 : Forces 13 101 11 [1,7,0,5,0,0,6,3,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step143446 : Forces 13 101 11 [1,7,10,5,0,0,6,3,0,4,0,2] [] Required := by
  refine priced 5 [(1,p 0xc98b51529281293913c52902946)] ?_
  decide +kernel

theorem step143447 : Forces 13 101 11 [1,7,0,5,10,0,6,3,0,4,0,2] [] Required := by
  refine priced 119 [(1,p 0x3262d464c4a0624e549314418844718838c2),(4,p 0x3262d464c4a05a4e4c8314418834518828c2),(7,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step143448 : Forces 13 101 11 [1,7,0,5,0,10,6,3,0,4,0,2] [] Required := by
  refine priced 84 [(3,p 0x3262d464c4a05a4e292622414834518828c2),(3,p 0x3262d464c4a0524e252622414834518828c2),(4,p 0xc98b51525281a294824418820c2)] ?_
  decide +kernel

theorem step143449 : Forces 13 101 11 [1,7,0,5,0,0,6,3,10,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step221347 : Forces 13 101 12 [1,7,0,5,0,0,6,3,0,4,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step221348 : Forces 13 101 12 [1,7,11,5,0,0,6,3,0,4,10,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step221349 : Forces 13 101 12 [1,7,0,5,11,0,6,3,0,4,10,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step385031 : Forces 13 101 14 [1,7,0,5,0,11,6,3,0,4,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step385032 : Forces 13 101 14 [1,7,13,5,0,11,6,3,0,4,10,2] [] Required := by
  refine collision 1 3 5 8 20 ?_
  decide +kernel

theorem step385033 : Forces 13 101 14 [1,7,0,5,13,11,6,3,0,4,10,2] [] Required := by
  refine priced 9998 [(769,p 0xc98940c49c4a4c34518828c2),(2308,p 0x18c6)] ?_
  decide +kernel

theorem step385034 : Forces 13 101 14 [1,7,0,5,0,11,6,3,13,4,10,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step314614 : Forces 13 101 13 [1,7,0,5,0,11,6,3,0,4,10,2] [] Required := by
  refine splitGap ?_ step385031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385032⟩, True.intro⟩, step385033⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385034⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221350 : Forces 13 101 12 [1,7,0,5,0,11,6,3,0,4,10,2] [] Required := by
  refine advance 10 12 ?_ step314614
  decide +kernel

theorem step221351 : Forces 13 101 12 [1,7,0,5,0,0,6,3,11,4,10,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step143450 : Forces 13 101 11 [1,7,0,5,0,0,6,3,0,4,10,2] [] Required := by
  refine splitGap ?_ step221347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221348⟩, True.intro⟩, step221349⟩, step221350⟩, True.intro⟩, True.intro⟩, step221351⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82659 : Forces 13 101 10 [1,7,0,5,0,0,6,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step143445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143446⟩, True.intro⟩, step143447⟩, step143448⟩, True.intro⟩, True.intro⟩, step143449⟩, True.intro⟩, step143450⟩, True.intro⟩
  decide +kernel

theorem step39660 : Forces 13 101 9 [1,7,0,5,0,0,6,3,0,4,0,2] [] Required := by
  refine advance 6 8 ?_ step82659
  decide +kernel

theorem step17862 : Forces 13 101 8 [1,7,0,5,0,0,6,3,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step39660
  decide +kernel

theorem step17863 : Forces 13 101 8 [1,0,7,5,0,0,6,3,0,4,0,2] [] Required := by
  refine priced 10002 [(714,p 0x64c5a8c98940c49c8a241481ca3162882),(715,p 0x64c5a8992941114a5122082)] ?_
  decide +kernel

theorem step17864 : Forces 13 101 8 [1,0,0,5,7,0,6,3,0,4,0,2] [] Required := by
  refine priced 50 [(2,p 0x64c5a8c98940c49c99062883106962882),(1,p 0x64c5a8c94940a49c89062883106962882),(2,p 0x64c5a8c94940a49c89062883105962882),(1,p 0x64c5a848a1082),(4,p 0x316b0a1082)] ?_
  decide +kernel

theorem step17865 : Forces 13 101 8 [1,0,0,5,0,7,6,3,0,4,0,2] [] Required := by
  refine priced 10002 [(450,p 0x64c5a8c98940c49c5a4c44829079a3082),(181,p 0x64c5a8c98940a49c524c4482906922082),(360,p 0x19316a2a4a503462904922082),(541,p 0x64c5a838a1082)] ?_
  decide +kernel

theorem step17866 : Forces 13 101 8 [1,0,0,5,0,0,6,3,7,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b4134472905962882),(1,p 0x19316a18b4913c62904922082),(1,p 0xc98b50f34529038e1882)] ?_
  decide +kernel

theorem step17867 : Forces 13 101 8 [1,0,0,5,0,0,6,3,0,4,7,2] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step8283 : Forces 13 101 7 [1,0,0,5,0,0,6,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step17861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17862⟩, step17863⟩, True.intro⟩, step17864⟩, step17865⟩, True.intro⟩, True.intro⟩, step17866⟩, True.intro⟩, step17867⟩, True.intro⟩
  decide +kernel

theorem step8284 : Forces 13 101 7 [1,0,0,5,0,0,0,3,6,4,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04d34472905962882),(1,p 0x64c5a862d24d13c62904922082),(1,p 0x3262d444f34529038e1882)] ?_
  decide +kernel

theorem step17868 : Forces 13 101 8 [1,0,0,5,0,0,0,3,0,4,6,2] [7] Required := by
  refine priced 18 [(1,p 0x3262504d34472905962882),(1,p 0x324a504d13c62904922082),(1,p 0x264a5044f34529038e1882)] ?_
  decide +kernel

theorem step17869 : Forces 13 101 8 [1,7,0,5,0,0,0,3,0,4,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step17870 : Forces 13 101 8 [1,0,7,5,0,0,0,3,0,4,6,2] [] Required := by
  refine collision 2 4 9 12 12 ?_
  decide +kernel

theorem step17871 : Forces 13 101 8 [1,0,0,5,7,0,0,3,0,4,6,2] [] Required := by
  refine collision 3 5 9 12 12 ?_
  decide +kernel

theorem step82660 : Forces 13 101 10 [1,0,0,5,0,7,0,3,0,4,6,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step82661 : Forces 13 101 10 [1,9,0,5,0,7,0,3,0,4,6,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step82662 : Forces 13 101 10 [1,0,9,5,0,7,0,3,0,4,6,2] [] Required := by
  refine priced 10000 [(833,p 0xc98941320e622314818a3122082),(278,p 0xc96941120e61a314814a3122082),(139,p 0xa94941120e61a314814a3122082),(1250,p 0x41ce14a50a1082)] ?_
  decide +kernel

theorem step82663 : Forces 13 101 10 [1,0,0,5,9,7,0,3,0,4,6,2] [] Required := by
  refine priced 9998 [(156,p 0xc98941524e610728839069a3082),(625,p 0xc98941524e61072883906922082),(156,p 0xc98941320e61072883906922082),(1876,p 0x38a1082)] ?_
  decide +kernel

theorem step82664 : Forces 13 101 10 [1,0,0,5,0,7,9,3,0,4,6,2] [] Required := by
  refine collision 6 8 9 12 12 ?_
  decide +kernel

theorem step82665 : Forces 13 101 10 [1,0,0,5,0,7,0,3,9,4,6,2] [] Required := by
  refine collision 7 9 9 12 12 ?_
  decide +kernel

theorem step39661 : Forces 13 101 9 [1,0,0,5,0,7,0,3,0,4,6,2] [] Required := by
  refine splitGap ?_ step82660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82661⟩, step82662⟩, True.intro⟩, step82663⟩, True.intro⟩, step82664⟩, True.intro⟩, step82665⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17872 : Forces 13 101 8 [1,0,0,5,0,7,0,3,0,4,6,2] [] Required := by
  refine advance 10 12 ?_ step39661
  decide +kernel

theorem step17873 : Forces 13 101 8 [1,0,0,5,0,0,7,3,0,4,6,2] [] Required := by
  refine collision 6 8 9 11 10 ?_
  decide +kernel

theorem step17874 : Forces 13 101 8 [1,0,0,5,0,0,0,3,7,4,6,2] [] Required := by
  refine collision 7 9 9 11 10 ?_
  decide +kernel

theorem step8285 : Forces 13 101 7 [1,0,0,5,0,0,0,3,0,4,6,2] [] Required := by
  refine splitGap ?_ step17868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17869⟩, step17870⟩, True.intro⟩, step17871⟩, step17872⟩, step17873⟩, True.intro⟩, step17874⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3174 : Forces 13 101 6 [1,0,0,5,0,0,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step8278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8279⟩, step8280⟩, True.intro⟩, step8281⟩, step8282⟩, step8283⟩, True.intro⟩, step8284⟩, True.intro⟩, step8285⟩, True.intro⟩
  decide +kernel

end Pure13L101
