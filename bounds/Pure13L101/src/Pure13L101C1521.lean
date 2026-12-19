import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8717 : Forces 13 101 7 [1,0,0,5,0,0,0,4,0,3,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a3262504d34472905962882),(1,p 0x19316a324a504d13c62904922082),(1,p 0x19316a264a5044f34529038e1882)] ?_
  decide +kernel

theorem step41694 : Forces 13 101 9 [1,6,0,5,0,0,0,4,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step41695 : Forces 13 101 9 [1,6,8,5,0,0,0,4,0,3,0,2] [] Required := by
  refine priced 10001 [(769,p 0x64c5a8b94941344d18a40a51852882942),(257,p 0xc98b51529282689a2948),(769,p 0xc98b51529282289a2948),(513,p 0xc98b51325282279a2948),(256,p 0x1e318c)] ?_
  decide +kernel

theorem step41696 : Forces 13 101 9 [1,6,0,5,8,0,0,4,0,3,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a8c989415448314418834518828c2)] ?_
  decide +kernel

theorem step86132 : Forces 13 101 10 [1,6,0,5,0,8,0,4,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step86133 : Forces 13 101 10 [1,6,9,5,0,8,0,4,0,3,0,2] [] Required := by
  refine priced 10000 [(556,p 0x64c5a8c94941120e61e3148),(1111,p 0x64c5a8a94941120e61e3148),(555,p 0x64c5a8a9494111ce61a2948)] ?_
  decide +kernel

theorem step86134 : Forces 13 101 10 [1,6,0,5,9,8,0,4,0,3,0,2] [] Required := by
  refine priced 9999 [(143,p 0x3262d464c4a0c94730939441c834618830c2),(571,p 0x3262d464c4a0a92730839441c834618830c2),(143,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step147424 : Forces 13 101 11 [1,6,0,5,0,8,9,4,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step147425 : Forces 13 101 11 [1,6,10,5,0,8,9,4,0,3,0,2] [] Required := by
  refine collision 1 4 5 8 21 ?_
  decide +kernel

theorem step147426 : Forces 13 101 11 [1,6,0,5,10,8,9,4,0,3,0,2] [] Required := by
  refine priced 16 [(1,p 0x64c5a8c98940a49c524c34518828c2),(1,p 0x19316a2a525024418820c2),(4,p 0x5ad6)] ?_
  decide +kernel

theorem step147427 : Forces 13 101 11 [1,6,0,5,0,8,9,4,10,3,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step147428 : Forces 13 101 11 [1,6,0,5,0,8,9,4,0,3,10,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step86135 : Forces 13 101 10 [1,6,0,5,0,8,9,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step147424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147425⟩, True.intro⟩, step147426⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147427⟩, True.intro⟩, step147428⟩, True.intro⟩
  decide +kernel

theorem step86136 : Forces 13 101 10 [1,6,0,5,0,8,0,4,9,3,0,2] [] Required := by
  refine priced 10002 [(417,p 0x3262d4316918b41528e622394834518828c2),(729,p 0x3262d4316918b41520e61e31482c418820c2),(104,p 0x3262d4316918b4111ce61a31482c418820c2)] ?_
  decide +kernel

theorem step147429 : Forces 13 101 11 [1,6,0,5,0,8,0,4,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step147430 : Forces 13 101 11 [1,6,10,5,0,8,0,4,0,3,9,2] [] Required := by
  refine priced 9999 [(294,p 0x64c4a0a90730d18a40a51852882942),(294,p 0xc98941120e61a2948),(2353,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step147431 : Forces 13 101 11 [1,6,0,5,10,8,0,4,0,3,9,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0a90730839441c834518828c2)] ?_
  decide +kernel

theorem step147432 : Forces 13 101 11 [1,6,0,5,0,8,10,4,0,3,9,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step147433 : Forces 13 101 11 [1,6,0,5,0,8,0,4,10,3,9,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step86137 : Forces 13 101 10 [1,6,0,5,0,8,0,4,0,3,9,2] [] Required := by
  refine splitGap ?_ step147429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147430⟩, True.intro⟩, step147431⟩, True.intro⟩, step147432⟩, True.intro⟩, step147433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41697 : Forces 13 101 9 [1,6,0,5,0,8,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step86132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86133⟩, True.intro⟩, step86134⟩, True.intro⟩, step86135⟩, True.intro⟩, step86136⟩, True.intro⟩, step86137⟩, True.intro⟩
  decide +kernel

theorem step86138 : Forces 13 101 10 [1,6,0,5,0,0,8,4,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step86139 : Forces 13 101 10 [1,6,9,5,0,0,8,4,0,3,0,2] [] Required := by
  refine priced 8 [(1,p 0xc98b51529281493913c52902946),(1,p 0x3262d44c94a079a2948)] ?_
  decide +kernel

theorem step86140 : Forces 13 101 10 [1,6,0,5,9,0,8,4,0,3,0,2] [] Required := by
  refine priced 28 [(1,p 0x3262d464c4a0524e448314418834518828c2),(1,p 0x3262d464c4a0524e44831441882c518828c2),(1,p 0x3262d464a4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step147434 : Forces 13 101 11 [1,6,0,5,0,9,8,4,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step147435 : Forces 13 101 11 [1,6,10,5,0,9,8,4,0,3,0,2] [] Required := by
  refine collision 1 4 5 8 21 ?_
  decide +kernel

theorem step147436 : Forces 13 101 11 [1,6,0,5,10,9,8,4,0,3,0,2] [] Required := by
  refine priced 16 [(1,p 0x64c5a8c98940a49c524c34518828c2),(1,p 0x19316a2a525024418820c2),(4,p 0x5ad6)] ?_
  decide +kernel

theorem step147437 : Forces 13 101 11 [1,6,0,5,0,9,8,4,10,3,0,2] [] Required := by
  refine collision 5 7 7 10 17 ?_
  decide +kernel

theorem step147438 : Forces 13 101 11 [1,6,0,5,0,9,8,4,0,3,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step86141 : Forces 13 101 10 [1,6,0,5,0,9,8,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step147434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147435⟩, True.intro⟩, step147436⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147437⟩, True.intro⟩, step147438⟩, True.intro⟩
  decide +kernel

theorem step86142 : Forces 13 101 10 [1,6,0,5,0,0,8,4,9,3,0,2] [] Required := by
  refine collision 6 8 8 10 12 ?_
  decide +kernel

theorem step86143 : Forces 13 101 10 [1,6,0,5,0,0,8,4,0,3,9,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step41698 : Forces 13 101 9 [1,6,0,5,0,0,8,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step86138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86139⟩, True.intro⟩, step86140⟩, step86141⟩, True.intro⟩, True.intro⟩, step86142⟩, True.intro⟩, step86143⟩, True.intro⟩
  decide +kernel

theorem step41699 : Forces 13 101 9 [1,6,0,5,0,0,0,4,8,3,0,2] [] Required := by
  refine priced 10000 [(111,p 0x64c5a862d2316832aa641482c518828c2),(556,p 0x64c5a862d23168269a239482c518828c2),(222,p 0x64c5a862d231682689e314824418820c2),(222,p 0x3262d431692689e314824418820c2),(222,p 0x3262d431692279a314824418820c2)] ?_
  decide +kernel

theorem step86144 : Forces 13 101 10 [1,6,0,5,0,0,0,4,0,3,8,2] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step86145 : Forces 13 101 10 [1,6,9,5,0,0,0,4,0,3,8,2] [] Required := by
  refine priced 10001 [(1111,p 0x3262504513452902946),(556,p 0x525244f3452902946),(555,p 0x89a294a),(2778,p 0x79a294a)] ?_
  decide +kernel

theorem step86146 : Forces 13 101 10 [1,6,0,5,9,0,0,4,0,3,8,2] [] Required := by
  refine priced 10 [(1,p 0xc989415448314418834518828c2)] ?_
  decide +kernel

theorem step318571 : Forces 13 101 13 [1,6,0,5,0,9,0,4,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step318572 : Forces 13 101 13 [1,6,12,5,0,9,0,4,0,3,8,2] [] Required := by
  refine priced 10002 [(1667,p 0xc94941120e61a3148),(3333,p 0x739c294a)] ?_
  decide +kernel

theorem step424366 : Forces 13 101 15 [1,6,0,5,12,9,0,4,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step424367 : Forces 13 101 15 [1,6,14,5,12,9,0,4,0,3,8,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step441386 : Forces 13 101 16 [1,6,0,5,12,9,14,4,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441387 : Forces 13 101 16 [1,6,15,5,12,9,14,4,0,3,8,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step441388 : Forces 13 101 16 [1,6,0,5,12,9,14,4,15,3,8,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step424368 : Forces 13 101 15 [1,6,0,5,12,9,14,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step441386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441387⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441388⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424369 : Forces 13 101 15 [1,6,0,5,12,9,0,4,14,3,8,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step387553 : Forces 13 101 14 [1,6,0,5,12,9,0,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step424366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424367⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424368⟩, True.intro⟩, step424369⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318573 : Forces 13 101 13 [1,6,0,5,12,9,0,4,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387553
  decide +kernel

theorem step424370 : Forces 13 101 15 [1,6,0,5,0,9,12,4,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step424371 : Forces 13 101 15 [1,6,14,5,0,9,12,4,0,3,8,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step441389 : Forces 13 101 16 [1,6,0,5,14,9,12,4,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441390 : Forces 13 101 16 [1,6,15,5,14,9,12,4,0,3,8,2] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step441391 : Forces 13 101 16 [1,6,0,5,14,9,12,4,15,3,8,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step424372 : Forces 13 101 15 [1,6,0,5,14,9,12,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step441389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441390⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441391⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424373 : Forces 13 101 15 [1,6,0,5,0,9,12,4,14,3,8,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step387554 : Forces 13 101 14 [1,6,0,5,0,9,12,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step424370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424371⟩, True.intro⟩, step424372⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424373⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318574 : Forces 13 101 13 [1,6,0,5,0,9,12,4,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387554
  decide +kernel

theorem step318575 : Forces 13 101 13 [1,6,0,5,0,9,0,4,12,3,8,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step225409 : Forces 13 101 12 [1,6,0,5,0,9,0,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step318571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318572⟩, True.intro⟩, step318573⟩, True.intro⟩, step318574⟩, True.intro⟩, step318575⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147439 : Forces 13 101 11 [1,6,0,5,0,9,0,4,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step225409
  decide +kernel

theorem step86147 : Forces 13 101 10 [1,6,0,5,0,9,0,4,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step147439
  decide +kernel

theorem step86148 : Forces 13 101 10 [1,6,0,5,0,0,9,4,0,3,8,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step86149 : Forces 13 101 10 [1,6,0,5,0,0,0,4,9,3,8,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step41700 : Forces 13 101 9 [1,6,0,5,0,0,0,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step86144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86145⟩, True.intro⟩, step86146⟩, step86147⟩, step86148⟩, True.intro⟩, step86149⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18914 : Forces 13 101 8 [1,6,0,5,0,0,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step41694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41695⟩, True.intro⟩, step41696⟩, step41697⟩, step41698⟩, True.intro⟩, step41699⟩, True.intro⟩, step41700⟩, True.intro⟩
  decide +kernel

theorem step8718 : Forces 13 101 7 [1,6,0,5,0,0,0,4,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step18914
  decide +kernel

theorem step8719 : Forces 13 101 7 [1,0,6,5,0,0,0,4,0,3,0,2] [] Required := by
  refine priced 10003 [(413,p 0xc98b51931282eaa2394818a3162882),(46,p 0xc98b5193128268a2314818a3162882),(963,p 0xc98b51529282289a314814a3122082),(92,p 0x64c5a8a94941144b14a4122082)] ?_
  decide +kernel

theorem step8720 : Forces 13 101 7 [1,0,0,5,6,0,0,4,0,3,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b51931282a89062883106962882)] ?_
  decide +kernel

theorem step18915 : Forces 13 101 8 [1,0,0,5,0,6,0,4,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc4472905962882),(1,p 0xc98b51925282641cc3c62904922082),(1,p 0xc98b51325282239cc34529038e1882)] ?_
  decide +kernel

theorem step86150 : Forces 13 101 10 [1,7,0,5,0,6,0,4,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step86151 : Forces 13 101 10 [1,7,9,5,0,6,0,4,0,3,0,2] [] Required := by
  refine priced 10000 [(556,p 0x64c5a8c94941120e61e3148),(1111,p 0x64c5a8a94941120e61e3148),(555,p 0x64c5a8a9494111ce61a2948)] ?_
  decide +kernel

theorem step86152 : Forces 13 101 10 [1,7,0,5,9,6,0,4,0,3,0,2] [] Required := by
  refine priced 10000 [(833,p 0x3262d464c4a0a92730839441c834618830c2),(278,p 0x3262d45494a039ce),(556,p 0x64c5a839ce)] ?_
  decide +kernel

theorem step147440 : Forces 13 101 11 [1,7,0,5,0,6,9,4,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step147441 : Forces 13 101 11 [1,7,10,5,0,6,9,4,0,3,0,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step147442 : Forces 13 101 11 [1,7,0,5,10,6,9,4,0,3,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step147443 : Forces 13 101 11 [1,7,0,5,0,6,9,4,10,3,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step147444 : Forces 13 101 11 [1,7,0,5,0,6,9,4,0,3,10,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step86153 : Forces 13 101 10 [1,7,0,5,0,6,9,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step147440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147441⟩, True.intro⟩, step147442⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147443⟩, True.intro⟩, step147444⟩, True.intro⟩
  decide +kernel

theorem step86154 : Forces 13 101 10 [1,7,0,5,0,6,0,4,9,3,0,2] [] Required := by
  refine priced 10002 [(417,p 0x3262d4316918b41528e622394834518828c2),(729,p 0x3262d4316918b41520e61e31482c418820c2),(104,p 0x3262d4316918b4111ce61a31482c418820c2)] ?_
  decide +kernel

theorem step147445 : Forces 13 101 11 [1,7,0,5,0,6,0,4,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step147446 : Forces 13 101 11 [1,7,10,5,0,6,0,4,0,3,9,2] [] Required := by
  refine priced 4 [(1,p 0xa94941120e61a3148)] ?_
  decide +kernel

theorem step147447 : Forces 13 101 11 [1,7,0,5,10,6,0,4,0,3,9,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0a90730839441c834518828c2)] ?_
  decide +kernel

theorem step147448 : Forces 13 101 11 [1,7,0,5,0,6,10,4,0,3,9,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step147449 : Forces 13 101 11 [1,7,0,5,0,6,0,4,10,3,9,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step86155 : Forces 13 101 10 [1,7,0,5,0,6,0,4,0,3,9,2] [] Required := by
  refine splitGap ?_ step147445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147446⟩, True.intro⟩, step147447⟩, True.intro⟩, step147448⟩, True.intro⟩, step147449⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41701 : Forces 13 101 9 [1,7,0,5,0,6,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step86150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86151⟩, True.intro⟩, step86152⟩, True.intro⟩, step86153⟩, True.intro⟩, step86154⟩, True.intro⟩, step86155⟩, True.intro⟩
  decide +kernel

theorem step18916 : Forces 13 101 8 [1,7,0,5,0,6,0,4,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step41701
  decide +kernel

theorem step18917 : Forces 13 101 8 [1,0,7,5,0,6,0,4,0,3,0,2] [] Required := by
  refine priced 10002 [(204,p 0x64c5a8c98941930e622414820a31a3082),(102,p 0x64c5a8c98941524e622314818a3122082),(510,p 0x64c5a8b94941120e61e314814a3122082),(204,p 0x3262d45ca4a0890730d18a4122082),(511,p 0x3262d454a4a0890730d18a4122082)] ?_
  decide +kernel

theorem step18918 : Forces 13 101 8 [1,0,0,5,7,6,0,4,0,3,0,2] [] Required := by
  refine priced 9999 [(667,p 0x64c5a8c98941528e612728839069a3082),(166,p 0x64c5a8c98941120e610728839069a3082),(834,p 0x316b0a1082)] ?_
  decide +kernel

theorem step18919 : Forces 13 101 8 [1,0,0,5,0,6,7,4,0,3,0,2] [] Required := by
  refine priced 10001 [(635,p 0x64c5a8c98940b49c524c4482906962882),(198,p 0x19316a2a52503c62904922082),(119,p 0x19316a2a4a503c62904922082),(199,p 0x19316a2a4a503462904922082),(555,p 0x64c5a838a1082)] ?_
  decide +kernel

theorem step18920 : Forces 13 101 8 [1,0,0,5,0,6,0,4,7,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc4472905962882),(1,p 0x3262d431692641cc3c62904922082),(1,p 0x19316a2239cc34529038e1882)] ?_
  decide +kernel

theorem step41702 : Forces 13 101 9 [1,0,0,5,0,6,0,4,0,3,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step41703 : Forces 13 101 9 [1,8,0,5,0,6,0,4,0,3,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step41704 : Forces 13 101 9 [1,0,8,5,0,6,0,4,0,3,7,2] [] Required := by
  refine priced 100 [(2,p 0xc98941524e622394818a3122082),(13,p 0xc94941120e61e314814a3122082),(4,p 0x2239cc14a50a1082),(1,p 0x111ce60a1082)] ?_
  decide +kernel

theorem step41705 : Forces 13 101 9 [1,0,0,5,8,6,0,4,0,3,7,2] [] Required := by
  refine priced 10000 [(909,p 0xc98941524e61072883906962882),(455,p 0x48a1082)] ?_
  decide +kernel

theorem step41706 : Forces 13 101 9 [1,0,0,5,0,6,8,4,0,3,7,2] [] Required := by
  refine collision 6 8 9 12 12 ?_
  decide +kernel

theorem step41707 : Forces 13 101 9 [1,0,0,5,0,6,0,4,8,3,7,2] [] Required := by
  refine collision 7 9 9 12 12 ?_
  decide +kernel

theorem step18921 : Forces 13 101 8 [1,0,0,5,0,6,0,4,0,3,7,2] [] Required := by
  refine splitGap ?_ step41702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41703⟩, step41704⟩, True.intro⟩, step41705⟩, True.intro⟩, step41706⟩, True.intro⟩, step41707⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8721 : Forces 13 101 7 [1,0,0,5,0,6,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step18915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18916⟩, step18917⟩, True.intro⟩, step18918⟩, True.intro⟩, step18919⟩, True.intro⟩, step18920⟩, True.intro⟩, step18921⟩, True.intro⟩
  decide +kernel

theorem step18922 : Forces 13 101 8 [1,0,0,5,0,0,6,4,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931281293934472905962882),(1,p 0xc98b51925281293913c62904922082),(1,p 0x64c5a8992940f34529038e1882)] ?_
  decide +kernel

theorem step86156 : Forces 13 101 10 [1,7,0,5,0,0,6,4,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step86157 : Forces 13 101 10 [1,7,9,5,0,0,6,4,0,3,0,2] [] Required := by
  refine priced 8 [(1,p 0xc98b51529281493913c52902946),(1,p 0x3262d44c94a079a2948)] ?_
  decide +kernel

theorem step86158 : Forces 13 101 10 [1,7,0,5,9,0,6,4,0,3,0,2] [] Required := by
  refine priced 28 [(1,p 0x3262d464c4a0524e448314418834518828c2),(1,p 0x3262d464c4a0524e44831441882c518828c2),(1,p 0x3262d464a4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step86159 : Forces 13 101 10 [1,7,0,5,0,9,6,4,0,3,0,2] [] Required := by
  refine priced 10003 [(556,p 0x3262d464c4a05a4e292622414834518828c2),(555,p 0xc98b51529281e314824418820c2),(185,p 0xc98b51525281a294824418820c2),(2037,p 0x5ad6)] ?_
  decide +kernel

theorem step86160 : Forces 13 101 10 [1,7,0,5,0,0,6,4,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step86161 : Forces 13 101 10 [1,7,0,5,0,0,6,4,0,3,9,2] [] Required := by
  refine priced 10003 [(333,p 0xc98940c49caa2414834518828c2),(334,p 0xc98940c49c9a241482c518828c2),(333,p 0x5494a0896294824418820c2),(1667,p 0x34529418c6)] ?_
  decide +kernel

theorem step41708 : Forces 13 101 9 [1,7,0,5,0,0,6,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step86156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86157⟩, True.intro⟩, step86158⟩, step86159⟩, True.intro⟩, True.intro⟩, step86160⟩, True.intro⟩, step86161⟩, True.intro⟩
  decide +kernel

theorem step18923 : Forces 13 101 8 [1,7,0,5,0,0,6,4,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step41708
  decide +kernel

theorem step18924 : Forces 13 101 8 [1,0,7,5,0,0,6,4,0,3,0,2] [] Required := by
  refine priced 9998 [(549,p 0x64c5a8c98940c49caa241481ca3162882),(55,p 0x64c5a8c94940a49c89a294814a3122082),(275,p 0x3262d45494a089a294814a3122082),(247,p 0x64c5a8525244d14a4122082),(275,p 0x64c5a852523cb14a4122082),(247,p 0x3262d414a50a1082)] ?_
  decide +kernel

theorem step18925 : Forces 13 101 8 [1,0,0,5,7,0,6,4,0,3,0,2] [] Required := by
  refine priced 10004 [(264,p 0x64c5a8c98940c49ca9062883107962882),(88,p 0x64c5a8c96940a49c89062883107962882),(264,p 0x64c5a8c96940a49c89062883106962882),(35,p 0x64c5a8c96940a49c88e62863105962882),(353,p 0x64c5a8c94940a49c88e62863105962882),(633,p 0x3262d418c60a1082)] ?_
  decide +kernel

theorem step18926 : Forces 13 101 8 [1,0,0,5,0,7,6,4,0,3,0,2] [] Required := by
  refine priced 10001 [(635,p 0x64c5a8c98940b49c524c4482906962882),(198,p 0x19316a2a52503c62904922082),(119,p 0x19316a2a4a503c62904922082),(199,p 0x19316a2a4a503462904922082),(555,p 0x64c5a838a1082)] ?_
  decide +kernel

theorem step18927 : Forces 13 101 8 [1,0,0,5,0,0,6,4,7,3,0,2] [] Required := by
  refine collision 6 8 8 10 10 ?_
  decide +kernel

theorem step18928 : Forces 13 101 8 [1,0,0,5,0,0,6,4,0,3,7,2] [] Required := by
  refine collision 6 8 9 11 10 ?_
  decide +kernel

theorem step8722 : Forces 13 101 7 [1,0,0,5,0,0,6,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step18922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18923⟩, step18924⟩, True.intro⟩, step18925⟩, step18926⟩, True.intro⟩, True.intro⟩, step18927⟩, True.intro⟩, step18928⟩, True.intro⟩
  decide +kernel

theorem step8723 : Forces 13 101 7 [1,0,0,5,0,0,0,4,6,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04d34472905962882),(1,p 0x64c5a862d24d13c62904922082),(1,p 0x3262d444f34529038e1882)] ?_
  decide +kernel

theorem step18929 : Forces 13 101 8 [1,0,0,5,0,0,0,4,0,3,6,2] [7] Required := by
  refine priced 18 [(1,p 0x3262504d34472905962882),(1,p 0x324a504d13c62904922082),(1,p 0x264a5044f34529038e1882)] ?_
  decide +kernel

theorem step18930 : Forces 13 101 8 [1,7,0,5,0,0,0,4,0,3,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step18931 : Forces 13 101 8 [1,0,7,5,0,0,0,4,0,3,6,2] [] Required := by
  refine priced 10001 [(256,p 0x193128328a2414818a3162882),(129,p 0x1931282a8a2414818a3122082),(384,p 0x1931282289a314814a3122082),(641,p 0x1529282289a314814a3122082),(513,p 0x44f14a50a1082)] ?_
  decide +kernel

theorem step18932 : Forces 13 101 8 [1,0,0,5,7,0,0,4,0,3,6,2] [] Required := by
  refine priced 10 [(1,p 0x1931282a89062883106962882)] ?_
  decide +kernel

theorem step147450 : Forces 13 101 11 [1,0,0,5,0,7,0,4,0,3,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step147451 : Forces 13 101 11 [1,10,0,5,0,7,0,4,0,3,6,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step147452 : Forces 13 101 11 [1,0,10,5,0,7,0,4,0,3,6,2] [] Required := by
  refine priced 10000 [(323,p 0xc98941520e622394818a3122082),(967,p 0xc96941120e61e314814a3122082),(1129,p 0x41ce14a50a1082)] ?_
  decide +kernel

theorem step147453 : Forces 13 101 11 [1,0,0,5,10,7,0,4,0,3,6,2] [] Required := by
  refine priced 10004 [(198,p 0xc98941524e610728839079a3082),(495,p 0xc98941524e61072883906962882),(198,p 0xc98941520e61072883906962882),(50,p 0x3262504483986962882)] ?_
  decide +kernel

theorem step147454 : Forces 13 101 11 [1,0,0,5,0,7,10,4,0,3,6,2] [] Required := by
  refine priced 10004 [(870,p 0xc98940a49c4a4c4482906922082),(434,p 0x4a5234529048a1082),(1957,p 0x38a1082)] ?_
  decide +kernel

theorem step147455 : Forces 13 101 11 [1,0,0,5,0,7,0,4,10,3,6,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step86162 : Forces 13 101 10 [1,0,0,5,0,7,0,4,0,3,6,2] [] Required := by
  refine splitGap ?_ step147450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147451⟩, step147452⟩, True.intro⟩, step147453⟩, True.intro⟩, step147454⟩, True.intro⟩, step147455⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41709 : Forces 13 101 9 [1,0,0,5,0,7,0,4,0,3,6,2] [] Required := by
  refine advance 9 11 ?_ step86162
  decide +kernel

theorem step18933 : Forces 13 101 8 [1,0,0,5,0,7,0,4,0,3,6,2] [] Required := by
  refine advance 10 12 ?_ step41709
  decide +kernel

theorem step18934 : Forces 13 101 8 [1,0,0,5,0,0,7,4,0,3,6,2] [] Required := by
  refine collision 6 8 9 12 11 ?_
  decide +kernel

theorem step18935 : Forces 13 101 8 [1,0,0,5,0,0,0,4,7,3,6,2] [] Required := by
  refine collision 7 9 9 12 11 ?_
  decide +kernel

theorem step8724 : Forces 13 101 7 [1,0,0,5,0,0,0,4,0,3,6,2] [] Required := by
  refine splitGap ?_ step18929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18930⟩, step18931⟩, True.intro⟩, step18932⟩, step18933⟩, step18934⟩, True.intro⟩, step18935⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3293 : Forces 13 101 6 [1,0,0,5,0,0,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step8717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8718⟩, step8719⟩, True.intro⟩, step8720⟩, step8721⟩, step8722⟩, True.intro⟩, step8723⟩, True.intro⟩, step8724⟩, True.intro⟩
  decide +kernel

end Pure13L101
