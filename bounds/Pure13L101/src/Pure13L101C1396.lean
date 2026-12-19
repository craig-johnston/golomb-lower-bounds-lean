import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8294 : Forces 13 101 7 [1,0,0,0,0,5,0,3,0,4,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939889e5962882),(1,p 0x19316a324a504c839879a4922082),(1,p 0x19316a264a5044739869638e1882)] ?_
  decide +kernel

theorem step39703 : Forces 13 101 9 [1,6,0,0,0,5,0,3,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step82717 : Forces 13 101 10 [1,6,8,0,0,5,0,3,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step82718 : Forces 13 101 10 [1,6,8,9,0,5,0,3,0,4,0,2] [] Required := by
  refine priced 10001 [(476,p 0xc98b51529282641cc3462902946),(1429,p 0xc98b51529282241cc3462902946),(476,p 0x19316a2a5250448398294a)] ?_
  decide +kernel

theorem step82719 : Forces 13 101 10 [1,6,8,0,9,5,0,3,0,4,0,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step82720 : Forces 13 101 10 [1,6,8,0,0,5,9,3,0,4,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step82721 : Forces 13 101 10 [1,6,8,0,0,5,0,3,9,4,0,2] [] Required := by
  refine priced 10002 [(455,p 0x3262d4316918b41528e62268c41862083102),(454,p 0x3262d4316918b41524e61e68a41842082102),(455,p 0x3262d44483986922106),(454,p 0x316b1a2108)] ?_
  decide +kernel

theorem step82722 : Forces 13 101 10 [1,6,8,0,0,5,0,3,0,4,9,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step39704 : Forces 13 101 9 [1,6,8,0,0,5,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step82717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82718⟩, step82719⟩, True.intro⟩, step82720⟩, True.intro⟩, step82721⟩, True.intro⟩, step82722⟩, True.intro⟩
  decide +kernel

theorem step82723 : Forces 13 101 10 [1,6,0,8,0,5,0,3,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step82724 : Forces 13 101 10 [1,6,9,8,0,5,0,3,0,4,0,2] [] Required := by
  refine priced 10001 [(476,p 0xc98b51529282641cc3462902946),(1429,p 0xc98b51529282241cc3462902946),(476,p 0x19316a2a5250448398294a)] ?_
  decide +kernel

theorem step82725 : Forces 13 101 10 [1,6,0,8,9,5,0,3,0,4,0,2] [] Required := by
  refine priced 10000 [(455,p 0x3262d464c4a0a92730839441c834618830c2),(454,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step143494 : Forces 13 101 11 [1,6,0,8,0,5,9,3,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step143495 : Forces 13 101 11 [1,6,10,8,0,5,9,3,0,4,0,2] [] Required := by
  refine collision 0 3 5 8 17 ?_
  decide +kernel

theorem step143496 : Forces 13 101 11 [1,6,0,8,10,5,9,3,0,4,0,2] [] Required := by
  refine priced 84 [(3,p 0x64c5a8c98940b49c524c34518828c2),(3,p 0x64c5a8c98940a49c4a4c34518828c2),(4,p 0x19316a2a4a5024418820c2)] ?_
  decide +kernel

theorem step143497 : Forces 13 101 11 [1,6,0,8,0,5,9,3,10,4,0,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step143498 : Forces 13 101 11 [1,6,0,8,0,5,9,3,0,4,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step82726 : Forces 13 101 10 [1,6,0,8,0,5,9,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step143494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143495⟩, True.intro⟩, step143496⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143497⟩, True.intro⟩, step143498⟩, True.intro⟩
  decide +kernel

theorem step82727 : Forces 13 101 10 [1,6,0,8,0,5,0,3,9,4,0,2] [] Required := by
  refine priced 84 [(1,p 0x3262d4316918b41930e62a494834518828c2),(5,p 0x3262d4316918b41524e622314834518828c2),(4,p 0x3262d4316918b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step143499 : Forces 13 101 11 [1,6,0,8,0,5,0,3,0,4,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step143500 : Forces 13 101 11 [1,6,10,8,0,5,0,3,0,4,9,2] [] Required := by
  refine priced 4 [(1,p 0xa94941120e61a3148)] ?_
  decide +kernel

theorem step143501 : Forces 13 101 11 [1,6,0,8,10,5,0,3,0,4,9,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step143502 : Forces 13 101 11 [1,6,0,8,0,5,10,3,0,4,9,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step143503 : Forces 13 101 11 [1,6,0,8,0,5,0,3,10,4,9,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step82728 : Forces 13 101 10 [1,6,0,8,0,5,0,3,0,4,9,2] [] Required := by
  refine splitGap ?_ step143499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143500⟩, True.intro⟩, step143501⟩, True.intro⟩, step143502⟩, True.intro⟩, step143503⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39705 : Forces 13 101 9 [1,6,0,8,0,5,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step82723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82724⟩, True.intro⟩, step82725⟩, True.intro⟩, step82726⟩, True.intro⟩, step82727⟩, True.intro⟩, step82728⟩, True.intro⟩
  decide +kernel

theorem step82729 : Forces 13 101 10 [1,6,0,0,8,5,0,3,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step143504 : Forces 13 101 11 [1,6,9,0,8,5,0,3,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step143505 : Forces 13 101 11 [1,6,9,10,8,5,0,3,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step143506 : Forces 13 101 11 [1,6,9,0,8,5,10,3,0,4,0,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step143507 : Forces 13 101 11 [1,6,9,0,8,5,0,3,10,4,0,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step143508 : Forces 13 101 11 [1,6,9,0,8,5,0,3,0,4,10,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step82730 : Forces 13 101 10 [1,6,9,0,8,5,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step143504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143505⟩, True.intro⟩, True.intro⟩, step143506⟩, True.intro⟩, step143507⟩, True.intro⟩, step143508⟩, True.intro⟩
  decide +kernel

theorem step82731 : Forces 13 101 10 [1,6,0,9,8,5,0,3,0,4,0,2] [] Required := by
  refine priced 10000 [(455,p 0x3262d464c4a0a92730839441c834618830c2),(454,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step82732 : Forces 13 101 10 [1,6,0,0,8,5,9,3,0,4,0,2] [] Required := by
  refine priced 10001 [(588,p 0xc98b515292812938d24418820c2),(1177,p 0xc98b515292812938d24318818c2),(588,p 0x64c5a8992940b1c318818c2),(588,p 0xb5ac2108)] ?_
  decide +kernel

theorem step82733 : Forces 13 101 10 [1,6,0,0,8,5,0,3,9,4,0,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step82734 : Forces 13 101 10 [1,6,0,0,8,5,0,3,0,4,9,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step39706 : Forces 13 101 9 [1,6,0,0,8,5,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step82729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82730⟩, step82731⟩, True.intro⟩, True.intro⟩, step82732⟩, True.intro⟩, step82733⟩, True.intro⟩, step82734⟩, True.intro⟩
  decide +kernel

theorem step82735 : Forces 13 101 10 [1,6,0,0,0,5,8,3,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step82736 : Forces 13 101 10 [1,6,9,0,0,5,8,3,0,4,0,2] [] Required := by
  refine collision 0 3 5 8 16 ?_
  decide +kernel

theorem step143509 : Forces 13 101 11 [1,6,0,9,0,5,8,3,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step143510 : Forces 13 101 11 [1,6,10,9,0,5,8,3,0,4,0,2] [] Required := by
  refine collision 1 3 5 8 16 ?_
  decide +kernel

theorem step143511 : Forces 13 101 11 [1,6,0,9,10,5,8,3,0,4,0,2] [] Required := by
  refine priced 84 [(3,p 0x64c5a8c98940b49c524c34518828c2),(3,p 0x64c5a8c98940a49c4a4c34518828c2),(4,p 0x19316a2a4a5024418820c2)] ?_
  decide +kernel

theorem step143512 : Forces 13 101 11 [1,6,0,9,0,5,8,3,10,4,0,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step143513 : Forces 13 101 11 [1,6,0,9,0,5,8,3,0,4,10,2] [] Required := by
  refine collision 5 8 9 12 16 ?_
  decide +kernel

theorem step82737 : Forces 13 101 10 [1,6,0,9,0,5,8,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step143509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143510⟩, True.intro⟩, step143511⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143512⟩, True.intro⟩, step143513⟩, True.intro⟩
  decide +kernel

theorem step82738 : Forces 13 101 10 [1,6,0,0,9,5,8,3,0,4,0,2] [] Required := by
  refine priced 10001 [(588,p 0xc98b515292812938d24418820c2),(1177,p 0xc98b515292812938d24318818c2),(588,p 0x64c5a8992940b1c318818c2),(588,p 0xb5ac2108)] ?_
  decide +kernel

theorem step82739 : Forces 13 101 10 [1,6,0,0,0,5,8,3,9,4,0,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step82740 : Forces 13 101 10 [1,6,0,0,0,5,8,3,0,4,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step39707 : Forces 13 101 9 [1,6,0,0,0,5,8,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step82735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82736⟩, step82737⟩, step82738⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82739⟩, True.intro⟩, step82740⟩, True.intro⟩
  decide +kernel

theorem step39708 : Forces 13 101 9 [1,6,0,0,0,5,0,3,8,4,0,2] [] Required := by
  refine priced 10001 [(104,p 0x64c5a862d231682a51cc4cd34518828c2),(313,p 0x64c5a862d231682a49cc44d34518828c2),(104,p 0x64c5a862d231682a49cc44d2c418820c2),(729,p 0x64c5a862d231682649cc3cd2c418820c2)] ?_
  decide +kernel

theorem step82741 : Forces 13 101 10 [1,6,0,0,0,5,0,3,0,4,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step221372 : Forces 13 101 12 [1,6,9,0,0,5,0,3,0,4,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step221373 : Forces 13 101 12 [1,6,9,11,0,5,0,3,0,4,8,2] [] Required := by
  refine priced 8 [(1,p 0xb94941120e61a3148),(1,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step221374 : Forces 13 101 12 [1,6,9,0,11,5,0,3,0,4,8,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step221375 : Forces 13 101 12 [1,6,9,0,0,5,11,3,0,4,8,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step221376 : Forces 13 101 12 [1,6,9,0,0,5,0,3,11,4,8,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step143514 : Forces 13 101 11 [1,6,9,0,0,5,0,3,0,4,8,2] [] Required := by
  refine splitGap ?_ step221372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step221373⟩, step221374⟩, True.intro⟩, step221375⟩, True.intro⟩, step221376⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82742 : Forces 13 101 10 [1,6,9,0,0,5,0,3,0,4,8,2] [] Required := by
  refine advance 10 12 ?_ step143514
  decide +kernel

theorem step221377 : Forces 13 101 12 [1,6,0,9,0,5,0,3,0,4,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step221378 : Forces 13 101 12 [1,6,11,9,0,5,0,3,0,4,8,2] [] Required := by
  refine priced 8 [(1,p 0xb94941120e61a3148),(1,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step385039 : Forces 13 101 14 [1,6,0,9,11,5,0,3,0,4,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step385040 : Forces 13 101 14 [1,6,13,9,11,5,0,3,0,4,8,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step385041 : Forces 13 101 14 [1,6,0,9,11,5,13,3,0,4,8,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step385042 : Forces 13 101 14 [1,6,0,9,11,5,0,3,13,4,8,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step314616 : Forces 13 101 13 [1,6,0,9,11,5,0,3,0,4,8,2] [] Required := by
  refine splitGap ?_ step385039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385040⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385041⟩, True.intro⟩, step385042⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221379 : Forces 13 101 12 [1,6,0,9,11,5,0,3,0,4,8,2] [] Required := by
  refine advance 9 11 ?_ step314616
  decide +kernel

theorem step221380 : Forces 13 101 12 [1,6,0,9,0,5,11,3,0,4,8,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step221381 : Forces 13 101 12 [1,6,0,9,0,5,0,3,11,4,8,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step143515 : Forces 13 101 11 [1,6,0,9,0,5,0,3,0,4,8,2] [] Required := by
  refine splitGap ?_ step221377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221378⟩, True.intro⟩, step221379⟩, True.intro⟩, step221380⟩, True.intro⟩, step221381⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82743 : Forces 13 101 10 [1,6,0,9,0,5,0,3,0,4,8,2] [] Required := by
  refine advance 10 12 ?_ step143515
  decide +kernel

theorem step82744 : Forces 13 101 10 [1,6,0,0,9,5,0,3,0,4,8,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step82745 : Forces 13 101 10 [1,6,0,0,0,5,9,3,0,4,8,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step82746 : Forces 13 101 10 [1,6,0,0,0,5,0,3,9,4,8,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step39709 : Forces 13 101 9 [1,6,0,0,0,5,0,3,0,4,8,2] [] Required := by
  refine splitGap ?_ step82741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82742⟩, step82743⟩, step82744⟩, True.intro⟩, step82745⟩, True.intro⟩, step82746⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17904 : Forces 13 101 8 [1,6,0,0,0,5,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step39703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39704⟩, step39705⟩, step39706⟩, True.intro⟩, step39707⟩, True.intro⟩, step39708⟩, True.intro⟩, step39709⟩, True.intro⟩
  decide +kernel

theorem step8295 : Forces 13 101 7 [1,6,0,0,0,5,0,3,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step17904
  decide +kernel

theorem step17905 : Forces 13 101 8 [1,0,6,0,0,5,0,3,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f1483162882),(1,p 0xc98b51925282641cc3cd1083122082),(1,p 0x3262d44c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step82747 : Forces 13 101 10 [1,7,6,0,0,5,0,3,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step82748 : Forces 13 101 10 [1,7,6,9,0,5,0,3,0,4,0,2] [] Required := by
  refine priced 10001 [(476,p 0xc98b51529282641cc3462902946),(1429,p 0xc98b51529282241cc3462902946),(476,p 0x19316a2a5250448398294a)] ?_
  decide +kernel

theorem step82749 : Forces 13 101 10 [1,7,6,0,9,5,0,3,0,4,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step82750 : Forces 13 101 10 [1,7,6,0,0,5,9,3,0,4,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step82751 : Forces 13 101 10 [1,7,6,0,0,5,0,3,9,4,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step82752 : Forces 13 101 10 [1,7,6,0,0,5,0,3,0,4,9,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step39710 : Forces 13 101 9 [1,7,6,0,0,5,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step82747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82748⟩, step82749⟩, True.intro⟩, step82750⟩, True.intro⟩, step82751⟩, True.intro⟩, step82752⟩, True.intro⟩
  decide +kernel

theorem step17906 : Forces 13 101 8 [1,7,6,0,0,5,0,3,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step39710
  decide +kernel

theorem step17907 : Forces 13 101 8 [1,0,6,7,0,5,0,3,0,4,0,2] [] Required := by
  refine priced 10002 [(204,p 0x64c5a8c98941930e622414820a31a3082),(102,p 0x64c5a8c98941524e622314818a3122082),(510,p 0x64c5a8b94941120e61e314814a3122082),(204,p 0x3262d45ca4a0890730d18a4122082),(511,p 0x3262d454a4a0890730d18a4122082)] ?_
  decide +kernel

theorem step39711 : Forces 13 101 9 [1,0,6,0,7,5,0,3,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step143516 : Forces 13 101 11 [1,8,6,0,7,5,0,3,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step143517 : Forces 13 101 11 [1,8,6,10,7,5,0,3,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step143518 : Forces 13 101 11 [1,8,6,0,7,5,10,3,0,4,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step143519 : Forces 13 101 11 [1,8,6,0,7,5,0,3,10,4,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step143520 : Forces 13 101 11 [1,8,6,0,7,5,0,3,0,4,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step82753 : Forces 13 101 10 [1,8,6,0,7,5,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step143516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143517⟩, True.intro⟩, True.intro⟩, step143518⟩, True.intro⟩, step143519⟩, True.intro⟩, step143520⟩, True.intro⟩
  decide +kernel

theorem step39712 : Forces 13 101 9 [1,8,6,0,7,5,0,3,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step82753
  decide +kernel

theorem step39713 : Forces 13 101 9 [1,0,6,8,7,5,0,3,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step39714 : Forces 13 101 9 [1,0,6,0,7,5,8,3,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step39715 : Forces 13 101 9 [1,0,6,0,7,5,0,3,8,4,0,2] [] Required := by
  refine collision 4 6 8 10 12 ?_
  decide +kernel

theorem step39716 : Forces 13 101 9 [1,0,6,0,7,5,0,3,0,4,8,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step17908 : Forces 13 101 8 [1,0,6,0,7,5,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step39711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39712⟩, True.intro⟩, step39713⟩, True.intro⟩, True.intro⟩, step39714⟩, True.intro⟩, step39715⟩, True.intro⟩, step39716⟩, True.intro⟩
  decide +kernel

theorem step17909 : Forces 13 101 8 [1,0,6,0,0,5,7,3,0,4,0,2] [] Required := by
  refine priced 10000 [(372,p 0x64c5a8c98940c49c624c4d120831a3082),(27,p 0x64c5a8c98940a49c524c44d1483122082),(399,p 0x64c5a8a94940a49c4a4c44b1083122082),(279,p 0x19316a264a5034b10830e1882),(372,p 0x3262d42c910830e1882),(280,p 0xc98b50b10840e1882)] ?_
  decide +kernel

theorem step17910 : Forces 13 101 8 [1,0,6,0,0,5,0,3,7,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f1483162882),(1,p 0x3262d431692641cc3cd1083122082),(1,p 0x64c5a888e730d14840e1882)] ?_
  decide +kernel

theorem step39717 : Forces 13 101 9 [1,0,6,0,0,5,0,3,0,4,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step39718 : Forces 13 101 9 [1,8,6,0,0,5,0,3,0,4,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step39719 : Forces 13 101 9 [1,0,6,8,0,5,0,3,0,4,7,2] [] Required := by
  refine priced 10000 [(857,p 0xc98941320e622314818a3122082),(357,p 0xa94941120e61a314814a3122082),(72,p 0x54a4a0890730d14a4122082),(571,p 0x25292241cc18a50e1882)] ?_
  decide +kernel

theorem step39720 : Forces 13 101 9 [1,0,6,0,8,5,0,3,0,4,7,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step39721 : Forces 13 101 9 [1,0,6,0,0,5,8,3,0,4,7,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step39722 : Forces 13 101 9 [1,0,6,0,0,5,0,3,8,4,7,2] [] Required := by
  refine collision 7 9 9 11 11 ?_
  decide +kernel

theorem step17911 : Forces 13 101 8 [1,0,6,0,0,5,0,3,0,4,7,2] [] Required := by
  refine splitGap ?_ step39717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39718⟩, True.intro⟩, step39719⟩, step39720⟩, True.intro⟩, step39721⟩, True.intro⟩, step39722⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8296 : Forces 13 101 7 [1,0,6,0,0,5,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step17905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17906⟩, True.intro⟩, step17907⟩, step17908⟩, True.intro⟩, step17909⟩, True.intro⟩, step17910⟩, True.intro⟩, step17911⟩, True.intro⟩
  decide +kernel

theorem step17912 : Forces 13 101 8 [1,0,0,6,0,5,0,3,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc4472905962882),(1,p 0xc98b51925282641cc3c62904922082),(1,p 0xc98b51325282239cc34529038e1882)] ?_
  decide +kernel

theorem step82754 : Forces 13 101 10 [1,7,0,6,0,5,0,3,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step82755 : Forces 13 101 10 [1,7,9,6,0,5,0,3,0,4,0,2] [] Required := by
  refine priced 10001 [(476,p 0xc98b51529282641cc3462902946),(1429,p 0xc98b51529282241cc3462902946),(476,p 0x19316a2a5250448398294a)] ?_
  decide +kernel

theorem step82756 : Forces 13 101 10 [1,7,0,6,9,5,0,3,0,4,0,2] [] Required := by
  refine priced 10000 [(455,p 0x3262d464c4a0a92730839441c834618830c2),(454,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step143521 : Forces 13 101 11 [1,7,0,6,0,5,9,3,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step143522 : Forces 13 101 11 [1,7,10,6,0,5,9,3,0,4,0,2] [] Required := by
  refine collision 1 3 5 8 17 ?_
  decide +kernel

theorem step143523 : Forces 13 101 11 [1,7,0,6,10,5,9,3,0,4,0,2] [] Required := by
  refine priced 84 [(3,p 0x64c5a8c98940b49c524c34518828c2),(3,p 0x64c5a8c98940a49c4a4c34518828c2),(4,p 0x19316a2a4a5024418820c2)] ?_
  decide +kernel

theorem step143524 : Forces 13 101 11 [1,7,0,6,0,5,9,3,10,4,0,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step143525 : Forces 13 101 11 [1,7,0,6,0,5,9,3,0,4,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step82757 : Forces 13 101 10 [1,7,0,6,0,5,9,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step143521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143522⟩, True.intro⟩, step143523⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143524⟩, True.intro⟩, step143525⟩, True.intro⟩
  decide +kernel

theorem step82758 : Forces 13 101 10 [1,7,0,6,0,5,0,3,9,4,0,2] [] Required := by
  refine priced 84 [(1,p 0x3262d4316918b41930e62a494834518828c2),(5,p 0x3262d4316918b41524e622314834518828c2),(4,p 0x3262d4316918b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step143526 : Forces 13 101 11 [1,7,0,6,0,5,0,3,0,4,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step143527 : Forces 13 101 11 [1,7,10,6,0,5,0,3,0,4,9,2] [] Required := by
  refine priced 4 [(1,p 0xa94941120e61a3148)] ?_
  decide +kernel

theorem step143528 : Forces 13 101 11 [1,7,0,6,10,5,0,3,0,4,9,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step143529 : Forces 13 101 11 [1,7,0,6,0,5,10,3,0,4,9,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step143530 : Forces 13 101 11 [1,7,0,6,0,5,0,3,10,4,9,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step82759 : Forces 13 101 10 [1,7,0,6,0,5,0,3,0,4,9,2] [] Required := by
  refine splitGap ?_ step143526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143527⟩, True.intro⟩, step143528⟩, True.intro⟩, step143529⟩, True.intro⟩, step143530⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39723 : Forces 13 101 9 [1,7,0,6,0,5,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step82754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82755⟩, True.intro⟩, step82756⟩, True.intro⟩, step82757⟩, True.intro⟩, step82758⟩, True.intro⟩, step82759⟩, True.intro⟩
  decide +kernel

theorem step17913 : Forces 13 101 8 [1,7,0,6,0,5,0,3,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step39723
  decide +kernel

theorem step17914 : Forces 13 101 8 [1,0,7,6,0,5,0,3,0,4,0,2] [] Required := by
  refine priced 10002 [(204,p 0x64c5a8c98941930e622414820a31a3082),(102,p 0x64c5a8c98941524e622314818a3122082),(510,p 0x64c5a8b94941120e61e314814a3122082),(204,p 0x3262d45ca4a0890730d18a4122082),(511,p 0x3262d454a4a0890730d18a4122082)] ?_
  decide +kernel

theorem step17915 : Forces 13 101 8 [1,0,0,6,7,5,0,3,0,4,0,2] [] Required := by
  refine priced 9999 [(667,p 0x64c5a8c98941528e612728839069a3082),(166,p 0x64c5a8c98941120e610728839069a3082),(834,p 0x316b0a1082)] ?_
  decide +kernel

theorem step17916 : Forces 13 101 8 [1,0,0,6,0,5,7,3,0,4,0,2] [] Required := by
  refine priced 10002 [(450,p 0x64c5a8c98940c49c5a4c44829079a3082),(181,p 0x64c5a8c98940a49c524c4482906922082),(360,p 0x19316a2a4a503462904922082),(541,p 0x64c5a838a1082)] ?_
  decide +kernel

theorem step17917 : Forces 13 101 8 [1,0,0,6,0,5,0,3,7,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc4472905962882),(1,p 0x3262d431692641cc3c62904922082),(1,p 0x19316a2239cc34529038e1882)] ?_
  decide +kernel

theorem step39724 : Forces 13 101 9 [1,0,0,6,0,5,0,3,0,4,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step39725 : Forces 13 101 9 [1,8,0,6,0,5,0,3,0,4,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step39726 : Forces 13 101 9 [1,0,8,6,0,5,0,3,0,4,7,2] [] Required := by
  refine priced 40 [(1,p 0xc9894192ce622414820a31a3082),(1,p 0xc98941320e622314818a3122082),(4,p 0x54a4a0890730d18a4122082)] ?_
  decide +kernel

theorem step39727 : Forces 13 101 9 [1,0,0,6,8,5,0,3,0,4,7,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step39728 : Forces 13 101 9 [1,0,0,6,0,5,8,3,0,4,7,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step39729 : Forces 13 101 9 [1,0,0,6,0,5,0,3,8,4,7,2] [] Required := by
  refine collision 7 9 9 11 11 ?_
  decide +kernel

theorem step17918 : Forces 13 101 8 [1,0,0,6,0,5,0,3,0,4,7,2] [] Required := by
  refine splitGap ?_ step39724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39725⟩, step39726⟩, True.intro⟩, step39727⟩, True.intro⟩, step39728⟩, True.intro⟩, step39729⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8297 : Forces 13 101 7 [1,0,0,6,0,5,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step17912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17913⟩, step17914⟩, True.intro⟩, step17915⟩, True.intro⟩, step17916⟩, True.intro⟩, step17917⟩, True.intro⟩, step17918⟩, True.intro⟩
  decide +kernel

theorem step17919 : Forces 13 101 8 [1,0,0,0,6,5,0,3,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc20e51e5962882),(1,p 0xc98b51925282641cc1ce51a4922082),(1,p 0x64c5a899294111ce61638e1882)] ?_
  decide +kernel

theorem step82760 : Forces 13 101 10 [1,7,0,0,6,5,0,3,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step143531 : Forces 13 101 11 [1,7,9,0,6,5,0,3,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step143532 : Forces 13 101 11 [1,7,9,10,6,5,0,3,0,4,0,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step143533 : Forces 13 101 11 [1,7,9,0,6,5,10,3,0,4,0,2] [] Required := by
  refine priced 40 [(3,p 0x64c5a8a94940949c68a41842082102),(6,p 0xc98b5152928162106),(1,p 0xc98b5094a42108)] ?_
  decide +kernel

theorem step143534 : Forces 13 101 11 [1,7,9,0,6,5,0,3,10,4,0,2] [] Required := by
  refine collision 0 3 7 10 17 ?_
  decide +kernel

theorem step143535 : Forces 13 101 11 [1,7,9,0,6,5,0,3,0,4,10,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step82761 : Forces 13 101 10 [1,7,9,0,6,5,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step143531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143532⟩, True.intro⟩, True.intro⟩, step143533⟩, True.intro⟩, step143534⟩, True.intro⟩, step143535⟩, True.intro⟩
  decide +kernel

theorem step82762 : Forces 13 101 10 [1,7,0,9,6,5,0,3,0,4,0,2] [] Required := by
  refine priced 10000 [(455,p 0x3262d464c4a0a92730839441c834618830c2),(454,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step82763 : Forces 13 101 10 [1,7,0,0,6,5,9,3,0,4,0,2] [] Required := by
  refine priced 10001 [(588,p 0xc98b515292812938d24418820c2),(1177,p 0xc98b515292812938d24318818c2),(588,p 0x64c5a8992940b1c318818c2),(588,p 0xb5ac2108)] ?_
  decide +kernel

theorem step82764 : Forces 13 101 10 [1,7,0,0,6,5,0,3,9,4,0,2] [] Required := by
  refine priced 9999 [(444,p 0x3262d4316918b41524e610728d34618830c2),(667,p 0x3262d4316918b41524e610728d2c418820c2)] ?_
  decide +kernel

theorem step82765 : Forces 13 101 10 [1,7,0,0,6,5,0,3,0,4,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step39730 : Forces 13 101 9 [1,7,0,0,6,5,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step82760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82761⟩, step82762⟩, True.intro⟩, True.intro⟩, step82763⟩, True.intro⟩, step82764⟩, True.intro⟩, step82765⟩, True.intro⟩
  decide +kernel

theorem step17920 : Forces 13 101 8 [1,7,0,0,6,5,0,3,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step39730
  decide +kernel

theorem step39731 : Forces 13 101 9 [1,0,7,0,6,5,0,3,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step143536 : Forces 13 101 11 [1,8,7,0,6,5,0,3,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step143537 : Forces 13 101 11 [1,8,7,10,6,5,0,3,0,4,0,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step143538 : Forces 13 101 11 [1,8,7,0,6,5,10,3,0,4,0,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step143539 : Forces 13 101 11 [1,8,7,0,6,5,0,3,10,4,0,2] [] Required := by
  refine priced 9998 [(238,p 0x19316a18b48c5a0a94730939468c41862083102),(476,p 0x19316a18b48c5a0a94730939468c41852082902),(238,p 0x19316a18b48c5a0a92730839468c41852082902),(1191,p 0x62d6)] ?_
  decide +kernel

theorem step143540 : Forces 13 101 11 [1,8,7,0,6,5,0,3,0,4,10,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step82766 : Forces 13 101 10 [1,8,7,0,6,5,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step143536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143537⟩, True.intro⟩, True.intro⟩, step143538⟩, True.intro⟩, step143539⟩, True.intro⟩, step143540⟩, True.intro⟩
  decide +kernel

theorem step39732 : Forces 13 101 9 [1,8,7,0,6,5,0,3,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step82766
  decide +kernel

theorem step39733 : Forces 13 101 9 [1,0,7,8,6,5,0,3,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step39734 : Forces 13 101 9 [1,0,7,0,6,5,8,3,0,4,0,2] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step39735 : Forces 13 101 9 [1,0,7,0,6,5,0,3,8,4,0,2] [] Required := by
  refine collision 4 6 7 9 11 ?_
  decide +kernel

theorem step82767 : Forces 13 101 10 [1,0,7,0,6,5,0,3,0,4,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step82768 : Forces 13 101 10 [1,9,7,0,6,5,0,3,0,4,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step82769 : Forces 13 101 10 [1,0,7,9,6,5,0,3,0,4,8,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step82770 : Forces 13 101 10 [1,0,7,0,6,5,9,3,0,4,8,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step82771 : Forces 13 101 10 [1,0,7,0,6,5,0,3,9,4,8,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step39736 : Forces 13 101 9 [1,0,7,0,6,5,0,3,0,4,8,2] [] Required := by
  refine splitGap ?_ step82767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82768⟩, True.intro⟩, step82769⟩, True.intro⟩, True.intro⟩, step82770⟩, True.intro⟩, step82771⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17921 : Forces 13 101 8 [1,0,7,0,6,5,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step39731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39732⟩, True.intro⟩, step39733⟩, True.intro⟩, True.intro⟩, step39734⟩, True.intro⟩, step39735⟩, True.intro⟩, step39736⟩, True.intro⟩
  decide +kernel

theorem step17922 : Forces 13 101 8 [1,0,0,7,6,5,0,3,0,4,0,2] [] Required := by
  refine priced 9999 [(667,p 0x64c5a8c98941528e612728839069a3082),(166,p 0x64c5a8c98941120e610728839069a3082),(834,p 0x316b0a1082)] ?_
  decide +kernel

theorem step17923 : Forces 13 101 8 [1,0,0,0,6,5,7,3,0,4,0,2] [] Required := by
  refine priced 10000 [(833,p 0x3262d464c4a04a4e25261e5962882),(834,p 0xc98b51325281638e1882)] ?_
  decide +kernel

theorem step17924 : Forces 13 101 8 [1,0,0,0,6,5,0,3,7,4,0,2] [] Required := by
  refine collision 4 6 8 10 11 ?_
  decide +kernel

theorem step17925 : Forces 13 101 8 [1,0,0,0,6,5,0,3,0,4,7,2] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step8298 : Forces 13 101 7 [1,0,0,0,6,5,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step17919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17920⟩, step17921⟩, step17922⟩, True.intro⟩, True.intro⟩, step17923⟩, True.intro⟩, step17924⟩, True.intro⟩, step17925⟩, True.intro⟩
  decide +kernel

theorem step8299 : Forces 13 101 7 [1,0,0,0,0,5,6,3,0,4,0,2] [] Required := by
  refine priced 10003 [(313,p 0xc98b519312818938c4988a289a3082),(312,p 0xc98b519312814938a4988a26922082),(313,p 0x3262d44c94a069648e1882),(312,p 0x3262d44c94a069638e1882),(312,p 0x19316a1238e1882)] ?_
  decide +kernel

theorem step8300 : Forces 13 101 7 [1,0,0,0,0,5,0,3,6,4,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c939889e5962882),(1,p 0x64c5a862d24c839879a4922082),(1,p 0x3262d444739869638e1882)] ?_
  decide +kernel

theorem step17926 : Forces 13 101 8 [1,0,0,0,0,5,0,3,0,4,6,2] [7] Required := by
  refine priced 18 [(1,p 0x3262504c939889e5962882),(1,p 0x324a504c839879a4922082),(1,p 0x264a5044739869638e1882)] ?_
  decide +kernel

theorem step17927 : Forces 13 101 8 [1,7,0,0,0,5,0,3,0,4,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step82772 : Forces 13 101 10 [1,0,7,0,0,5,0,3,0,4,6,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step82773 : Forces 13 101 10 [1,9,7,0,0,5,0,3,0,4,6,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step221382 : Forces 13 101 12 [1,0,7,9,0,5,0,3,0,4,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step221383 : Forces 13 101 12 [1,11,7,9,0,5,0,3,0,4,6,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step221384 : Forces 13 101 12 [1,0,7,9,11,5,0,3,0,4,6,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step221385 : Forces 13 101 12 [1,0,7,9,0,5,11,3,0,4,6,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step221386 : Forces 13 101 12 [1,0,7,9,0,5,0,3,11,4,6,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step143541 : Forces 13 101 11 [1,0,7,9,0,5,0,3,0,4,6,2] [] Required := by
  refine splitGap ?_ step221382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step221383⟩, True.intro⟩, True.intro⟩, step221384⟩, True.intro⟩, step221385⟩, True.intro⟩, step221386⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82774 : Forces 13 101 10 [1,0,7,9,0,5,0,3,0,4,6,2] [] Required := by
  refine advance 9 11 ?_ step143541
  decide +kernel

theorem step221387 : Forces 13 101 12 [1,0,7,0,9,5,0,3,0,4,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step221388 : Forces 13 101 12 [1,11,7,0,9,5,0,3,0,4,6,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step221389 : Forces 13 101 12 [1,0,7,11,9,5,0,3,0,4,6,2] [] Required := by
  refine priced 9 [(1,p 0x3262504c839841ca20e4162882)] ?_
  decide +kernel

theorem step221390 : Forces 13 101 12 [1,0,7,0,9,5,11,3,0,4,6,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step221391 : Forces 13 101 12 [1,0,7,0,9,5,0,3,11,4,6,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step143542 : Forces 13 101 11 [1,0,7,0,9,5,0,3,0,4,6,2] [] Required := by
  refine splitGap ?_ step221387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step221388⟩, True.intro⟩, step221389⟩, True.intro⟩, True.intro⟩, step221390⟩, True.intro⟩, step221391⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82775 : Forces 13 101 10 [1,0,7,0,9,5,0,3,0,4,6,2] [] Required := by
  refine advance 9 11 ?_ step143542
  decide +kernel

theorem step82776 : Forces 13 101 10 [1,0,7,0,0,5,9,3,0,4,6,2] [] Required := by
  refine collision 6 8 9 12 12 ?_
  decide +kernel

theorem step82777 : Forces 13 101 10 [1,0,7,0,0,5,0,3,9,4,6,2] [] Required := by
  refine collision 7 9 9 12 12 ?_
  decide +kernel

theorem step39737 : Forces 13 101 9 [1,0,7,0,0,5,0,3,0,4,6,2] [] Required := by
  refine splitGap ?_ step82772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82773⟩, True.intro⟩, step82774⟩, step82775⟩, True.intro⟩, step82776⟩, True.intro⟩, step82777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17928 : Forces 13 101 8 [1,0,7,0,0,5,0,3,0,4,6,2] [] Required := by
  refine advance 10 12 ?_ step39737
  decide +kernel

theorem step82778 : Forces 13 101 10 [1,0,0,7,0,5,0,3,0,4,6,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step82779 : Forces 13 101 10 [1,9,0,7,0,5,0,3,0,4,6,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step221392 : Forces 13 101 12 [1,0,9,7,0,5,0,3,0,4,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step221393 : Forces 13 101 12 [1,11,9,7,0,5,0,3,0,4,6,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step221394 : Forces 13 101 12 [1,0,9,7,11,5,0,3,0,4,6,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step221395 : Forces 13 101 12 [1,0,9,7,0,5,11,3,0,4,6,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step221396 : Forces 13 101 12 [1,0,9,7,0,5,0,3,11,4,6,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step143543 : Forces 13 101 11 [1,0,9,7,0,5,0,3,0,4,6,2] [] Required := by
  refine splitGap ?_ step221392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step221393⟩, True.intro⟩, True.intro⟩, step221394⟩, True.intro⟩, step221395⟩, True.intro⟩, step221396⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82780 : Forces 13 101 10 [1,0,9,7,0,5,0,3,0,4,6,2] [] Required := by
  refine advance 9 11 ?_ step143543
  decide +kernel

theorem step82781 : Forces 13 101 10 [1,0,0,7,9,5,0,3,0,4,6,2] [] Required := by
  refine priced 9998 [(156,p 0xc98941524e610728839069a3082),(625,p 0xc98941524e61072883906922082),(156,p 0xc98941320e61072883906922082),(1876,p 0x38a1082)] ?_
  decide +kernel

theorem step82782 : Forces 13 101 10 [1,0,0,7,0,5,9,3,0,4,6,2] [] Required := by
  refine collision 6 8 9 12 12 ?_
  decide +kernel

theorem step82783 : Forces 13 101 10 [1,0,0,7,0,5,0,3,9,4,6,2] [] Required := by
  refine collision 7 9 9 12 12 ?_
  decide +kernel

theorem step39738 : Forces 13 101 9 [1,0,0,7,0,5,0,3,0,4,6,2] [] Required := by
  refine splitGap ?_ step82778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82779⟩, step82780⟩, True.intro⟩, step82781⟩, True.intro⟩, step82782⟩, True.intro⟩, step82783⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17929 : Forces 13 101 8 [1,0,0,7,0,5,0,3,0,4,6,2] [] Required := by
  refine advance 10 12 ?_ step39738
  decide +kernel

theorem step17930 : Forces 13 101 8 [1,0,0,0,7,5,0,3,0,4,6,2] [] Required := by
  refine collision 4 6 9 12 12 ?_
  decide +kernel

theorem step17931 : Forces 13 101 8 [1,0,0,0,0,5,7,3,0,4,6,2] [] Required := by
  refine collision 5 7 9 12 12 ?_
  decide +kernel

theorem step17932 : Forces 13 101 8 [1,0,0,0,0,5,0,3,7,4,6,2] [] Required := by
  refine collision 7 9 9 11 10 ?_
  decide +kernel

theorem step8301 : Forces 13 101 7 [1,0,0,0,0,5,0,3,0,4,6,2] [] Required := by
  refine splitGap ?_ step17926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17927⟩, step17928⟩, step17929⟩, step17930⟩, True.intro⟩, step17931⟩, True.intro⟩, step17932⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3176 : Forces 13 101 6 [1,0,0,0,0,5,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step8294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8295⟩, step8296⟩, step8297⟩, step8298⟩, True.intro⟩, step8299⟩, True.intro⟩, step8300⟩, True.intro⟩, step8301⟩, True.intro⟩
  decide +kernel

end Pure13L101
