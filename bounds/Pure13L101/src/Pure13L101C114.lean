import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step23516 : Forces 13 101 9 [1,2,0,0,0,5,0,6,0,7,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step52530 : Forces 13 101 10 [1,2,8,0,0,5,0,6,0,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step52531 : Forces 13 101 10 [1,2,8,9,0,5,0,6,0,7,0,4] [] Required := by
  refine priced 9999 [(251,p 0x3262d464c4a0a92731118a40c51862882942),(171,p 0x3262d464c4a0992731118a40c51862882942),(251,p 0x3262d464a4a0990730f14a40a51852882942),(164,p 0x19316a324a504c839878a520528c2944),(178,p 0x64c5a8a92941320e61e2948),(105,p 0x64c5a8a92941120e61a2948),(171,p 0x19316a2a4a50448398314a),(181,p 0x19316a2a4a50447398314a),(101,p 0x19316a264a50447398314a),(4,p 0x64c5a84a52447398314a),(177,p 0x64b5a84a52447398314a),(321,p 0x316b12948739c294a)] ?_
  decide +kernel

theorem step52532 : Forces 13 101 10 [1,2,8,0,9,5,0,6,0,7,0,4] [] Required := by
  refine priced 9999 [(769,p 0x3262d464c4a0a92730839478c41862083102),(1539,p 0x18b5894a439ce),(769,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step52533 : Forces 13 101 10 [1,2,8,0,0,5,9,6,0,7,0,4] [] Required := by
  refine priced 9997 [(197,p 0x3262d464c4a0624e2d262a88e41872083902),(66,p 0x3262d464b4a0524e29262258841842082102),(1119,p 0xc98b51529281e58841842082102),(723,p 0x3262d429291a2108)] ?_
  decide +kernel

theorem step52534 : Forces 13 101 10 [1,2,8,0,0,5,0,6,9,7,0,4] [] Required := by
  refine priced 9999 [(339,p 0x3262d4316918b41524e62268c41862083102),(847,p 0x19316a18b49320e61e68841842082102),(339,p 0xc96b51120e61a2108),(170,p 0x325ad41ce71a2108),(339,p 0x62d61ce71a2108)] ?_
  decide +kernel

theorem step52535 : Forces 13 101 10 [1,2,8,0,0,5,0,6,0,7,9,4] [] Required := by
  refine priced 5 [(1,p 0xa94941120e61a58841842082102),(1,p 0x12948739c314a)] ?_
  decide +kernel

theorem step23517 : Forces 13 101 9 [1,2,8,0,0,5,0,6,0,7,0,4] [] Required := by
  refine splitGap ?_ step52530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step52531⟩, step52532⟩, True.intro⟩, step52533⟩, True.intro⟩, step52534⟩, True.intro⟩, step52535⟩, True.intro⟩
  decide +kernel

theorem step52536 : Forces 13 101 10 [1,2,0,8,0,5,0,6,0,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step52537 : Forces 13 101 10 [1,2,9,8,0,5,0,6,0,7,0,4] [] Required := by
  refine priced 9999 [(526,p 0x3262d464c4a0a9473111ca40c51862883142),(527,p 0x64c5a8a94941320e61a2948),(526,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step52538 : Forces 13 101 10 [1,2,0,8,9,5,0,6,0,7,0,4] [] Required := by
  refine priced 10003 [(217,p 0x3262d464c4a0b94730939441c83c618830c2),(435,p 0x3262d464c4a0a92730839441c834618830c2),(218,p 0x3262d464c4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step103514 : Forces 13 101 11 [1,2,0,8,0,5,9,6,0,7,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step103515 : Forces 13 101 11 [1,2,10,8,0,5,9,6,0,7,0,4] [] Required := by
  refine collision 1 4 5 8 20 ?_
  decide +kernel

theorem step103516 : Forces 13 101 11 [1,2,0,8,10,5,9,6,0,7,0,4] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step103517 : Forces 13 101 11 [1,2,0,8,0,5,9,6,10,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step103518 : Forces 13 101 11 [1,2,0,8,0,5,9,6,0,7,10,4] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step52539 : Forces 13 101 10 [1,2,0,8,0,5,9,6,0,7,0,4] [] Required := by
  refine splitGap ?_ step103514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103515⟩, True.intro⟩, step103516⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103517⟩, True.intro⟩, step103518⟩, True.intro⟩
  decide +kernel

theorem step52540 : Forces 13 101 10 [1,2,0,8,0,5,0,6,9,7,0,4] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step103519 : Forces 13 101 11 [1,2,0,8,0,5,0,6,0,7,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step103520 : Forces 13 101 11 [1,2,10,8,0,5,0,6,0,7,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step103521 : Forces 13 101 11 [1,2,0,8,10,5,0,6,0,7,9,4] [] Required := by
  refine priced 33 [(2,p 0x64c4a0a92730839441c834618830c2),(1,p 0x64c4a0a92730839441c82c518828c2)] ?_
  decide +kernel

theorem step103522 : Forces 13 101 11 [1,2,0,8,0,5,10,6,0,7,9,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step103523 : Forces 13 101 11 [1,2,0,8,0,5,0,6,10,7,9,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step52541 : Forces 13 101 10 [1,2,0,8,0,5,0,6,0,7,9,4] [] Required := by
  refine splitGap ?_ step103519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103520⟩, True.intro⟩, step103521⟩, True.intro⟩, step103522⟩, True.intro⟩, step103523⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23518 : Forces 13 101 9 [1,2,0,8,0,5,0,6,0,7,0,4] [] Required := by
  refine splitGap ?_ step52536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52537⟩, True.intro⟩, step52538⟩, True.intro⟩, step52539⟩, True.intro⟩, step52540⟩, True.intro⟩, step52541⟩, True.intro⟩
  decide +kernel

theorem step52542 : Forces 13 101 10 [1,2,0,0,8,5,0,6,0,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step103524 : Forces 13 101 11 [1,2,9,0,8,5,0,6,0,7,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step103525 : Forces 13 101 11 [1,2,9,10,8,5,0,6,0,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step103526 : Forces 13 101 11 [1,2,9,0,8,5,10,6,0,7,0,4] [] Required := by
  refine priced 10001 [(769,p 0x64c5a8b94940a49c68a41852082902),(1539,p 0x3262d45494a02908)] ?_
  decide +kernel

theorem step103527 : Forces 13 101 11 [1,2,9,0,8,5,0,6,10,7,0,4] [] Required := by
  refine priced 16 [(1,p 0x19316a18b48c5a0a92730839468c41862083102),(2,p 0x3262d44473982908)] ?_
  decide +kernel

theorem step103528 : Forces 13 101 11 [1,2,9,0,8,5,0,6,0,7,10,4] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step52543 : Forces 13 101 10 [1,2,9,0,8,5,0,6,0,7,0,4] [] Required := by
  refine splitGap ?_ step103524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step103525⟩, True.intro⟩, True.intro⟩, step103526⟩, True.intro⟩, step103527⟩, True.intro⟩, step103528⟩, True.intro⟩
  decide +kernel

theorem step52544 : Forces 13 101 10 [1,2,0,9,8,5,0,6,0,7,0,4] [] Required := by
  refine priced 10003 [(217,p 0x3262d464c4a0b94730939441c83c618830c2),(435,p 0x3262d464c4a0a92730839441c834618830c2),(218,p 0x3262d464c4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step52545 : Forces 13 101 10 [1,2,0,0,8,5,9,6,0,7,0,4] [] Required := by
  refine priced 9998 [(333,p 0x3262d464c4a0624e29261492913c718838c2),(1000,p 0x64c5a8a92940d1c318818c2),(334,p 0x64c5a8a92940b1c318818c2),(333,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step52546 : Forces 13 101 10 [1,2,0,0,8,5,0,6,9,7,0,4] [] Required := by
  refine priced 10003 [(667,p 0x3262d4316918b41528e612728f34618830c2),(666,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step52547 : Forces 13 101 10 [1,2,0,0,8,5,0,6,0,7,9,4] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step23519 : Forces 13 101 9 [1,2,0,0,8,5,0,6,0,7,0,4] [] Required := by
  refine splitGap ?_ step52542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52543⟩, step52544⟩, True.intro⟩, True.intro⟩, step52545⟩, True.intro⟩, step52546⟩, True.intro⟩, step52547⟩, True.intro⟩
  decide +kernel

theorem step52548 : Forces 13 101 10 [1,2,0,0,0,5,8,6,0,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step52549 : Forces 13 101 10 [1,2,9,0,0,5,8,6,0,7,0,4] [] Required := by
  refine priced 9997 [(197,p 0x3262d464c4a0624e2d262a88e41872083902),(66,p 0x3262d464b4a0524e29262258841842082102),(1119,p 0xc98b51529281e58841842082102),(723,p 0x3262d429291a2108)] ?_
  decide +kernel

theorem step103529 : Forces 13 101 11 [1,2,0,9,0,5,8,6,0,7,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step103530 : Forces 13 101 11 [1,2,10,9,0,5,8,6,0,7,0,4] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step103531 : Forces 13 101 11 [1,2,0,9,10,5,8,6,0,7,0,4] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step103532 : Forces 13 101 11 [1,2,0,9,0,5,8,6,10,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step103533 : Forces 13 101 11 [1,2,0,9,0,5,8,6,0,7,10,4] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step52550 : Forces 13 101 10 [1,2,0,9,0,5,8,6,0,7,0,4] [] Required := by
  refine splitGap ?_ step103529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103530⟩, True.intro⟩, step103531⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103532⟩, True.intro⟩, step103533⟩, True.intro⟩
  decide +kernel

theorem step52551 : Forces 13 101 10 [1,2,0,0,9,5,8,6,0,7,0,4] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step52552 : Forces 13 101 10 [1,2,0,0,0,5,8,6,9,7,0,4] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step52553 : Forces 13 101 10 [1,2,0,0,0,5,8,6,0,7,9,4] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step23520 : Forces 13 101 9 [1,2,0,0,0,5,8,6,0,7,0,4] [] Required := by
  refine splitGap ?_ step52548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52549⟩, step52550⟩, step52551⟩, True.intro⟩, True.intro⟩, True.intro⟩, step52552⟩, True.intro⟩, step52553⟩, True.intro⟩
  decide +kernel

theorem step23521 : Forces 13 101 9 [1,2,0,0,0,5,0,6,8,7,0,4] [] Required := by
  refine priced 80 [(3,p 0x64c5a862d231682a49cc44d34618830c2),(2,p 0x64c5a862d231682a49cc44d2c418820c2),(5,p 0x64c5a862d231682649cc3cd24418820c2)] ?_
  decide +kernel

theorem step52554 : Forces 13 101 10 [1,2,0,0,0,5,0,6,0,7,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step52555 : Forces 13 101 10 [1,2,9,0,0,5,0,6,0,7,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step103534 : Forces 13 101 11 [1,2,0,9,0,5,0,6,0,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step103535 : Forces 13 101 11 [1,2,10,9,0,5,0,6,0,7,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step103536 : Forces 13 101 11 [1,2,0,9,10,5,0,6,0,7,8,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step103537 : Forces 13 101 11 [1,2,0,9,0,5,10,6,0,7,8,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step103538 : Forces 13 101 11 [1,2,0,9,0,5,0,6,10,7,8,4] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step52556 : Forces 13 101 10 [1,2,0,9,0,5,0,6,0,7,8,4] [] Required := by
  refine splitGap ?_ step103534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103535⟩, True.intro⟩, step103536⟩, True.intro⟩, step103537⟩, True.intro⟩, step103538⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103539 : Forces 13 101 11 [1,2,0,0,9,5,0,6,0,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step103540 : Forces 13 101 11 [1,2,10,0,9,5,0,6,0,7,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step103541 : Forces 13 101 11 [1,2,0,10,9,5,0,6,0,7,8,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step103542 : Forces 13 101 11 [1,2,0,0,9,5,10,6,0,7,8,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step103543 : Forces 13 101 11 [1,2,0,0,9,5,0,6,10,7,8,4] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step52557 : Forces 13 101 10 [1,2,0,0,9,5,0,6,0,7,8,4] [] Required := by
  refine splitGap ?_ step103539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103540⟩, step103541⟩, True.intro⟩, True.intro⟩, step103542⟩, True.intro⟩, step103543⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52558 : Forces 13 101 10 [1,2,0,0,0,5,9,6,0,7,8,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step52559 : Forces 13 101 10 [1,2,0,0,0,5,0,6,9,7,8,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step23522 : Forces 13 101 9 [1,2,0,0,0,5,0,6,0,7,8,4] [] Required := by
  refine splitGap ?_ step52554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52555⟩, step52556⟩, step52557⟩, True.intro⟩, step52558⟩, True.intro⟩, step52559⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10803 : Forces 13 101 8 [1,2,0,0,0,5,0,6,0,7,0,4] [] Required := by
  refine splitGap ?_ step23516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23517⟩, step23518⟩, step23519⟩, True.intro⟩, step23520⟩, True.intro⟩, step23521⟩, True.intro⟩, step23522⟩, True.intro⟩
  decide +kernel

theorem step23523 : Forces 13 101 9 [1,2,0,0,0,5,0,6,0,0,7,4] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step23524 : Forces 13 101 9 [1,2,8,0,0,5,0,6,0,0,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step52560 : Forces 13 101 10 [1,2,0,8,0,5,0,6,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step52561 : Forces 13 101 10 [1,2,9,8,0,5,0,6,0,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step52562 : Forces 13 101 10 [1,2,0,8,9,5,0,6,0,0,7,4] [] Required := by
  refine priced 5000 [(86,p 0x1964c4a0b94730939441c834618830c2),(259,p 0x1964c4a0a92730839441c834618830c2),(86,p 0x1964c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step103544 : Forces 13 101 11 [1,2,0,8,0,5,9,6,0,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step103545 : Forces 13 101 11 [1,2,10,8,0,5,9,6,0,0,7,4] [] Required := by
  refine collision 1 4 5 8 20 ?_
  decide +kernel

theorem step103546 : Forces 13 101 11 [1,2,0,8,10,5,9,6,0,0,7,4] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step103547 : Forces 13 101 11 [1,2,0,8,0,5,9,6,10,0,7,4] [] Required := by
  refine priced 9996 [(333,p 0xc98a48c5205a8e294626414834618830c2),(1000,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step256832 : Forces 13 101 13 [1,2,0,8,0,5,9,6,0,10,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step256833 : Forces 13 101 13 [1,2,12,8,0,5,9,6,0,10,7,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step256834 : Forces 13 101 13 [1,2,0,8,12,5,9,6,0,10,7,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step256835 : Forces 13 101 13 [1,2,0,8,0,5,9,6,12,10,7,4] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step169270 : Forces 13 101 12 [1,2,0,8,0,5,9,6,0,10,7,4] [] Required := by
  refine splitGap ?_ step256832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256833⟩, True.intro⟩, step256834⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256835⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103548 : Forces 13 101 11 [1,2,0,8,0,5,9,6,0,10,7,4] [] Required := by
  refine advance 10 12 ?_ step169270
  decide +kernel

theorem step52563 : Forces 13 101 10 [1,2,0,8,0,5,9,6,0,0,7,4] [] Required := by
  refine splitGap ?_ step103544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103545⟩, True.intro⟩, step103546⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103547⟩, step103548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103549 : Forces 13 101 11 [1,2,0,8,0,5,0,6,9,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step103550 : Forces 13 101 11 [1,2,10,8,0,5,0,6,9,0,7,4] [] Required := by
  refine priced 4 [(1,p 0xc94a49120e61a3148)] ?_
  decide +kernel

theorem step103551 : Forces 13 101 11 [1,2,0,8,10,5,0,6,9,0,7,4] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step103552 : Forces 13 101 11 [1,2,0,8,0,5,10,6,9,0,7,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step103553 : Forces 13 101 11 [1,2,0,8,0,5,0,6,9,10,7,4] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step52564 : Forces 13 101 10 [1,2,0,8,0,5,0,6,9,0,7,4] [] Required := by
  refine splitGap ?_ step103549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103550⟩, True.intro⟩, step103551⟩, True.intro⟩, step103552⟩, True.intro⟩, True.intro⟩, step103553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103554 : Forces 13 101 11 [1,2,0,8,0,5,0,6,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step103555 : Forces 13 101 11 [1,2,10,8,0,5,0,6,0,9,7,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step256836 : Forces 13 101 13 [1,2,0,8,10,5,0,6,0,9,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step256837 : Forces 13 101 13 [1,2,12,8,10,5,0,6,0,9,7,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step256838 : Forces 13 101 13 [1,2,0,8,10,5,12,6,0,9,7,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step256839 : Forces 13 101 13 [1,2,0,8,10,5,0,6,12,9,7,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step169271 : Forces 13 101 12 [1,2,0,8,10,5,0,6,0,9,7,4] [] Required := by
  refine splitGap ?_ step256836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256837⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256838⟩, True.intro⟩, step256839⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103556 : Forces 13 101 11 [1,2,0,8,10,5,0,6,0,9,7,4] [] Required := by
  refine advance 10 12 ?_ step169271
  decide +kernel

theorem step103557 : Forces 13 101 11 [1,2,0,8,0,5,10,6,0,9,7,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step103558 : Forces 13 101 11 [1,2,0,8,0,5,0,6,10,9,7,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step52565 : Forces 13 101 10 [1,2,0,8,0,5,0,6,0,9,7,4] [] Required := by
  refine splitGap ?_ step103554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103555⟩, True.intro⟩, step103556⟩, True.intro⟩, step103557⟩, True.intro⟩, step103558⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23525 : Forces 13 101 9 [1,2,0,8,0,5,0,6,0,0,7,4] [] Required := by
  refine splitGap ?_ step52560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52561⟩, True.intro⟩, step52562⟩, True.intro⟩, step52563⟩, True.intro⟩, step52564⟩, step52565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52566 : Forces 13 101 10 [1,2,0,0,8,5,0,6,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step52567 : Forces 13 101 10 [1,2,9,0,8,5,0,6,0,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step52568 : Forces 13 101 10 [1,2,0,9,8,5,0,6,0,0,7,4] [] Required := by
  refine priced 5000 [(86,p 0x1964c4a0b94730939441c834618830c2),(259,p 0x1964c4a0a92730839441c834618830c2),(86,p 0x1964c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step52569 : Forces 13 101 10 [1,2,0,0,8,5,9,6,0,0,7,4] [] Required := by
  refine priced 10007 [(385,p 0x1964c4a0624e2d2614929344718838c2),(128,p 0x657292812938d1c318818c2),(1154,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step103559 : Forces 13 101 11 [1,2,0,0,8,5,0,6,9,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step103560 : Forces 13 101 11 [1,2,10,0,8,5,0,6,9,0,7,4] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step103561 : Forces 13 101 11 [1,2,0,10,8,5,0,6,9,0,7,4] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520a92730939441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step103562 : Forces 13 101 11 [1,2,0,0,8,5,10,6,9,0,7,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step256840 : Forces 13 101 13 [1,2,0,0,8,5,0,6,9,10,7,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step256841 : Forces 13 101 13 [1,2,12,0,8,5,0,6,9,10,7,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step256842 : Forces 13 101 13 [1,2,0,12,8,5,0,6,9,10,7,4] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step256843 : Forces 13 101 13 [1,2,0,0,8,5,12,6,9,10,7,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step169272 : Forces 13 101 12 [1,2,0,0,8,5,0,6,9,10,7,4] [] Required := by
  refine splitGap ?_ step256840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256841⟩, step256842⟩, True.intro⟩, True.intro⟩, step256843⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103563 : Forces 13 101 11 [1,2,0,0,8,5,0,6,9,10,7,4] [] Required := by
  refine advance 10 12 ?_ step169272
  decide +kernel

theorem step52570 : Forces 13 101 10 [1,2,0,0,8,5,0,6,9,0,7,4] [] Required := by
  refine splitGap ?_ step103559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103560⟩, step103561⟩, True.intro⟩, True.intro⟩, step103562⟩, True.intro⟩, True.intro⟩, step103563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103564 : Forces 13 101 11 [1,2,0,0,8,5,0,6,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step103565 : Forces 13 101 11 [1,2,10,0,8,5,0,6,0,9,7,4] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step256844 : Forces 13 101 13 [1,2,0,10,8,5,0,6,0,9,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step256845 : Forces 13 101 13 [1,2,12,10,8,5,0,6,0,9,7,4] [] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step256846 : Forces 13 101 13 [1,2,0,10,8,5,12,6,0,9,7,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step256847 : Forces 13 101 13 [1,2,0,10,8,5,0,6,12,9,7,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step169273 : Forces 13 101 12 [1,2,0,10,8,5,0,6,0,9,7,4] [] Required := by
  refine splitGap ?_ step256844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256845⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256846⟩, True.intro⟩, step256847⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103566 : Forces 13 101 11 [1,2,0,10,8,5,0,6,0,9,7,4] [] Required := by
  refine advance 10 12 ?_ step169273
  decide +kernel

theorem step103567 : Forces 13 101 11 [1,2,0,0,8,5,10,6,0,9,7,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step103568 : Forces 13 101 11 [1,2,0,0,8,5,0,6,10,9,7,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step52571 : Forces 13 101 10 [1,2,0,0,8,5,0,6,0,9,7,4] [] Required := by
  refine splitGap ?_ step103564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103565⟩, step103566⟩, True.intro⟩, True.intro⟩, step103567⟩, True.intro⟩, step103568⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23526 : Forces 13 101 9 [1,2,0,0,8,5,0,6,0,0,7,4] [] Required := by
  refine splitGap ?_ step52566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52567⟩, step52568⟩, True.intro⟩, True.intro⟩, step52569⟩, True.intro⟩, step52570⟩, step52571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52572 : Forces 13 101 10 [1,2,0,0,0,5,8,6,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step52573 : Forces 13 101 10 [1,2,9,0,0,5,8,6,0,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step103569 : Forces 13 101 11 [1,2,0,9,0,5,8,6,0,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step103570 : Forces 13 101 11 [1,2,10,9,0,5,8,6,0,0,7,4] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step103571 : Forces 13 101 11 [1,2,0,9,10,5,8,6,0,0,7,4] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step103572 : Forces 13 101 11 [1,2,0,9,0,5,8,6,10,0,7,4] [] Required := by
  refine priced 9996 [(333,p 0xc98a48c5205a8e294626414834618830c2),(1000,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step256848 : Forces 13 101 13 [1,2,0,9,0,5,8,6,0,10,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step256849 : Forces 13 101 13 [1,2,12,9,0,5,8,6,0,10,7,4] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step256850 : Forces 13 101 13 [1,2,0,9,12,5,8,6,0,10,7,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step256851 : Forces 13 101 13 [1,2,0,9,0,5,8,6,12,10,7,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step169274 : Forces 13 101 12 [1,2,0,9,0,5,8,6,0,10,7,4] [] Required := by
  refine splitGap ?_ step256848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256849⟩, True.intro⟩, step256850⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256851⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103573 : Forces 13 101 11 [1,2,0,9,0,5,8,6,0,10,7,4] [] Required := by
  refine advance 10 12 ?_ step169274
  decide +kernel

theorem step52574 : Forces 13 101 10 [1,2,0,9,0,5,8,6,0,0,7,4] [] Required := by
  refine splitGap ?_ step103569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103570⟩, True.intro⟩, step103571⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103572⟩, step103573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52575 : Forces 13 101 10 [1,2,0,0,9,5,8,6,0,0,7,4] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step52576 : Forces 13 101 10 [1,2,0,0,0,5,8,6,9,0,7,4] [] Required := by
  refine priced 6 [(1,p 0x64b524529044d24418820c2)] ?_
  decide +kernel

theorem step103574 : Forces 13 101 11 [1,2,0,0,0,5,8,6,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step103575 : Forces 13 101 11 [1,2,10,0,0,5,8,6,0,9,7,4] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step256852 : Forces 13 101 13 [1,2,0,10,0,5,8,6,0,9,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step256853 : Forces 13 101 13 [1,2,12,10,0,5,8,6,0,9,7,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step432495 : Forces 13 101 16 [1,2,0,10,12,5,8,6,0,9,7,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432496 : Forces 13 101 16 [1,2,15,10,12,5,8,6,0,9,7,4] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step432497 : Forces 13 101 16 [1,2,0,10,12,5,8,6,15,9,7,4] [] Required := by
  refine collision 3 7 8 12 35 ?_
  decide +kernel

theorem step404593 : Forces 13 101 15 [1,2,0,10,12,5,8,6,0,9,7,4] [] Required := by
  refine splitGap ?_ step432495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432496⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432497⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350439 : Forces 13 101 14 [1,2,0,10,12,5,8,6,0,9,7,4] [] Required := by
  refine advance 6 8 ?_ step404593
  decide +kernel

theorem step256854 : Forces 13 101 13 [1,2,0,10,12,5,8,6,0,9,7,4] [] Required := by
  refine advance 5 7 ?_ step350439
  decide +kernel

theorem step256855 : Forces 13 101 13 [1,2,0,10,0,5,8,6,12,9,7,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step169275 : Forces 13 101 12 [1,2,0,10,0,5,8,6,0,9,7,4] [] Required := by
  refine splitGap ?_ step256852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256853⟩, True.intro⟩, step256854⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256855⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103576 : Forces 13 101 11 [1,2,0,10,0,5,8,6,0,9,7,4] [] Required := by
  refine advance 10 12 ?_ step169275
  decide +kernel

theorem step103577 : Forces 13 101 11 [1,2,0,0,10,5,8,6,0,9,7,4] [] Required := by
  refine priced 9999 [(476,p 0x64c4a05a4e25261292912c518828c2),(1905,p 0x992940b1c318818c2),(952,p 0x2108)] ?_
  decide +kernel

theorem step103578 : Forces 13 101 11 [1,2,0,0,0,5,8,6,10,9,7,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step52577 : Forces 13 101 10 [1,2,0,0,0,5,8,6,0,9,7,4] [] Required := by
  refine splitGap ?_ step103574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103575⟩, step103576⟩, step103577⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103578⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23527 : Forces 13 101 9 [1,2,0,0,0,5,8,6,0,0,7,4] [] Required := by
  refine splitGap ?_ step52572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52573⟩, step52574⟩, step52575⟩, True.intro⟩, True.intro⟩, True.intro⟩, step52576⟩, step52577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52578 : Forces 13 101 10 [1,2,0,0,0,5,0,6,8,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step52579 : Forces 13 101 10 [1,2,9,0,0,5,0,6,8,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step103579 : Forces 13 101 11 [1,2,0,9,0,5,0,6,8,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step103580 : Forces 13 101 11 [1,2,10,9,0,5,0,6,8,0,7,4] [] Required := by
  refine priced 10000 [(476,p 0xc98a48c520992731118a40c51862883142),(1429,p 0xc94a49120e61a2948),(476,p 0x39ce)] ?_
  decide +kernel

theorem step103581 : Forces 13 101 11 [1,2,0,9,10,5,0,6,8,0,7,4] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520a92730939441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step103582 : Forces 13 101 11 [1,2,0,9,0,5,10,6,8,0,7,4] [] Required := by
  refine priced 9996 [(333,p 0xc98a48c5205a8e294626414834618830c2),(1000,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step103583 : Forces 13 101 11 [1,2,0,9,0,5,0,6,8,10,7,4] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step52580 : Forces 13 101 10 [1,2,0,9,0,5,0,6,8,0,7,4] [] Required := by
  refine splitGap ?_ step103579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103580⟩, True.intro⟩, step103581⟩, True.intro⟩, step103582⟩, True.intro⟩, True.intro⟩, step103583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52581 : Forces 13 101 10 [1,2,0,0,9,5,0,6,8,0,7,4] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step52582 : Forces 13 101 10 [1,2,0,0,0,5,9,6,8,0,7,4] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step52583 : Forces 13 101 10 [1,2,0,0,0,5,0,6,8,9,7,4] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step23528 : Forces 13 101 9 [1,2,0,0,0,5,0,6,8,0,7,4] [] Required := by
  refine splitGap ?_ step52578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52579⟩, step52580⟩, step52581⟩, True.intro⟩, step52582⟩, True.intro⟩, True.intro⟩, step52583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52584 : Forces 13 101 10 [1,2,0,0,0,5,0,6,0,8,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step52585 : Forces 13 101 10 [1,2,9,0,0,5,0,6,0,8,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step103584 : Forces 13 101 11 [1,2,0,9,0,5,0,6,0,8,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step103585 : Forces 13 101 11 [1,2,10,9,0,5,0,6,0,8,7,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step103586 : Forces 13 101 11 [1,2,0,9,10,5,0,6,0,8,7,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step103587 : Forces 13 101 11 [1,2,0,9,0,5,10,6,0,8,7,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step103588 : Forces 13 101 11 [1,2,0,9,0,5,0,6,10,8,7,4] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step52586 : Forces 13 101 10 [1,2,0,9,0,5,0,6,0,8,7,4] [] Required := by
  refine splitGap ?_ step103584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103585⟩, True.intro⟩, step103586⟩, True.intro⟩, step103587⟩, True.intro⟩, step103588⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103589 : Forces 13 101 11 [1,2,0,0,9,5,0,6,0,8,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step103590 : Forces 13 101 11 [1,2,10,0,9,5,0,6,0,8,7,4] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step103591 : Forces 13 101 11 [1,2,0,10,9,5,0,6,0,8,7,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step103592 : Forces 13 101 11 [1,2,0,0,9,5,10,6,0,8,7,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step103593 : Forces 13 101 11 [1,2,0,0,9,5,0,6,10,8,7,4] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step52587 : Forces 13 101 10 [1,2,0,0,9,5,0,6,0,8,7,4] [] Required := by
  refine splitGap ?_ step103589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103590⟩, step103591⟩, True.intro⟩, True.intro⟩, step103592⟩, True.intro⟩, step103593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52588 : Forces 13 101 10 [1,2,0,0,0,5,9,6,0,8,7,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step52589 : Forces 13 101 10 [1,2,0,0,0,5,0,6,9,8,7,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step23529 : Forces 13 101 9 [1,2,0,0,0,5,0,6,0,8,7,4] [] Required := by
  refine splitGap ?_ step52584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52585⟩, step52586⟩, step52587⟩, True.intro⟩, step52588⟩, True.intro⟩, step52589⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10804 : Forces 13 101 8 [1,2,0,0,0,5,0,6,0,0,7,4] [] Required := by
  refine splitGap ?_ step23523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23524⟩, step23525⟩, step23526⟩, True.intro⟩, step23527⟩, True.intro⟩, step23528⟩, step23529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10805 : Forces 13 101 8 [1,2,0,0,0,5,0,0,6,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca649cc44f2c518828c2),(1,p 0x1964c5249a641cc3cd24418820c2),(1,p 0x64c5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step10806 : Forces 13 101 8 [1,2,7,0,0,5,0,0,6,0,0,4] [] Required := by
  refine priced 10003 [(455,p 0xcb2629255324e61e68a41852082902),(909,p 0xcae52924d11ce61a48841842082102),(1818,p 0xcaa52924cf1ce61a2108),(454,p 0xc94a5111ce71a2108)] ?_
  decide +kernel

theorem step23530 : Forces 13 101 9 [1,2,0,7,0,5,0,0,6,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e62239482c518828c2),(1,p 0xcb262924d320e61e314824418820c2),(1,p 0x3262944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step23531 : Forces 13 101 9 [1,2,8,7,0,5,0,0,6,0,0,4] [] Required := by
  refine priced 10000 [(400,p 0x65931492aa92730f1ca40c51862882942),(133,p 0xcb2629255320e61e3148),(400,p 0xcb25a925511ce61a3148),(134,p 0xcb25a924d11ce61a3148),(733,p 0x3262944d11ce61a2948),(600,p 0xc94a513447398294a)] ?_
  decide +kernel

theorem step23532 : Forces 13 101 9 [1,2,0,7,8,5,0,0,6,0,0,4] [] Required := by
  refine priced 10003 [(667,p 0x659314932a92730939441c834618830c2),(222,p 0x65931492a990730739439c82c518828c2),(444,p 0x5ca52839ce),(1334,p 0x2e5294)] ?_
  decide +kernel

theorem step23533 : Forces 13 101 9 [1,2,0,7,0,5,8,0,6,0,0,4] [] Required := by
  refine priced 10002 [(476,p 0x65931492a520e25062239482c518828c2),(476,p 0x65931492a4a0e25061e394824418820c2),(477,p 0x6593149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step23534 : Forces 13 101 9 [1,2,0,7,0,5,0,8,6,0,0,4] [] Required := by
  refine priced 10003 [(417,p 0x659314918a41728e626414834618830c2),(83,p 0x659314918a41524e622394834618830c2),(667,p 0x6592d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step23535 : Forces 13 101 9 [1,2,0,7,0,5,0,0,6,8,0,4] [] Required := by
  refine priced 9999 [(217,p 0x64c5a862d265524e622394834618830c2),(218,p 0x64c5a862d265524e622394834518828c2),(435,p 0x64c5a862d255320e61e394824418820c2),(434,p 0x64c5a862d255320e61e314824418820c2)] ?_
  decide +kernel

theorem step52590 : Forces 13 101 10 [1,2,0,7,0,5,0,0,6,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step52591 : Forces 13 101 10 [1,2,9,7,0,5,0,0,6,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step52592 : Forces 13 101 10 [1,2,0,7,9,5,0,0,6,0,8,4] [] Required := by
  refine priced 10002 [(185,p 0x19314932a94730939441c834618830c2),(371,p 0x19314932a92730839439c834618830c2),(555,p 0x1931492a990730739439c824418820c2)] ?_
  decide +kernel

theorem step52593 : Forces 13 101 10 [1,2,0,7,0,5,9,0,6,0,8,4] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step52594 : Forces 13 101 10 [1,2,0,7,0,5,0,9,6,0,8,4] [] Required := by
  refine priced 10002 [(83,p 0x19314918a41728e626414834618830c2),(417,p 0x19314918a41524e622394834618830c2),(167,p 0x19314916a41324e61e314824418820c2),(500,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step103594 : Forces 13 101 11 [1,2,0,7,0,5,0,0,6,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step103595 : Forces 13 101 11 [1,2,10,7,0,5,0,0,6,9,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step103596 : Forces 13 101 11 [1,2,0,7,10,5,0,0,6,9,8,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step103597 : Forces 13 101 11 [1,2,0,7,0,5,10,0,6,9,8,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step103598 : Forces 13 101 11 [1,2,0,7,0,5,0,10,6,9,8,4] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step52595 : Forces 13 101 10 [1,2,0,7,0,5,0,0,6,9,8,4] [] Required := by
  refine splitGap ?_ step103594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103595⟩, True.intro⟩, step103596⟩, True.intro⟩, step103597⟩, step103598⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23536 : Forces 13 101 9 [1,2,0,7,0,5,0,0,6,0,8,4] [] Required := by
  refine splitGap ?_ step52590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52591⟩, True.intro⟩, step52592⟩, True.intro⟩, step52593⟩, step52594⟩, True.intro⟩, step52595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10807 : Forces 13 101 8 [1,2,0,7,0,5,0,0,6,0,0,4] [] Required := by
  refine splitGap ?_ step23530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23531⟩, True.intro⟩, step23532⟩, True.intro⟩, step23533⟩, step23534⟩, True.intro⟩, step23535⟩, step23536⟩, True.intro⟩
  decide +kernel

end Pure13L101
