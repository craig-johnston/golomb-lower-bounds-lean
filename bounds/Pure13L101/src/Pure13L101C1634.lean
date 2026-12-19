import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42721 : Forces 13 101 9 [1,0,0,0,0,4,0,6,0,7,3,2] [8] Required := by
  refine priced 18 [(1,p 0x3262504c939889e5962882),(1,p 0x324a504c839879a4922082),(1,p 0x264a5044739869638e1882)] ?_
  decide +kernel

theorem step230488 : Forces 13 101 12 [1,8,0,0,0,4,0,6,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step391448 : Forces 13 101 14 [1,8,11,0,0,4,0,6,0,7,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step426725 : Forces 13 101 15 [1,8,11,13,0,4,0,6,0,7,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step442384 : Forces 13 101 16 [1,8,11,13,14,4,0,6,0,7,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step442385 : Forces 13 101 16 [1,8,11,13,14,4,15,6,0,7,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step442386 : Forces 13 101 16 [1,8,11,13,14,4,0,6,15,7,3,2] [] Required := by
  refine collision 3 5 8 12 27 ?_
  decide +kernel

theorem step426726 : Forces 13 101 15 [1,8,11,13,14,4,0,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step442384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442385⟩, True.intro⟩, step442386⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426727 : Forces 13 101 15 [1,8,11,13,0,4,14,6,0,7,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step426728 : Forces 13 101 15 [1,8,11,13,0,4,0,6,14,7,3,2] [] Required := by
  refine collision 2 4 8 11 24 ?_
  decide +kernel

theorem step391449 : Forces 13 101 14 [1,8,11,13,0,4,0,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step426725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426726⟩, True.intro⟩, step426727⟩, True.intro⟩, step426728⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426729 : Forces 13 101 15 [1,8,11,0,13,4,0,6,0,7,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step442387 : Forces 13 101 16 [1,8,11,14,13,4,0,6,0,7,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step442388 : Forces 13 101 16 [1,8,11,14,13,4,15,6,0,7,3,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step442389 : Forces 13 101 16 [1,8,11,14,13,4,0,6,15,7,3,2] [] Required := by
  refine collision 3 5 8 12 27 ?_
  decide +kernel

theorem step426730 : Forces 13 101 15 [1,8,11,14,13,4,0,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step442387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442388⟩, True.intro⟩, step442389⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426731 : Forces 13 101 15 [1,8,11,0,13,4,14,6,0,7,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step426732 : Forces 13 101 15 [1,8,11,0,13,4,0,6,14,7,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step391450 : Forces 13 101 14 [1,8,11,0,13,4,0,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step426729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426730⟩, True.intro⟩, True.intro⟩, step426731⟩, True.intro⟩, step426732⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391451 : Forces 13 101 14 [1,8,11,0,0,4,13,6,0,7,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step391452 : Forces 13 101 14 [1,8,11,0,0,4,0,6,13,7,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step324599 : Forces 13 101 13 [1,8,11,0,0,4,0,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step391448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step391449⟩, step391450⟩, True.intro⟩, step391451⟩, True.intro⟩, step391452⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230489 : Forces 13 101 12 [1,8,11,0,0,4,0,6,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step324599
  decide +kernel

theorem step391453 : Forces 13 101 14 [1,8,0,11,0,4,0,6,0,7,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step426733 : Forces 13 101 15 [1,8,13,11,0,4,0,6,0,7,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step442390 : Forces 13 101 16 [1,8,13,11,14,4,0,6,0,7,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step442391 : Forces 13 101 16 [1,8,13,11,14,4,15,6,0,7,3,2] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step442392 : Forces 13 101 16 [1,8,13,11,14,4,0,6,15,7,3,2] [] Required := by
  refine collision 3 5 8 11 25 ?_
  decide +kernel

theorem step426734 : Forces 13 101 15 [1,8,13,11,14,4,0,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step442390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442391⟩, True.intro⟩, step442392⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426735 : Forces 13 101 15 [1,8,13,11,0,4,14,6,0,7,3,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step426736 : Forces 13 101 15 [1,8,13,11,0,4,0,6,14,7,3,2] [] Required := by
  refine collision 2 4 8 11 24 ?_
  decide +kernel

theorem step391454 : Forces 13 101 14 [1,8,13,11,0,4,0,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step426733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426734⟩, True.intro⟩, step426735⟩, True.intro⟩, step426736⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426737 : Forces 13 101 15 [1,8,0,11,13,4,0,6,0,7,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step442393 : Forces 13 101 16 [1,8,14,11,13,4,0,6,0,7,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step442394 : Forces 13 101 16 [1,8,14,11,13,4,15,6,0,7,3,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step442395 : Forces 13 101 16 [1,8,14,11,13,4,0,6,15,7,3,2] [] Required := by
  refine collision 2 4 8 11 25 ?_
  decide +kernel

theorem step426738 : Forces 13 101 15 [1,8,14,11,13,4,0,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step442393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442394⟩, True.intro⟩, step442395⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426739 : Forces 13 101 15 [1,8,0,11,13,4,14,6,0,7,3,2] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step426740 : Forces 13 101 15 [1,8,0,11,13,4,0,6,14,7,3,2] [] Required := by
  refine collision 3 5 8 11 24 ?_
  decide +kernel

theorem step391455 : Forces 13 101 14 [1,8,0,11,13,4,0,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step426737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426738⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426739⟩, True.intro⟩, step426740⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426741 : Forces 13 101 15 [1,8,0,11,0,4,13,6,0,7,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step426742 : Forces 13 101 15 [1,8,14,11,0,4,13,6,0,7,3,2] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step442396 : Forces 13 101 16 [1,8,0,11,14,4,13,6,0,7,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step442397 : Forces 13 101 16 [1,8,15,11,14,4,13,6,0,7,3,2] [] Required := by
  refine collision 1 3 5 8 23 ?_
  decide +kernel

theorem step442398 : Forces 13 101 16 [1,8,0,11,14,4,13,6,15,7,3,2] [] Required := by
  refine collision 3 5 8 11 25 ?_
  decide +kernel

theorem step426743 : Forces 13 101 15 [1,8,0,11,14,4,13,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step442396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442398⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426744 : Forces 13 101 15 [1,8,0,11,0,4,13,6,14,7,3,2] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step391456 : Forces 13 101 14 [1,8,0,11,0,4,13,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step426741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426742⟩, True.intro⟩, step426743⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426744⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391457 : Forces 13 101 14 [1,8,0,11,0,4,0,6,13,7,3,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step324600 : Forces 13 101 13 [1,8,0,11,0,4,0,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step391453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391454⟩, True.intro⟩, step391455⟩, True.intro⟩, step391456⟩, True.intro⟩, step391457⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230490 : Forces 13 101 12 [1,8,0,11,0,4,0,6,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step324600
  decide +kernel

theorem step230491 : Forces 13 101 12 [1,8,0,0,11,4,0,6,0,7,3,2] [] Required := by
  refine priced 1 [(1,p 0x4a521ce71218c6)] ?_
  decide +kernel

theorem step230492 : Forces 13 101 12 [1,8,0,0,0,4,11,6,0,7,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a459218c6)] ?_
  decide +kernel

theorem step230493 : Forces 13 101 12 [1,8,0,0,0,4,0,6,11,7,3,2] [] Required := by
  refine priced 9996 [(45,p 0x2e59cc4d13c618830c2),(128,p 0x2e59cc45134618830c2),(45,p 0x2a51cc44f34618830c2),(21,p 0x2241cc44f34418820c2),(12,p 0x2241cc44d24418820c2),(907,p 0x2241cc3cd24418820c2),(21,p 0x2241cc3cd24318818c2),(317,p 0x2241cc3cd1c318818c2),(66,p 0x2241cc3491c318818c2),(140,p 0x1e39cc3491c318818c2)] ?_
  decide +kernel

theorem step150909 : Forces 13 101 11 [1,8,0,0,0,4,0,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step230488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230489⟩, step230490⟩, step230491⟩, True.intro⟩, step230492⟩, True.intro⟩, step230493⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88579 : Forces 13 101 10 [1,8,0,0,0,4,0,6,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step150909
  decide +kernel

theorem step42722 : Forces 13 101 9 [1,8,0,0,0,4,0,6,0,7,3,2] [] Required := by
  refine advance 0 2 ?_ step88579
  decide +kernel

theorem step88580 : Forces 13 101 10 [1,0,8,0,0,4,0,6,0,7,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step88581 : Forces 13 101 10 [1,9,8,0,0,4,0,6,0,7,3,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step230494 : Forces 13 101 12 [1,0,8,9,0,4,0,6,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step230495 : Forces 13 101 12 [1,11,8,9,0,4,0,6,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step230496 : Forces 13 101 12 [1,0,8,9,11,4,0,6,0,7,3,2] [] Required := by
  refine priced 6 [(1,p 0x1929282241cc20e5122082)] ?_
  decide +kernel

theorem step230497 : Forces 13 101 12 [1,0,8,9,0,4,11,6,0,7,3,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step230498 : Forces 13 101 12 [1,0,8,9,0,4,0,6,11,7,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step150910 : Forces 13 101 11 [1,0,8,9,0,4,0,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step230494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step230495⟩, True.intro⟩, True.intro⟩, step230496⟩, True.intro⟩, step230497⟩, True.intro⟩, step230498⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88582 : Forces 13 101 10 [1,0,8,9,0,4,0,6,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step150910
  decide +kernel

theorem step230499 : Forces 13 101 12 [1,0,8,0,9,4,0,6,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step230500 : Forces 13 101 12 [1,11,8,0,9,4,0,6,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step230501 : Forces 13 101 12 [1,0,8,11,9,4,0,6,0,7,3,2] [] Required := by
  refine priced 8 [(1,p 0x1931282241cc20e5122082),(1,p 0xf1ce60a1082)] ?_
  decide +kernel

theorem step230502 : Forces 13 101 12 [1,0,8,0,9,4,11,6,0,7,3,2] [] Required := by
  refine priced 9998 [(333,p 0x64c4a0624e25261292911c83162882),(667,p 0x192d2812938d14830e1882),(2333,p 0x10840a1082)] ?_
  decide +kernel

theorem step230503 : Forces 13 101 12 [1,0,8,0,9,4,0,6,11,7,3,2] [] Required := by
  refine priced 8 [(1,p 0x1120e60e728d18830e1882),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step150911 : Forces 13 101 11 [1,0,8,0,9,4,0,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step230499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step230500⟩, True.intro⟩, step230501⟩, True.intro⟩, True.intro⟩, step230502⟩, True.intro⟩, step230503⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88583 : Forces 13 101 10 [1,0,8,0,9,4,0,6,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step150911
  decide +kernel

theorem step88584 : Forces 13 101 10 [1,0,8,0,0,4,9,6,0,7,3,2] [] Required := by
  refine priced 3335 [(31,p 0xc98940c49c624c4d120831a3082),(216,p 0xc98940a49c4a4c44f1883122082),(432,p 0x4a5234910830e1882)] ?_
  decide +kernel

theorem step88585 : Forces 13 101 10 [1,0,8,0,0,4,0,6,9,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step42723 : Forces 13 101 9 [1,0,8,0,0,4,0,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step88580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88581⟩, True.intro⟩, step88582⟩, step88583⟩, True.intro⟩, step88584⟩, True.intro⟩, step88585⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88586 : Forces 13 101 10 [1,0,0,8,0,4,0,6,0,7,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step88587 : Forces 13 101 10 [1,9,0,8,0,4,0,6,0,7,3,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step230504 : Forces 13 101 12 [1,0,9,8,0,4,0,6,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step230505 : Forces 13 101 12 [1,11,9,8,0,4,0,6,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step230506 : Forces 13 101 12 [1,0,9,8,11,4,0,6,0,7,3,2] [] Required := by
  refine priced 8 [(1,p 0x32625044839841ca1ce4122082),(1,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step230507 : Forces 13 101 12 [1,0,9,8,0,4,11,6,0,7,3,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step230508 : Forces 13 101 12 [1,0,9,8,0,4,0,6,11,7,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step150912 : Forces 13 101 11 [1,0,9,8,0,4,0,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step230504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step230505⟩, True.intro⟩, True.intro⟩, step230506⟩, True.intro⟩, step230507⟩, True.intro⟩, step230508⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88588 : Forces 13 101 10 [1,0,9,8,0,4,0,6,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step150912
  decide +kernel

theorem step88589 : Forces 13 101 10 [1,0,0,8,9,4,0,6,0,7,3,2] [] Required := by
  refine priced 20 [(1,p 0xc98941320e61072883906962882),(1,p 0xc98941320e61072873906922082),(2,p 0x12948739c38a1082),(1,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step88590 : Forces 13 101 10 [1,0,0,8,0,4,9,6,0,7,3,2] [] Required := by
  refine priced 10006 [(455,p 0xc98940c49c524c4482906922082),(909,p 0x4a5234529048a1082),(1818,p 0x12948529448a1082),(909,p 0x12948529438a1082)] ?_
  decide +kernel

theorem step88591 : Forces 13 101 10 [1,0,0,8,0,4,0,6,9,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step42724 : Forces 13 101 9 [1,0,0,8,0,4,0,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step88586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88587⟩, step88588⟩, True.intro⟩, step88589⟩, True.intro⟩, step88590⟩, True.intro⟩, step88591⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42725 : Forces 13 101 9 [1,0,0,0,8,4,0,6,0,7,3,2] [] Required := by
  refine collision 4 6 9 12 12 ?_
  decide +kernel

theorem step42726 : Forces 13 101 9 [1,0,0,0,0,4,8,6,0,7,3,2] [] Required := by
  refine collision 5 7 9 12 12 ?_
  decide +kernel

theorem step42727 : Forces 13 101 9 [1,0,0,0,0,4,0,6,8,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x4c939889e5962882),(1,p 0x4c839879a4922082),(1,p 0x44739869638e1882)] ?_
  decide +kernel

theorem step19227 : Forces 13 101 8 [1,0,0,0,0,4,0,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step42721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42722⟩, step42723⟩, step42724⟩, step42725⟩, True.intro⟩, step42726⟩, True.intro⟩, step42727⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19228 : Forces 13 101 8 [1,0,0,0,0,4,0,0,6,0,3,2] [7] Required := by
  refine priced 18 [(1,p 0xc98a4994c939889e5962882),(1,p 0xc98a4934c839879a4922082),(1,p 0x18a51344739869638e1882)] ?_
  decide +kernel

theorem step88592 : Forces 13 101 10 [1,7,0,0,0,4,0,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step150913 : Forces 13 101 11 [1,7,9,0,0,4,0,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step230509 : Forces 13 101 12 [1,7,9,10,0,4,0,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step324601 : Forces 13 101 13 [1,7,9,10,11,4,0,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step324602 : Forces 13 101 13 [1,7,9,10,11,4,12,0,6,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step324603 : Forces 13 101 13 [1,7,9,10,11,4,0,12,6,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step324604 : Forces 13 101 13 [1,7,9,10,11,4,0,0,6,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step230510 : Forces 13 101 12 [1,7,9,10,11,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step324601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324602⟩, step324603⟩, True.intro⟩, step324604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324605 : Forces 13 101 13 [1,7,9,10,0,4,11,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step324606 : Forces 13 101 13 [1,7,9,10,12,4,11,0,6,0,3,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step324607 : Forces 13 101 13 [1,7,9,10,0,4,11,12,6,0,3,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step324608 : Forces 13 101 13 [1,7,9,10,0,4,11,0,6,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step230511 : Forces 13 101 12 [1,7,9,10,0,4,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step324605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324606⟩, True.intro⟩, True.intro⟩, step324607⟩, True.intro⟩, step324608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230512 : Forces 13 101 12 [1,7,9,10,0,4,0,11,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step230513 : Forces 13 101 12 [1,7,9,10,0,4,0,0,6,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step150914 : Forces 13 101 11 [1,7,9,10,0,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step230509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230510⟩, True.intro⟩, step230511⟩, step230512⟩, True.intro⟩, step230513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230514 : Forces 13 101 12 [1,7,9,0,10,4,0,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step324609 : Forces 13 101 13 [1,7,9,11,10,4,0,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step324610 : Forces 13 101 13 [1,7,9,11,10,4,12,0,6,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step324611 : Forces 13 101 13 [1,7,9,11,10,4,0,12,6,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step324612 : Forces 13 101 13 [1,7,9,11,10,4,0,0,6,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step230515 : Forces 13 101 12 [1,7,9,11,10,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step324609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324610⟩, step324611⟩, True.intro⟩, step324612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324613 : Forces 13 101 13 [1,7,9,0,10,4,11,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step391458 : Forces 13 101 14 [1,7,9,12,10,4,11,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step391459 : Forces 13 101 14 [1,7,9,12,10,4,11,13,6,0,3,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step391460 : Forces 13 101 14 [1,7,9,12,10,4,11,0,6,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step324614 : Forces 13 101 13 [1,7,9,12,10,4,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step391458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391459⟩, True.intro⟩, step391460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391461 : Forces 13 101 14 [1,7,9,0,10,4,11,12,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step391462 : Forces 13 101 14 [1,7,9,13,10,4,11,12,6,0,3,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step391463 : Forces 13 101 14 [1,7,9,0,10,4,11,12,6,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step324615 : Forces 13 101 13 [1,7,9,0,10,4,11,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step391461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step391462⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324616 : Forces 13 101 13 [1,7,9,0,10,4,11,0,6,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step230516 : Forces 13 101 12 [1,7,9,0,10,4,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step324613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step324614⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324615⟩, True.intro⟩, step324616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230517 : Forces 13 101 12 [1,7,9,0,10,4,0,11,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step230518 : Forces 13 101 12 [1,7,9,0,10,4,0,0,6,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step150915 : Forces 13 101 11 [1,7,9,0,10,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step230514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step230515⟩, True.intro⟩, True.intro⟩, step230516⟩, step230517⟩, True.intro⟩, step230518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230519 : Forces 13 101 12 [1,7,9,0,0,4,10,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step324617 : Forces 13 101 13 [1,7,9,11,0,4,10,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step324618 : Forces 13 101 13 [1,7,9,11,12,4,10,0,6,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step324619 : Forces 13 101 13 [1,7,9,11,0,4,10,12,6,0,3,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step324620 : Forces 13 101 13 [1,7,9,11,0,4,10,0,6,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step230520 : Forces 13 101 12 [1,7,9,11,0,4,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step324617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324618⟩, True.intro⟩, True.intro⟩, step324619⟩, True.intro⟩, step324620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324621 : Forces 13 101 13 [1,7,9,0,11,4,10,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step391464 : Forces 13 101 14 [1,7,9,12,11,4,10,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step391465 : Forces 13 101 14 [1,7,9,12,11,4,10,13,6,0,3,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step391466 : Forces 13 101 14 [1,7,9,12,11,4,10,0,6,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step324622 : Forces 13 101 13 [1,7,9,12,11,4,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step391464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391465⟩, True.intro⟩, step391466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391467 : Forces 13 101 14 [1,7,9,0,11,4,10,12,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step391468 : Forces 13 101 14 [1,7,9,13,11,4,10,12,6,0,3,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step391469 : Forces 13 101 14 [1,7,9,0,11,4,10,12,6,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step324623 : Forces 13 101 13 [1,7,9,0,11,4,10,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step391467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step391468⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324624 : Forces 13 101 13 [1,7,9,0,11,4,10,0,6,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step230521 : Forces 13 101 12 [1,7,9,0,11,4,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step324621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step324622⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324623⟩, True.intro⟩, step324624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230522 : Forces 13 101 12 [1,7,9,0,0,4,10,11,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step230523 : Forces 13 101 12 [1,7,9,0,0,4,10,0,6,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step150916 : Forces 13 101 11 [1,7,9,0,0,4,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step230519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step230520⟩, step230521⟩, True.intro⟩, True.intro⟩, step230522⟩, True.intro⟩, step230523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150917 : Forces 13 101 11 [1,7,9,0,0,4,0,10,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step150918 : Forces 13 101 11 [1,7,9,0,0,4,0,0,6,10,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step88593 : Forces 13 101 10 [1,7,9,0,0,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step150913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150914⟩, step150915⟩, True.intro⟩, step150916⟩, step150917⟩, True.intro⟩, step150918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150919 : Forces 13 101 11 [1,7,0,9,0,4,0,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step230524 : Forces 13 101 12 [1,7,10,9,0,4,0,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step324625 : Forces 13 101 13 [1,7,10,9,11,4,0,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step324626 : Forces 13 101 13 [1,7,10,9,11,4,12,0,6,0,3,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step324627 : Forces 13 101 13 [1,7,10,9,11,4,0,12,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step324628 : Forces 13 101 13 [1,7,10,9,11,4,0,0,6,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step230525 : Forces 13 101 12 [1,7,10,9,11,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step324625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324626⟩, step324627⟩, True.intro⟩, step324628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324629 : Forces 13 101 13 [1,7,10,9,0,4,11,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step324630 : Forces 13 101 13 [1,7,10,9,12,4,11,0,6,0,3,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step324631 : Forces 13 101 13 [1,7,10,9,0,4,11,12,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step324632 : Forces 13 101 13 [1,7,10,9,0,4,11,0,6,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step230526 : Forces 13 101 12 [1,7,10,9,0,4,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step324629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324630⟩, True.intro⟩, True.intro⟩, step324631⟩, True.intro⟩, step324632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230527 : Forces 13 101 12 [1,7,10,9,0,4,0,11,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step230528 : Forces 13 101 12 [1,7,10,9,0,4,0,0,6,11,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step150920 : Forces 13 101 11 [1,7,10,9,0,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step230524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230525⟩, True.intro⟩, step230526⟩, step230527⟩, True.intro⟩, step230528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230529 : Forces 13 101 12 [1,7,0,9,10,4,0,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step230530 : Forces 13 101 12 [1,7,11,9,10,4,0,0,6,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step324633 : Forces 13 101 13 [1,7,0,9,10,4,11,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step324634 : Forces 13 101 13 [1,7,12,9,10,4,11,0,6,0,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step324635 : Forces 13 101 13 [1,7,0,9,10,4,11,12,6,0,3,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step324636 : Forces 13 101 13 [1,7,0,9,10,4,11,0,6,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step230531 : Forces 13 101 12 [1,7,0,9,10,4,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step324633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324634⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324635⟩, True.intro⟩, step324636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324637 : Forces 13 101 13 [1,7,0,9,10,4,0,11,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step324638 : Forces 13 101 13 [1,7,12,9,10,4,0,11,6,0,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step324639 : Forces 13 101 13 [1,7,0,9,10,4,12,11,6,0,3,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step324640 : Forces 13 101 13 [1,7,0,9,10,4,0,11,6,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step230532 : Forces 13 101 12 [1,7,0,9,10,4,0,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step324637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324638⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324639⟩, True.intro⟩, True.intro⟩, step324640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230533 : Forces 13 101 12 [1,7,0,9,10,4,0,0,6,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step150921 : Forces 13 101 11 [1,7,0,9,10,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step230529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230530⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230531⟩, step230532⟩, True.intro⟩, step230533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230534 : Forces 13 101 12 [1,7,0,9,0,4,10,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step324641 : Forces 13 101 13 [1,7,11,9,0,4,10,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step391470 : Forces 13 101 14 [1,7,11,9,12,4,10,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step391471 : Forces 13 101 14 [1,7,11,9,12,4,10,13,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step391472 : Forces 13 101 14 [1,7,11,9,12,4,10,0,6,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step324642 : Forces 13 101 13 [1,7,11,9,12,4,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step391470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391471⟩, True.intro⟩, step391472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324643 : Forces 13 101 13 [1,7,11,9,0,4,10,12,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step324644 : Forces 13 101 13 [1,7,11,9,0,4,10,0,6,12,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step230535 : Forces 13 101 12 [1,7,11,9,0,4,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step324641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324642⟩, True.intro⟩, True.intro⟩, step324643⟩, True.intro⟩, step324644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324645 : Forces 13 101 13 [1,7,0,9,11,4,10,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step324646 : Forces 13 101 13 [1,7,12,9,11,4,10,0,6,0,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step391473 : Forces 13 101 14 [1,7,0,9,11,4,10,12,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step391474 : Forces 13 101 14 [1,7,13,9,11,4,10,12,6,0,3,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step391475 : Forces 13 101 14 [1,7,0,9,11,4,10,12,6,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step324647 : Forces 13 101 13 [1,7,0,9,11,4,10,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step391473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391474⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324648 : Forces 13 101 13 [1,7,0,9,11,4,10,0,6,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step230536 : Forces 13 101 12 [1,7,0,9,11,4,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step324645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324646⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324647⟩, True.intro⟩, step324648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324649 : Forces 13 101 13 [1,7,0,9,0,4,10,11,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step324650 : Forces 13 101 13 [1,7,12,9,0,4,10,11,6,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step324651 : Forces 13 101 13 [1,7,0,9,12,4,10,11,6,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step324652 : Forces 13 101 13 [1,7,0,9,0,4,10,11,6,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step230537 : Forces 13 101 12 [1,7,0,9,0,4,10,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step324649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324650⟩, True.intro⟩, step324651⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230538 : Forces 13 101 12 [1,7,0,9,0,4,10,0,6,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step150922 : Forces 13 101 11 [1,7,0,9,0,4,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step230534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230535⟩, True.intro⟩, step230536⟩, True.intro⟩, True.intro⟩, step230537⟩, True.intro⟩, step230538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230539 : Forces 13 101 12 [1,7,0,9,0,4,0,10,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step324653 : Forces 13 101 13 [1,7,11,9,0,4,0,10,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step324654 : Forces 13 101 13 [1,7,11,9,12,4,0,10,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step324655 : Forces 13 101 13 [1,7,11,9,0,4,12,10,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step324656 : Forces 13 101 13 [1,7,11,9,0,4,0,10,6,12,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step230540 : Forces 13 101 12 [1,7,11,9,0,4,0,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step324653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324654⟩, True.intro⟩, step324655⟩, True.intro⟩, True.intro⟩, step324656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324657 : Forces 13 101 13 [1,7,0,9,11,4,0,10,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step324658 : Forces 13 101 13 [1,7,12,9,11,4,0,10,6,0,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step324659 : Forces 13 101 13 [1,7,0,9,11,4,12,10,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step324660 : Forces 13 101 13 [1,7,0,9,11,4,0,10,6,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step230541 : Forces 13 101 12 [1,7,0,9,11,4,0,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step324657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324658⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324659⟩, True.intro⟩, True.intro⟩, step324660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324661 : Forces 13 101 13 [1,7,0,9,0,4,11,10,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step324662 : Forces 13 101 13 [1,7,12,9,0,4,11,10,6,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step324663 : Forces 13 101 13 [1,7,0,9,12,4,11,10,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step324664 : Forces 13 101 13 [1,7,0,9,0,4,11,10,6,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step230542 : Forces 13 101 12 [1,7,0,9,0,4,11,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step324661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324662⟩, True.intro⟩, step324663⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230543 : Forces 13 101 12 [1,7,0,9,0,4,0,10,6,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step150923 : Forces 13 101 11 [1,7,0,9,0,4,0,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step230539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230540⟩, True.intro⟩, step230541⟩, True.intro⟩, step230542⟩, True.intro⟩, True.intro⟩, step230543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150924 : Forces 13 101 11 [1,7,0,9,0,4,0,0,6,10,3,2] [] Required := by
  refine priced 33 [(2,p 0x65320e61e314824418820c2),(5,p 0x4d11ce61a314824318818c2),(1,p 0x99e39cc34529018c6)] ?_
  decide +kernel

theorem step88594 : Forces 13 101 10 [1,7,0,9,0,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step150919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150920⟩, True.intro⟩, step150921⟩, True.intro⟩, step150922⟩, step150923⟩, True.intro⟩, step150924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150925 : Forces 13 101 11 [1,7,0,0,9,4,0,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step230544 : Forces 13 101 12 [1,7,10,0,9,4,0,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step324665 : Forces 13 101 13 [1,7,10,11,9,4,0,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step426745 : Forces 13 101 15 [1,7,10,11,9,4,12,0,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step426746 : Forces 13 101 15 [1,7,10,11,9,4,12,14,6,0,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step426747 : Forces 13 101 15 [1,7,10,11,9,4,12,0,6,14,3,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step391476 : Forces 13 101 14 [1,7,10,11,9,4,12,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step426745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426746⟩, True.intro⟩, step426747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324666 : Forces 13 101 13 [1,7,10,11,9,4,12,0,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step391476
  decide +kernel

theorem step324667 : Forces 13 101 13 [1,7,10,11,9,4,0,12,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step324668 : Forces 13 101 13 [1,7,10,11,9,4,0,0,6,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step230545 : Forces 13 101 12 [1,7,10,11,9,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step324665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324666⟩, step324667⟩, True.intro⟩, step324668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324669 : Forces 13 101 13 [1,7,10,0,9,4,11,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step426748 : Forces 13 101 15 [1,7,10,12,9,4,11,0,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step426749 : Forces 13 101 15 [1,7,10,12,9,4,11,14,6,0,3,2] [] Required := by
  refine collision 2 5 6 9 31 ?_
  decide +kernel

theorem step426750 : Forces 13 101 15 [1,7,10,12,9,4,11,0,6,14,3,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step391477 : Forces 13 101 14 [1,7,10,12,9,4,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step426748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426749⟩, True.intro⟩, step426750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324670 : Forces 13 101 13 [1,7,10,12,9,4,11,0,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step391477
  decide +kernel

theorem step324671 : Forces 13 101 13 [1,7,10,0,9,4,11,12,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step324672 : Forces 13 101 13 [1,7,10,0,9,4,11,0,6,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step230546 : Forces 13 101 12 [1,7,10,0,9,4,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step324669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step324670⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324671⟩, True.intro⟩, step324672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230547 : Forces 13 101 12 [1,7,10,0,9,4,0,11,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step230548 : Forces 13 101 12 [1,7,10,0,9,4,0,0,6,11,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step150926 : Forces 13 101 11 [1,7,10,0,9,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step230544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step230545⟩, True.intro⟩, True.intro⟩, step230546⟩, step230547⟩, True.intro⟩, step230548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230549 : Forces 13 101 12 [1,7,0,10,9,4,0,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step230550 : Forces 13 101 12 [1,7,11,10,9,4,0,0,6,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step324673 : Forces 13 101 13 [1,7,0,10,9,4,11,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step324674 : Forces 13 101 13 [1,7,12,10,9,4,11,0,6,0,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step324675 : Forces 13 101 13 [1,7,0,10,9,4,11,12,6,0,3,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step324676 : Forces 13 101 13 [1,7,0,10,9,4,11,0,6,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step230551 : Forces 13 101 12 [1,7,0,10,9,4,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step324673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324674⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324675⟩, True.intro⟩, step324676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324677 : Forces 13 101 13 [1,7,0,10,9,4,0,11,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step324678 : Forces 13 101 13 [1,7,12,10,9,4,0,11,6,0,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step324679 : Forces 13 101 13 [1,7,0,10,9,4,12,11,6,0,3,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step324680 : Forces 13 101 13 [1,7,0,10,9,4,0,11,6,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step230552 : Forces 13 101 12 [1,7,0,10,9,4,0,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step324677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324678⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324679⟩, True.intro⟩, True.intro⟩, step324680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230553 : Forces 13 101 12 [1,7,0,10,9,4,0,0,6,11,3,2] [] Required := by
  refine priced 2 [(1,p 0x133c739820c6)] ?_
  decide +kernel

theorem step150927 : Forces 13 101 11 [1,7,0,10,9,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step230549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230550⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230551⟩, step230552⟩, True.intro⟩, step230553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230554 : Forces 13 101 12 [1,7,0,0,9,4,10,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step324681 : Forces 13 101 13 [1,7,11,0,9,4,10,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step324682 : Forces 13 101 13 [1,7,11,12,9,4,10,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step324683 : Forces 13 101 13 [1,7,11,0,9,4,10,12,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step324684 : Forces 13 101 13 [1,7,11,0,9,4,10,0,6,12,3,2] [] Required := by
  refine collision 4 7 8 12 23 ?_
  decide +kernel

theorem step230555 : Forces 13 101 12 [1,7,11,0,9,4,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step324681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step324682⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324683⟩, True.intro⟩, step324684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324685 : Forces 13 101 13 [1,7,0,11,9,4,10,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step324686 : Forces 13 101 13 [1,7,12,11,9,4,10,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step442399 : Forces 13 101 16 [1,7,0,11,9,4,10,12,6,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step442400 : Forces 13 101 16 [1,7,15,11,9,4,10,12,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 22 ?_
  decide +kernel

theorem step442401 : Forces 13 101 16 [1,7,0,11,9,4,10,12,6,15,3,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step426751 : Forces 13 101 15 [1,7,0,11,9,4,10,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step442399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442400⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391478 : Forces 13 101 14 [1,7,0,11,9,4,10,12,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step426751
  decide +kernel

theorem step324687 : Forces 13 101 13 [1,7,0,11,9,4,10,12,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step391478
  decide +kernel

theorem step324688 : Forces 13 101 13 [1,7,0,11,9,4,10,0,6,12,3,2] [] Required := by
  refine collision 4 7 8 12 23 ?_
  decide +kernel

theorem step230556 : Forces 13 101 12 [1,7,0,11,9,4,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step324685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324686⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324687⟩, True.intro⟩, step324688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324689 : Forces 13 101 13 [1,7,0,0,9,4,10,11,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step442402 : Forces 13 101 16 [1,7,12,0,9,4,10,11,6,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step442403 : Forces 13 101 16 [1,7,12,15,9,4,10,11,6,0,3,2] [] Required := by
  refine collision 2 4 6 9 27 ?_
  decide +kernel

theorem step442404 : Forces 13 101 16 [1,7,12,0,9,4,10,11,6,15,3,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step426752 : Forces 13 101 15 [1,7,12,0,9,4,10,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step442402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step442403⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391479 : Forces 13 101 14 [1,7,12,0,9,4,10,11,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step426752
  decide +kernel

theorem step324690 : Forces 13 101 13 [1,7,12,0,9,4,10,11,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step391479
  decide +kernel

theorem step324691 : Forces 13 101 13 [1,7,0,12,9,4,10,11,6,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step324692 : Forces 13 101 13 [1,7,0,0,9,4,10,11,6,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step230557 : Forces 13 101 12 [1,7,0,0,9,4,10,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step324689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324690⟩, step324691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230558 : Forces 13 101 12 [1,7,0,0,9,4,10,0,6,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step150928 : Forces 13 101 11 [1,7,0,0,9,4,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step230554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230555⟩, step230556⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230557⟩, True.intro⟩, step230558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230559 : Forces 13 101 12 [1,7,0,0,9,4,0,10,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step324693 : Forces 13 101 13 [1,7,11,0,9,4,0,10,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step426753 : Forces 13 101 15 [1,7,11,12,9,4,0,10,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step426754 : Forces 13 101 15 [1,7,11,12,9,4,14,10,6,0,3,2] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step426755 : Forces 13 101 15 [1,7,11,12,9,4,0,10,6,14,3,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step391480 : Forces 13 101 14 [1,7,11,12,9,4,0,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step426753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426754⟩, True.intro⟩, True.intro⟩, step426755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324694 : Forces 13 101 13 [1,7,11,12,9,4,0,10,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step391480
  decide +kernel

theorem step324695 : Forces 13 101 13 [1,7,11,0,9,4,12,10,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step324696 : Forces 13 101 13 [1,7,11,0,9,4,0,10,6,12,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step230560 : Forces 13 101 12 [1,7,11,0,9,4,0,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step324693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step324694⟩, True.intro⟩, True.intro⟩, step324695⟩, True.intro⟩, True.intro⟩, step324696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324697 : Forces 13 101 13 [1,7,0,11,9,4,0,10,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step324698 : Forces 13 101 13 [1,7,12,11,9,4,0,10,6,0,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step324699 : Forces 13 101 13 [1,7,0,11,9,4,12,10,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step426756 : Forces 13 101 15 [1,7,0,11,9,4,0,10,6,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step426757 : Forces 13 101 15 [1,7,14,11,9,4,0,10,6,12,3,2] [] Required := by
  refine collision 1 3 8 11 21 ?_
  decide +kernel

theorem step426758 : Forces 13 101 15 [1,7,0,11,9,4,14,10,6,12,3,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step391481 : Forces 13 101 14 [1,7,0,11,9,4,0,10,6,12,3,2] [] Required := by
  refine splitGap ?_ step426756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426757⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426758⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324700 : Forces 13 101 13 [1,7,0,11,9,4,0,10,6,12,3,2] [] Required := by
  refine advance 4 6 ?_ step391481
  decide +kernel

theorem step230561 : Forces 13 101 12 [1,7,0,11,9,4,0,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step324697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324698⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324699⟩, True.intro⟩, True.intro⟩, step324700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324701 : Forces 13 101 13 [1,7,0,0,9,4,11,10,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step426759 : Forces 13 101 15 [1,7,12,0,9,4,11,10,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step426760 : Forces 13 101 15 [1,7,12,14,9,4,11,10,6,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step426761 : Forces 13 101 15 [1,7,12,0,9,4,11,10,6,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step391482 : Forces 13 101 14 [1,7,12,0,9,4,11,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step426759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426760⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324702 : Forces 13 101 13 [1,7,12,0,9,4,11,10,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step391482
  decide +kernel

theorem step324703 : Forces 13 101 13 [1,7,0,12,9,4,11,10,6,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step324704 : Forces 13 101 13 [1,7,0,0,9,4,11,10,6,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step230562 : Forces 13 101 12 [1,7,0,0,9,4,11,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step324701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324702⟩, step324703⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230563 : Forces 13 101 12 [1,7,0,0,9,4,0,10,6,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step150929 : Forces 13 101 11 [1,7,0,0,9,4,0,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step230559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230560⟩, step230561⟩, True.intro⟩, True.intro⟩, step230562⟩, True.intro⟩, True.intro⟩, step230563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150930 : Forces 13 101 11 [1,7,0,0,9,4,0,0,6,10,3,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step88595 : Forces 13 101 10 [1,7,0,0,9,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step150925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150926⟩, step150927⟩, True.intro⟩, True.intro⟩, step150928⟩, step150929⟩, True.intro⟩, step150930⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
