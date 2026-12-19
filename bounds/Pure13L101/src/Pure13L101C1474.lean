import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40726 : Forces 13 101 9 [1,4,0,6,0,0,0,7,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step40727 : Forces 13 101 9 [1,4,8,6,0,0,0,7,0,3,0,2] [] Required := by
  refine priced 40 [(1,p 0x64c5a8c98941554f18a40c51852882942),(2,p 0x64c5a8c9494154cf18a40a51852882942),(5,p 0xc98b51325282279a2948)] ?_
  decide +kernel

theorem step84560 : Forces 13 101 10 [1,4,0,6,8,0,0,7,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831439882c518828c2),(1,p 0x64c5a8c929413447314318824418820c2),(1,p 0x3262d44c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step84561 : Forces 13 101 10 [1,4,9,6,8,0,0,7,0,3,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step145606 : Forces 13 101 11 [1,4,0,6,8,9,0,7,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step145607 : Forces 13 101 11 [1,4,10,6,8,9,0,7,0,3,0,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step145608 : Forces 13 101 11 [1,4,0,6,8,9,10,7,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step145609 : Forces 13 101 11 [1,4,0,6,8,9,0,7,10,3,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step224506 : Forces 13 101 12 [1,4,0,6,8,9,0,7,0,3,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step224507 : Forces 13 101 12 [1,4,11,6,8,9,0,7,0,3,10,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step448043 : Forces 13 101 17 [1,4,0,6,8,9,11,7,0,3,10,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448044 : Forces 13 101 17 [1,4,16,6,8,9,11,7,0,3,10,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step448045 : Forces 13 101 17 [1,4,0,6,8,9,11,7,16,3,10,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step440889 : Forces 13 101 16 [1,4,0,6,8,9,11,7,0,3,10,2] [] Required := by
  refine splitGap ?_ step448043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448044⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448045⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423694 : Forces 13 101 15 [1,4,0,6,8,9,11,7,0,3,10,2] [] Required := by
  refine advance 9 12 ?_ step440889
  decide +kernel

theorem step386970 : Forces 13 101 14 [1,4,0,6,8,9,11,7,0,3,10,2] [] Required := by
  refine advance 3 5 ?_ step423694
  decide +kernel

theorem step317991 : Forces 13 101 13 [1,4,0,6,8,9,11,7,0,3,10,2] [] Required := by
  refine advance 9 11 ?_ step386970
  decide +kernel

theorem step224508 : Forces 13 101 12 [1,4,0,6,8,9,11,7,0,3,10,2] [] Required := by
  refine advance 10 12 ?_ step317991
  decide +kernel

theorem step224509 : Forces 13 101 12 [1,4,0,6,8,9,0,7,11,3,10,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step145610 : Forces 13 101 11 [1,4,0,6,8,9,0,7,0,3,10,2] [] Required := by
  refine splitGap ?_ step224506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224507⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224508⟩, True.intro⟩, step224509⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84562 : Forces 13 101 10 [1,4,0,6,8,9,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step145606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145607⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145608⟩, True.intro⟩, step145609⟩, True.intro⟩, step145610⟩, True.intro⟩
  decide +kernel

theorem step145611 : Forces 13 101 11 [1,4,0,6,8,0,9,7,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step145612 : Forces 13 101 11 [1,4,10,6,8,0,9,7,0,3,0,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step224510 : Forces 13 101 12 [1,4,0,6,8,10,9,7,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step224511 : Forces 13 101 12 [1,4,11,6,8,10,9,7,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step224512 : Forces 13 101 12 [1,4,0,6,8,10,9,7,11,3,0,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step224513 : Forces 13 101 12 [1,4,0,6,8,10,9,7,0,3,11,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step145613 : Forces 13 101 11 [1,4,0,6,8,10,9,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step224510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224512⟩, True.intro⟩, step224513⟩, True.intro⟩
  decide +kernel

theorem step145614 : Forces 13 101 11 [1,4,0,6,8,0,9,7,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step224514 : Forces 13 101 12 [1,4,0,6,8,0,9,7,0,3,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step224515 : Forces 13 101 12 [1,4,11,6,8,0,9,7,0,3,10,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step450195 : Forces 13 101 18 [1,4,0,6,8,11,9,7,0,3,10,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450196 : Forces 13 101 18 [1,4,17,6,8,11,9,7,0,3,10,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step450197 : Forces 13 101 18 [1,4,0,6,8,11,9,7,17,3,10,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step448046 : Forces 13 101 17 [1,4,0,6,8,11,9,7,0,3,10,2] [] Required := by
  refine splitGap ?_ step450195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450196⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450197⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440890 : Forces 13 101 16 [1,4,0,6,8,11,9,7,0,3,10,2] [] Required := by
  refine advance 6 8 ?_ step448046
  decide +kernel

theorem step423695 : Forces 13 101 15 [1,4,0,6,8,11,9,7,0,3,10,2] [] Required := by
  refine advance 9 12 ?_ step440890
  decide +kernel

theorem step386971 : Forces 13 101 14 [1,4,0,6,8,11,9,7,0,3,10,2] [] Required := by
  refine advance 3 5 ?_ step423695
  decide +kernel

theorem step317992 : Forces 13 101 13 [1,4,0,6,8,11,9,7,0,3,10,2] [] Required := by
  refine advance 9 11 ?_ step386971
  decide +kernel

theorem step224516 : Forces 13 101 12 [1,4,0,6,8,11,9,7,0,3,10,2] [] Required := by
  refine advance 10 12 ?_ step317992
  decide +kernel

theorem step224517 : Forces 13 101 12 [1,4,0,6,8,0,9,7,11,3,10,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step145615 : Forces 13 101 11 [1,4,0,6,8,0,9,7,0,3,10,2] [] Required := by
  refine splitGap ?_ step224514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224515⟩, True.intro⟩, True.intro⟩, step224516⟩, True.intro⟩, True.intro⟩, step224517⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84563 : Forces 13 101 10 [1,4,0,6,8,0,9,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step145611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145612⟩, True.intro⟩, True.intro⟩, step145613⟩, True.intro⟩, True.intro⟩, step145614⟩, True.intro⟩, step145615⟩, True.intro⟩
  decide +kernel

theorem step84564 : Forces 13 101 10 [1,4,0,6,8,0,0,7,9,3,0,2] [] Required := by
  refine priced 9998 [(1034,p 0x3262d4316918b41544831439882c518828c2),(173,p 0x19316a18b4913c6314318824318818c2),(172,p 0x64c5a879a318a)] ?_
  decide +kernel

theorem step84565 : Forces 13 101 10 [1,4,0,6,8,0,0,7,0,3,9,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step40728 : Forces 13 101 9 [1,4,0,6,8,0,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step84560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84561⟩, True.intro⟩, True.intro⟩, step84562⟩, step84563⟩, True.intro⟩, step84564⟩, True.intro⟩, step84565⟩, True.intro⟩
  decide +kernel

theorem step84566 : Forces 13 101 10 [1,4,0,6,0,8,0,7,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step84567 : Forces 13 101 10 [1,4,9,6,0,8,0,7,0,3,0,2] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step145616 : Forces 13 101 11 [1,4,0,6,9,8,0,7,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step145617 : Forces 13 101 11 [1,4,10,6,9,8,0,7,0,3,0,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step145618 : Forces 13 101 11 [1,4,0,6,9,8,10,7,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step145619 : Forces 13 101 11 [1,4,0,6,9,8,0,7,10,3,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step145620 : Forces 13 101 11 [1,4,0,6,9,8,0,7,0,3,10,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step84568 : Forces 13 101 10 [1,4,0,6,9,8,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step145616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145617⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145618⟩, True.intro⟩, step145619⟩, True.intro⟩, step145620⟩, True.intro⟩
  decide +kernel

theorem step145621 : Forces 13 101 11 [1,4,0,6,0,8,9,7,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step145622 : Forces 13 101 11 [1,4,10,6,0,8,9,7,0,3,0,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step145623 : Forces 13 101 11 [1,4,0,6,10,8,9,7,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step145624 : Forces 13 101 11 [1,4,0,6,0,8,9,7,10,3,0,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step224518 : Forces 13 101 12 [1,4,0,6,0,8,9,7,0,3,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step224519 : Forces 13 101 12 [1,4,11,6,0,8,9,7,0,3,10,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step224520 : Forces 13 101 12 [1,4,0,6,11,8,9,7,0,3,10,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step224521 : Forces 13 101 12 [1,4,0,6,0,8,9,7,11,3,10,2] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step145625 : Forces 13 101 11 [1,4,0,6,0,8,9,7,0,3,10,2] [] Required := by
  refine splitGap ?_ step224518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224519⟩, True.intro⟩, step224520⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224521⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84569 : Forces 13 101 10 [1,4,0,6,0,8,9,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step145621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145622⟩, True.intro⟩, step145623⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145624⟩, True.intro⟩, step145625⟩, True.intro⟩
  decide +kernel

theorem step84570 : Forces 13 101 10 [1,4,0,6,0,8,0,7,9,3,0,2] [] Required := by
  refine priced 10002 [(417,p 0x3262d4316918b41528e622394834518828c2),(729,p 0x3262d4316918b41520e61e31482c418820c2),(104,p 0x3262d4316918b4111ce61a31482c418820c2)] ?_
  decide +kernel

theorem step145626 : Forces 13 101 11 [1,4,0,6,0,8,0,7,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step145627 : Forces 13 101 11 [1,4,10,6,0,8,0,7,0,3,9,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step386972 : Forces 13 101 14 [1,4,0,6,10,8,0,7,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step386973 : Forces 13 101 14 [1,4,13,6,10,8,0,7,0,3,9,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step440891 : Forces 13 101 16 [1,4,0,6,10,8,13,7,0,3,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step440892 : Forces 13 101 16 [1,4,15,6,10,8,13,7,0,3,9,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step440893 : Forces 13 101 16 [1,4,0,6,10,8,13,7,15,3,9,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step423696 : Forces 13 101 15 [1,4,0,6,10,8,13,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step440891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440893⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386974 : Forces 13 101 14 [1,4,0,6,10,8,13,7,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step423696
  decide +kernel

theorem step386975 : Forces 13 101 14 [1,4,0,6,10,8,0,7,13,3,9,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step317993 : Forces 13 101 13 [1,4,0,6,10,8,0,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step386972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386973⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386974⟩, True.intro⟩, step386975⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224522 : Forces 13 101 12 [1,4,0,6,10,8,0,7,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step317993
  decide +kernel

theorem step145628 : Forces 13 101 11 [1,4,0,6,10,8,0,7,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step224522
  decide +kernel

theorem step386976 : Forces 13 101 14 [1,4,0,6,0,8,10,7,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step386977 : Forces 13 101 14 [1,4,13,6,0,8,10,7,0,3,9,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step440894 : Forces 13 101 16 [1,4,0,6,13,8,10,7,0,3,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step440895 : Forces 13 101 16 [1,4,15,6,13,8,10,7,0,3,9,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step440896 : Forces 13 101 16 [1,4,0,6,13,8,10,7,15,3,9,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step423697 : Forces 13 101 15 [1,4,0,6,13,8,10,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step440894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440895⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440896⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386978 : Forces 13 101 14 [1,4,0,6,13,8,10,7,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step423697
  decide +kernel

theorem step386979 : Forces 13 101 14 [1,4,0,6,0,8,10,7,13,3,9,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step317994 : Forces 13 101 13 [1,4,0,6,0,8,10,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step386976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386977⟩, True.intro⟩, step386978⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386979⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224523 : Forces 13 101 12 [1,4,0,6,0,8,10,7,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step317994
  decide +kernel

theorem step145629 : Forces 13 101 11 [1,4,0,6,0,8,10,7,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step224523
  decide +kernel

theorem step145630 : Forces 13 101 11 [1,4,0,6,0,8,0,7,10,3,9,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step84571 : Forces 13 101 10 [1,4,0,6,0,8,0,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step145626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145627⟩, True.intro⟩, step145628⟩, True.intro⟩, step145629⟩, True.intro⟩, step145630⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40729 : Forces 13 101 9 [1,4,0,6,0,8,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step84566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84567⟩, True.intro⟩, step84568⟩, True.intro⟩, step84569⟩, True.intro⟩, step84570⟩, True.intro⟩, step84571⟩, True.intro⟩
  decide +kernel

theorem step84572 : Forces 13 101 10 [1,4,0,6,0,0,8,7,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step84573 : Forces 13 101 10 [1,4,9,6,0,0,8,7,0,3,0,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step84574 : Forces 13 101 10 [1,4,0,6,9,0,8,7,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step145631 : Forces 13 101 11 [1,4,0,6,0,9,8,7,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step145632 : Forces 13 101 11 [1,4,10,6,0,9,8,7,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step224524 : Forces 13 101 12 [1,4,0,6,10,9,8,7,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step224525 : Forces 13 101 12 [1,4,11,6,10,9,8,7,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step224526 : Forces 13 101 12 [1,4,0,6,10,9,8,7,11,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d02c518828c2),(1,p 0x64c5a862d224418820c2),(1,p 0x3262d41c318818c2)] ?_
  decide +kernel

theorem step224527 : Forces 13 101 12 [1,4,0,6,10,9,8,7,0,3,11,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step145633 : Forces 13 101 11 [1,4,0,6,10,9,8,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step224524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224525⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224526⟩, True.intro⟩, step224527⟩, True.intro⟩
  decide +kernel

theorem step145634 : Forces 13 101 11 [1,4,0,6,0,9,8,7,10,3,0,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step145635 : Forces 13 101 11 [1,4,0,6,0,9,8,7,0,3,10,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step84575 : Forces 13 101 10 [1,4,0,6,0,9,8,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step145631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145632⟩, True.intro⟩, step145633⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145634⟩, True.intro⟩, step145635⟩, True.intro⟩
  decide +kernel

theorem step84576 : Forces 13 101 10 [1,4,0,6,0,0,8,7,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step145636 : Forces 13 101 11 [1,4,0,6,0,0,8,7,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step145637 : Forces 13 101 11 [1,4,10,6,0,0,8,7,0,3,9,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step386980 : Forces 13 101 14 [1,4,0,6,10,0,8,7,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step386981 : Forces 13 101 14 [1,4,13,6,10,0,8,7,0,3,9,2] [] Required := by
  refine priced 4 [(1,p 0x1525281e318a),(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step450198 : Forces 13 101 18 [1,4,0,6,10,13,8,7,0,3,9,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450199 : Forces 13 101 18 [1,4,17,6,10,13,8,7,0,3,9,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step450200 : Forces 13 101 18 [1,4,0,6,10,13,8,7,17,3,9,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step448047 : Forces 13 101 17 [1,4,0,6,10,13,8,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step450198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450199⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450200⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440897 : Forces 13 101 16 [1,4,0,6,10,13,8,7,0,3,9,2] [] Required := by
  refine advance 3 5 ?_ step448047
  decide +kernel

theorem step423698 : Forces 13 101 15 [1,4,0,6,10,13,8,7,0,3,9,2] [] Required := by
  refine advance 6 8 ?_ step440897
  decide +kernel

theorem step386982 : Forces 13 101 14 [1,4,0,6,10,13,8,7,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step423698
  decide +kernel

theorem step386983 : Forces 13 101 14 [1,4,0,6,10,0,8,7,13,3,9,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step317995 : Forces 13 101 13 [1,4,0,6,10,0,8,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step386980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386981⟩, True.intro⟩, True.intro⟩, step386982⟩, True.intro⟩, True.intro⟩, step386983⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224528 : Forces 13 101 12 [1,4,0,6,10,0,8,7,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step317995
  decide +kernel

theorem step145638 : Forces 13 101 11 [1,4,0,6,10,0,8,7,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step224528
  decide +kernel

theorem step386984 : Forces 13 101 14 [1,4,0,6,0,10,8,7,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step386985 : Forces 13 101 14 [1,4,13,6,0,10,8,7,0,3,9,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step448048 : Forces 13 101 17 [1,4,0,6,13,10,8,7,0,3,9,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450201 : Forces 13 101 18 [1,4,16,6,13,10,8,7,0,3,9,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step450202 : Forces 13 101 18 [1,4,16,6,13,10,8,7,17,3,9,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step448049 : Forces 13 101 17 [1,4,16,6,13,10,8,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step450201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450202⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step448050 : Forces 13 101 17 [1,4,0,6,13,10,8,7,16,3,9,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step440898 : Forces 13 101 16 [1,4,0,6,13,10,8,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step448048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448049⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448050⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423699 : Forces 13 101 15 [1,4,0,6,13,10,8,7,0,3,9,2] [] Required := by
  refine advance 6 8 ?_ step440898
  decide +kernel

theorem step386986 : Forces 13 101 14 [1,4,0,6,13,10,8,7,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step423699
  decide +kernel

theorem step386987 : Forces 13 101 14 [1,4,0,6,0,10,8,7,13,3,9,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step317996 : Forces 13 101 13 [1,4,0,6,0,10,8,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step386984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386985⟩, True.intro⟩, step386986⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386987⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224529 : Forces 13 101 12 [1,4,0,6,0,10,8,7,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step317996
  decide +kernel

theorem step145639 : Forces 13 101 11 [1,4,0,6,0,10,8,7,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step224529
  decide +kernel

theorem step145640 : Forces 13 101 11 [1,4,0,6,0,0,8,7,10,3,9,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step84577 : Forces 13 101 10 [1,4,0,6,0,0,8,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step145636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145637⟩, True.intro⟩, step145638⟩, step145639⟩, True.intro⟩, True.intro⟩, step145640⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40730 : Forces 13 101 9 [1,4,0,6,0,0,8,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step84572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84573⟩, True.intro⟩, step84574⟩, step84575⟩, True.intro⟩, True.intro⟩, step84576⟩, True.intro⟩, step84577⟩, True.intro⟩
  decide +kernel

theorem step40731 : Forces 13 101 9 [1,4,0,6,0,0,0,7,8,3,0,2] [] Required := by
  refine priced 10000 [(111,p 0x64c5a862d2316832aa641482c518828c2),(556,p 0x64c5a862d23168269a239482c518828c2),(222,p 0x64c5a862d231682689e314824418820c2),(222,p 0x3262d431692689e314824418820c2),(222,p 0x3262d431692279a314824418820c2)] ?_
  decide +kernel

theorem step84578 : Forces 13 101 10 [1,4,0,6,0,0,0,7,0,3,8,2] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step84579 : Forces 13 101 10 [1,4,9,6,0,0,0,7,0,3,8,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step317997 : Forces 13 101 13 [1,4,0,6,9,0,0,7,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step317998 : Forces 13 101 13 [1,4,12,6,9,0,0,7,0,3,8,2] [] Required := by
  refine priced 9 [(1,p 0xc9894134483143188),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step423700 : Forces 13 101 15 [1,4,0,6,9,12,0,7,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step423701 : Forces 13 101 15 [1,4,14,6,9,12,0,7,0,3,8,2] [] Required := by
  refine priced 7 [(1,p 0x192d282241cc)] ?_
  decide +kernel

theorem step423702 : Forces 13 101 15 [1,4,0,6,9,12,14,7,0,3,8,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step423703 : Forces 13 101 15 [1,4,0,6,9,12,0,7,14,3,8,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step386988 : Forces 13 101 14 [1,4,0,6,9,12,0,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step423700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423701⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423702⟩, True.intro⟩, step423703⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317999 : Forces 13 101 13 [1,4,0,6,9,12,0,7,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step386988
  decide +kernel

theorem step423704 : Forces 13 101 15 [1,4,0,6,9,0,12,7,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step423705 : Forces 13 101 15 [1,4,14,6,9,0,12,7,0,3,8,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step448051 : Forces 13 101 17 [1,4,0,6,9,14,12,7,0,3,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448052 : Forces 13 101 17 [1,4,16,6,9,14,12,7,0,3,8,2] [] Required := by
  refine collision 1 4 5 7 26 ?_
  decide +kernel

theorem step448053 : Forces 13 101 17 [1,4,0,6,9,14,12,7,16,3,8,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step440899 : Forces 13 101 16 [1,4,0,6,9,14,12,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step448051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448052⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448053⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423706 : Forces 13 101 15 [1,4,0,6,9,14,12,7,0,3,8,2] [] Required := by
  refine advance 3 5 ?_ step440899
  decide +kernel

theorem step423707 : Forces 13 101 15 [1,4,0,6,9,0,12,7,14,3,8,2] [] Required := by
  refine priced 9 [(1,p 0x44731431882c518828c2),(3,p 0x318c)] ?_
  decide +kernel

theorem step386989 : Forces 13 101 14 [1,4,0,6,9,0,12,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step423704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423705⟩, True.intro⟩, True.intro⟩, step423706⟩, True.intro⟩, True.intro⟩, step423707⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318000 : Forces 13 101 13 [1,4,0,6,9,0,12,7,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step386989
  decide +kernel

theorem step318001 : Forces 13 101 13 [1,4,0,6,9,0,0,7,12,3,8,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step224530 : Forces 13 101 12 [1,4,0,6,9,0,0,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step317997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317998⟩, True.intro⟩, True.intro⟩, step317999⟩, step318000⟩, True.intro⟩, step318001⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145641 : Forces 13 101 11 [1,4,0,6,9,0,0,7,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step224530
  decide +kernel

theorem step84580 : Forces 13 101 10 [1,4,0,6,9,0,0,7,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step145641
  decide +kernel

theorem step318002 : Forces 13 101 13 [1,4,0,6,0,9,0,7,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step318003 : Forces 13 101 13 [1,4,12,6,0,9,0,7,0,3,8,2] [] Required := by
  refine priced 5 [(1,p 0xb94941120e61a2948),(1,p 0x739c294a)] ?_
  decide +kernel

theorem step423708 : Forces 13 101 15 [1,4,0,6,12,9,0,7,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step423709 : Forces 13 101 15 [1,4,14,6,12,9,0,7,0,3,8,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step423710 : Forces 13 101 15 [1,4,0,6,12,9,14,7,0,3,8,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step423711 : Forces 13 101 15 [1,4,0,6,12,9,0,7,14,3,8,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step386990 : Forces 13 101 14 [1,4,0,6,12,9,0,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step423708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423709⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423710⟩, True.intro⟩, step423711⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318004 : Forces 13 101 13 [1,4,0,6,12,9,0,7,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step386990
  decide +kernel

theorem step423712 : Forces 13 101 15 [1,4,0,6,0,9,12,7,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step423713 : Forces 13 101 15 [1,4,14,6,0,9,12,7,0,3,8,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step440900 : Forces 13 101 16 [1,4,0,6,14,9,12,7,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step440901 : Forces 13 101 16 [1,4,15,6,14,9,12,7,0,3,8,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step440902 : Forces 13 101 16 [1,4,0,6,14,9,12,7,15,3,8,2] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step423714 : Forces 13 101 15 [1,4,0,6,14,9,12,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step440900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440901⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440902⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423715 : Forces 13 101 15 [1,4,0,6,0,9,12,7,14,3,8,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step386991 : Forces 13 101 14 [1,4,0,6,0,9,12,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step423712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423713⟩, True.intro⟩, step423714⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423715⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318005 : Forces 13 101 13 [1,4,0,6,0,9,12,7,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step386991
  decide +kernel

theorem step318006 : Forces 13 101 13 [1,4,0,6,0,9,0,7,12,3,8,2] [] Required := by
  refine priced 9999 [(588,p 0x1520e62239482c518820c2),(588,p 0x1120e61e314824418820c2),(589,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step224531 : Forces 13 101 12 [1,4,0,6,0,9,0,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step318002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318003⟩, True.intro⟩, step318004⟩, True.intro⟩, step318005⟩, True.intro⟩, step318006⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145642 : Forces 13 101 11 [1,4,0,6,0,9,0,7,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step224531
  decide +kernel

theorem step84581 : Forces 13 101 10 [1,4,0,6,0,9,0,7,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step145642
  decide +kernel

theorem step318007 : Forces 13 101 13 [1,4,0,6,0,0,9,7,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step318008 : Forces 13 101 13 [1,4,12,6,0,0,9,7,0,3,8,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step423716 : Forces 13 101 15 [1,4,0,6,12,0,9,7,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step423717 : Forces 13 101 15 [1,4,14,6,12,0,9,7,0,3,8,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step440903 : Forces 13 101 16 [1,4,0,6,12,14,9,7,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step440904 : Forces 13 101 16 [1,4,15,6,12,14,9,7,0,3,8,2] [] Required := by
  refine collision 0 4 4 6 26 ?_
  decide +kernel

theorem step440905 : Forces 13 101 16 [1,4,0,6,12,14,9,7,15,3,8,2] [] Required := by
  refine collision 4 6 8 11 26 ?_
  decide +kernel

theorem step423718 : Forces 13 101 15 [1,4,0,6,12,14,9,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step440903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440905⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423719 : Forces 13 101 15 [1,4,0,6,12,0,9,7,14,3,8,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step386992 : Forces 13 101 14 [1,4,0,6,12,0,9,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step423716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423717⟩, True.intro⟩, True.intro⟩, step423718⟩, True.intro⟩, True.intro⟩, step423719⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318009 : Forces 13 101 13 [1,4,0,6,12,0,9,7,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step386992
  decide +kernel

theorem step423720 : Forces 13 101 15 [1,4,0,6,0,12,9,7,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step440906 : Forces 13 101 16 [1,4,14,6,0,12,9,7,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step440907 : Forces 13 101 16 [1,4,14,6,15,12,9,7,0,3,8,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step440908 : Forces 13 101 16 [1,4,14,6,0,12,9,7,15,3,8,2] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step423721 : Forces 13 101 15 [1,4,14,6,0,12,9,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step440906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440907⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440909 : Forces 13 101 16 [1,4,0,6,14,12,9,7,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step440910 : Forces 13 101 16 [1,4,15,6,14,12,9,7,0,3,8,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step440911 : Forces 13 101 16 [1,4,0,6,14,12,9,7,15,3,8,2] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step423722 : Forces 13 101 15 [1,4,0,6,14,12,9,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step440909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440911⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423723 : Forces 13 101 15 [1,4,0,6,0,12,9,7,14,3,8,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step386993 : Forces 13 101 14 [1,4,0,6,0,12,9,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step423720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423721⟩, True.intro⟩, step423722⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423723⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318010 : Forces 13 101 13 [1,4,0,6,0,12,9,7,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step386993
  decide +kernel

theorem step318011 : Forces 13 101 13 [1,4,0,6,0,0,9,7,12,3,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step224532 : Forces 13 101 12 [1,4,0,6,0,0,9,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step318007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318008⟩, True.intro⟩, step318009⟩, step318010⟩, True.intro⟩, True.intro⟩, step318011⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145643 : Forces 13 101 11 [1,4,0,6,0,0,9,7,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step224532
  decide +kernel

theorem step84582 : Forces 13 101 10 [1,4,0,6,0,0,9,7,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step145643
  decide +kernel

theorem step84583 : Forces 13 101 10 [1,4,0,6,0,0,0,7,9,3,8,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step40732 : Forces 13 101 9 [1,4,0,6,0,0,0,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step84578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84579⟩, True.intro⟩, step84580⟩, step84581⟩, step84582⟩, True.intro⟩, step84583⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18375 : Forces 13 101 8 [1,4,0,6,0,0,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step40726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40727⟩, True.intro⟩, step40728⟩, step40729⟩, step40730⟩, True.intro⟩, step40731⟩, True.intro⟩, step40732⟩, True.intro⟩
  decide +kernel

theorem step18376 : Forces 13 101 8 [1,4,0,6,0,0,0,0,7,3,0,2] [] Required := by
  refine priced 20 [(2,p 0xc98b50c5a4baa89e39482c418820c2),(1,p 0xc98b50c5a4aa279e314824418820c2),(1,p 0x1a294a)] ?_
  decide +kernel

theorem step40733 : Forces 13 101 9 [1,4,0,6,0,0,0,0,0,3,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca69a239482c518828c2),(1,p 0x329a689e314824418820c2),(1,p 0x269a279a29481c318818c2)] ?_
  decide +kernel

theorem step40734 : Forces 13 101 9 [1,4,8,6,0,0,0,0,0,3,7,2] [] Required := by
  refine collision 1 3 9 12 12 ?_
  decide +kernel

theorem step40735 : Forces 13 101 9 [1,4,0,6,8,0,0,0,0,3,7,2] [] Required := by
  refine priced 10002 [(417,p 0x1965544731439882c518828c2),(833,p 0x195513c731431882c418820c2),(417,p 0x5513c631818c6),(2500,p 0x89e318c)] ?_
  decide +kernel

theorem step40736 : Forces 13 101 9 [1,4,0,6,0,8,0,0,0,3,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x195511ce61a314824418820c2),(3333,p 0x44739c294a),(1667,p 0x39ce)] ?_
  decide +kernel

theorem step224533 : Forces 13 101 12 [1,4,0,6,0,0,8,0,0,3,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step224534 : Forces 13 101 12 [1,4,11,6,0,0,8,0,0,3,7,2] [] Required := by
  refine priced 10 [(1,p 0x32a90838f3452902946),(1,p 0x134c841c79a2948),(1,p 0x134c841c7962948)] ?_
  decide +kernel

theorem step386994 : Forces 13 101 14 [1,4,0,6,11,0,8,0,0,3,7,2] [13] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step386995 : Forces 13 101 14 [1,4,13,6,11,0,8,0,0,3,7,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step423724 : Forces 13 101 15 [1,4,0,6,11,13,8,0,0,3,7,2] [14] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step423725 : Forces 13 101 15 [1,4,14,6,11,13,8,0,0,3,7,2] [] Required := by
  refine collision 1 4 4 6 24 ?_
  decide +kernel

theorem step440912 : Forces 13 101 16 [1,4,0,6,11,13,8,14,0,3,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step440913 : Forces 13 101 16 [1,4,15,6,11,13,8,14,0,3,7,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step440914 : Forces 13 101 16 [1,4,0,6,11,13,8,14,15,3,7,2] [] Required := by
  refine collision 4 7 7 10 32 ?_
  decide +kernel

theorem step423726 : Forces 13 101 15 [1,4,0,6,11,13,8,14,0,3,7,2] [] Required := by
  refine splitGap ?_ step440912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440914⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423727 : Forces 13 101 15 [1,4,0,6,11,13,8,0,14,3,7,2] [] Required := by
  refine collision 4 6 8 11 24 ?_
  decide +kernel

theorem step386996 : Forces 13 101 14 [1,4,0,6,11,13,8,0,0,3,7,2] [] Required := by
  refine splitGap ?_ step423724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423725⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423726⟩, step423727⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423728 : Forces 13 101 15 [1,4,0,6,11,0,8,13,0,3,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step423729 : Forces 13 101 15 [1,4,14,6,11,0,8,13,0,3,7,2] [] Required := by
  refine priced 10001 [(1429,p 0x1925281e398a),(1428,p 0x29291e318a)] ?_
  decide +kernel

theorem step440915 : Forces 13 101 16 [1,4,0,6,11,14,8,13,0,3,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step440916 : Forces 13 101 16 [1,4,15,6,11,14,8,13,0,3,7,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step440917 : Forces 13 101 16 [1,4,0,6,11,14,8,13,15,3,7,2] [] Required := by
  refine collision 4 6 8 11 25 ?_
  decide +kernel

theorem step423730 : Forces 13 101 15 [1,4,0,6,11,14,8,13,0,3,7,2] [] Required := by
  refine splitGap ?_ step440915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440916⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440917⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423731 : Forces 13 101 15 [1,4,0,6,11,0,8,13,14,3,7,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step386997 : Forces 13 101 14 [1,4,0,6,11,0,8,13,0,3,7,2] [] Required := by
  refine splitGap ?_ step423728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423729⟩, True.intro⟩, True.intro⟩, step423730⟩, True.intro⟩, True.intro⟩, step423731⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386998 : Forces 13 101 14 [1,4,0,6,11,0,8,0,13,3,7,2] [] Required := by
  refine priced 1 [(1,p 0x10840631818c6)] ?_
  decide +kernel

theorem step318012 : Forces 13 101 13 [1,4,0,6,11,0,8,0,0,3,7,2] [] Required := by
  refine splitGap ?_ step386994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386995⟩, True.intro⟩, True.intro⟩, step386996⟩, True.intro⟩, step386997⟩, step386998⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224535 : Forces 13 101 12 [1,4,0,6,11,0,8,0,0,3,7,2] [] Required := by
  refine advance 9 12 ?_ step318012
  decide +kernel

theorem step386999 : Forces 13 101 14 [1,4,0,6,0,11,8,0,0,3,7,2] [13] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step387000 : Forces 13 101 14 [1,4,13,6,0,11,8,0,0,3,7,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step387001 : Forces 13 101 14 [1,4,0,6,13,11,8,0,0,3,7,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step423732 : Forces 13 101 15 [1,4,0,6,0,11,8,13,0,3,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step423733 : Forces 13 101 15 [1,4,14,6,0,11,8,13,0,3,7,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step440918 : Forces 13 101 16 [1,4,0,6,14,11,8,13,0,3,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step440919 : Forces 13 101 16 [1,4,15,6,14,11,8,13,0,3,7,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step440920 : Forces 13 101 16 [1,4,0,6,14,11,8,13,15,3,7,2] [] Required := by
  refine collision 4 6 8 11 25 ?_
  decide +kernel

theorem step423734 : Forces 13 101 15 [1,4,0,6,14,11,8,13,0,3,7,2] [] Required := by
  refine splitGap ?_ step440918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440919⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440920⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423735 : Forces 13 101 15 [1,4,0,6,0,11,8,13,14,3,7,2] [] Required := by
  refine priced 6 [(1,p 0x1a314824418820c2)] ?_
  decide +kernel

theorem step387002 : Forces 13 101 14 [1,4,0,6,0,11,8,13,0,3,7,2] [] Required := by
  refine splitGap ?_ step423732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423733⟩, True.intro⟩, step423734⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423735⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387003 : Forces 13 101 14 [1,4,0,6,0,11,8,0,13,3,7,2] [] Required := by
  refine priced 1 [(1,p 0x10840529418c6)] ?_
  decide +kernel

theorem step318013 : Forces 13 101 13 [1,4,0,6,0,11,8,0,0,3,7,2] [] Required := by
  refine splitGap ?_ step386999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387000⟩, True.intro⟩, step387001⟩, True.intro⟩, True.intro⟩, step387002⟩, step387003⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224536 : Forces 13 101 12 [1,4,0,6,0,11,8,0,0,3,7,2] [] Required := by
  refine advance 9 12 ?_ step318013
  decide +kernel

theorem step224537 : Forces 13 101 12 [1,4,0,6,0,0,8,11,0,3,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x64a4a079a294824418820c2),(5000,p 0x1a294a)] ?_
  decide +kernel

theorem step224538 : Forces 13 101 12 [1,4,0,6,0,0,8,0,11,3,7,2] [] Required := by
  refine priced 10 [(1,p 0x54841c79a294824418820c2),(1,p 0x44841c79a294824318818c2),(4,p 0x21081a294a)] ?_
  decide +kernel

theorem step145644 : Forces 13 101 11 [1,4,0,6,0,0,8,0,0,3,7,2] [] Required := by
  refine splitGap ?_ step224533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224534⟩, True.intro⟩, step224535⟩, step224536⟩, True.intro⟩, step224537⟩, step224538⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84584 : Forces 13 101 10 [1,4,0,6,0,0,8,0,0,3,7,2] [] Required := by
  refine advance 9 11 ?_ step145644
  decide +kernel

theorem step40737 : Forces 13 101 9 [1,4,0,6,0,0,8,0,0,3,7,2] [] Required := by
  refine advance 10 12 ?_ step84584
  decide +kernel

theorem step40738 : Forces 13 101 9 [1,4,0,6,0,0,0,8,0,3,7,2] [] Required := by
  refine priced 9999 [(769,p 0x1929282289a29482c418820c2),(769,p 0x1929282279a294824418820c2),(385,p 0xa4a479a294a),(4231,p 0x79a294a)] ?_
  decide +kernel

theorem step40739 : Forces 13 101 9 [1,4,0,6,0,0,0,0,8,3,7,2] [] Required := by
  refine priced 20 [(1,p 0xcaa99e39482c418820c2),(1,p 0xca679e31482c418820c2),(1,p 0xa9e79a314824418820c2),(3,p 0x79a294a)] ?_
  decide +kernel

theorem step18377 : Forces 13 101 8 [1,4,0,6,0,0,0,0,0,3,7,2] [] Required := by
  refine splitGap ?_ step40733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40734⟩, True.intro⟩, step40735⟩, step40736⟩, step40737⟩, step40738⟩, step40739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18378 : Forces 13 101 8 [1,4,0,0,6,0,0,0,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca6990628f2c518828c2),(1,p 0x19316a329a688e628d24418820c2),(1,p 0x19316a269a278c628b1c318818c2)] ?_
  decide +kernel

end Pure13L101
