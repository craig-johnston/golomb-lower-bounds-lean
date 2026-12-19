import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30545 : Forces 13 101 9 [1,0,0,4,0,6,0,0,0,7,2,3] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc4472905962882),(1,p 0x329a641cc3c62904922082),(1,p 0x269a239cc34529038e1882)] ?_
  decide +kernel

theorem step30546 : Forces 13 101 9 [1,8,0,4,0,6,0,0,0,7,2,3] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step30547 : Forces 13 101 9 [1,0,8,4,0,6,0,0,0,7,2,3] [] Required := by
  refine collision 2 4 9 12 12 ?_
  decide +kernel

theorem step30548 : Forces 13 101 9 [1,0,0,4,8,6,0,0,0,7,2,3] [] Required := by
  refine collision 3 5 9 12 12 ?_
  decide +kernel

theorem step119199 : Forces 13 101 11 [1,0,0,4,0,6,8,0,0,7,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c4472905962882),(1,p 0x194c941c420c3c62904922082),(1,p 0x9a6420e34529038e1882)] ?_
  decide +kernel

theorem step119200 : Forces 13 101 11 [1,10,0,4,0,6,8,0,0,7,2,3] [] Required := by
  refine priced 1 [(1,p 0x990840529418c6)] ?_
  decide +kernel

theorem step119201 : Forces 13 101 11 [1,0,10,4,0,6,8,0,0,7,2,3] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step119202 : Forces 13 101 11 [1,0,0,4,10,6,8,0,0,7,2,3] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step189526 : Forces 13 101 12 [1,0,0,4,0,6,8,10,0,7,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c4472905962882),(1,p 0x6494a04a4e3c62904922082),(1,p 0x264a5034529038e1882)] ?_
  decide +kernel

theorem step189527 : Forces 13 101 12 [1,11,0,4,0,6,8,10,0,7,2,3] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step189528 : Forces 13 101 12 [1,0,11,4,0,6,8,10,0,7,2,3] [] Required := by
  refine priced 9998 [(833,p 0x32625025271e394818a3122082),(417,p 0x12948d14a40a1082),(2083,p 0x4a5214a50a1082)] ?_
  decide +kernel

theorem step189529 : Forces 13 101 12 [1,0,0,4,11,6,8,10,0,7,2,3] [] Required := by
  refine priced 9998 [(714,p 0x1931281693894986922082),(1429,p 0x94a448a1082),(1428,p 0x38a1082)] ?_
  decide +kernel

theorem step189530 : Forces 13 101 12 [1,0,0,4,0,6,8,10,11,7,2,3] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step119203 : Forces 13 101 11 [1,0,0,4,0,6,8,10,0,7,2,3] [] Required := by
  refine splitGap ?_ step189526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step189527⟩, step189528⟩, True.intro⟩, step189529⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189530⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119204 : Forces 13 101 11 [1,0,0,4,0,6,8,0,10,7,2,3] [] Required := by
  refine priced 8 [(1,p 0x4c941c420c3c62904922082),(1,p 0x26420e34529048a1082)] ?_
  decide +kernel

theorem step64718 : Forces 13 101 10 [1,0,0,4,0,6,8,0,0,7,2,3] [] Required := by
  refine splitGap ?_ step119199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119200⟩, step119201⟩, True.intro⟩, step119202⟩, True.intro⟩, True.intro⟩, step119203⟩, step119204⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30549 : Forces 13 101 9 [1,0,0,4,0,6,8,0,0,7,2,3] [] Required := by
  refine advance 9 11 ?_ step64718
  decide +kernel

theorem step119205 : Forces 13 101 11 [1,0,0,4,0,6,0,8,0,7,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step362079 : Forces 13 101 14 [1,10,0,4,0,6,0,8,0,7,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step362080 : Forces 13 101 14 [1,10,13,4,0,6,0,8,0,7,2,3] [] Required := by
  refine priced 6 [(1,p 0x1929282241cc3c62902946)] ?_
  decide +kernel

theorem step410609 : Forces 13 101 15 [1,10,0,4,13,6,0,8,0,7,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step410610 : Forces 13 101 15 [1,10,14,4,13,6,0,8,0,7,2,3] [] Required := by
  refine priced 7 [(1,p 0x325a5044839839ca)] ?_
  decide +kernel

theorem step435131 : Forces 13 101 16 [1,10,0,4,13,6,14,8,0,7,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435132 : Forces 13 101 16 [1,10,15,4,13,6,14,8,0,7,2,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step435133 : Forces 13 101 16 [1,10,0,4,13,6,14,8,15,7,2,3] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step410611 : Forces 13 101 15 [1,10,0,4,13,6,14,8,0,7,2,3] [] Required := by
  refine splitGap ?_ step435131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435132⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435133⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410612 : Forces 13 101 15 [1,10,0,4,13,6,0,8,14,7,2,3] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step362081 : Forces 13 101 14 [1,10,0,4,13,6,0,8,0,7,2,3] [] Required := by
  refine splitGap ?_ step410609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410610⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410611⟩, True.intro⟩, step410612⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410613 : Forces 13 101 15 [1,10,0,4,0,6,13,8,0,7,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step435134 : Forces 13 101 16 [1,10,14,4,0,6,13,8,0,7,2,3] [15] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step435135 : Forces 13 101 16 [1,10,14,4,15,6,13,8,0,7,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step435136 : Forces 13 101 16 [1,10,14,4,0,6,13,8,15,7,2,3] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step410614 : Forces 13 101 15 [1,10,14,4,0,6,13,8,0,7,2,3] [] Required := by
  refine splitGap ?_ step435134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435135⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435136⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435137 : Forces 13 101 16 [1,10,0,4,14,6,13,8,0,7,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435138 : Forces 13 101 16 [1,10,15,4,14,6,13,8,0,7,2,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step435139 : Forces 13 101 16 [1,10,0,4,14,6,13,8,15,7,2,3] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step410615 : Forces 13 101 15 [1,10,0,4,14,6,13,8,0,7,2,3] [] Required := by
  refine splitGap ?_ step435137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435138⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435139⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410616 : Forces 13 101 15 [1,10,0,4,0,6,13,8,14,7,2,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step362082 : Forces 13 101 14 [1,10,0,4,0,6,13,8,0,7,2,3] [] Required := by
  refine splitGap ?_ step410613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410614⟩, True.intro⟩, step410615⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410616⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362083 : Forces 13 101 14 [1,10,0,4,0,6,0,8,13,7,2,3] [] Required := by
  refine priced 10002 [(471,p 0x1724e622414834518828c2),(117,p 0x1320e61e39482c518820c2),(118,p 0x1320e61e39482c418820c2),(118,p 0x1320e61e314824418820c2),(117,p 0x1120e61e314824418820c2),(353,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step277168 : Forces 13 101 13 [1,10,0,4,0,6,0,8,0,7,2,3] [] Required := by
  refine splitGap ?_ step362079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362080⟩, True.intro⟩, step362081⟩, True.intro⟩, step362082⟩, True.intro⟩, step362083⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189531 : Forces 13 101 12 [1,10,0,4,0,6,0,8,0,7,2,3] [] Required := by
  refine advance 9 12 ?_ step277168
  decide +kernel

theorem step119206 : Forces 13 101 11 [1,10,0,4,0,6,0,8,0,7,2,3] [] Required := by
  refine advance 0 2 ?_ step189531
  decide +kernel

theorem step119207 : Forces 13 101 11 [1,0,10,4,0,6,0,8,0,7,2,3] [] Required := by
  refine priced 10002 [(833,p 0xc96941120e61e314818a3122082),(834,p 0xc92941120e61a314814a3122082)] ?_
  decide +kernel

theorem step119208 : Forces 13 101 11 [1,0,0,4,10,6,0,8,0,7,2,3] [] Required := by
  refine priced 9998 [(294,p 0xc98941320e61072883906962882),(588,p 0xc98941320e61072873906922082),(294,p 0x4a5244739848a1082),(1765,p 0x12948739c38a1082)] ?_
  decide +kernel

theorem step189532 : Forces 13 101 12 [1,0,0,4,0,6,10,8,0,7,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c4472905962882),(1,p 0x6494a04a4e3c62904922082),(1,p 0x264a5034529038e1882)] ?_
  decide +kernel

theorem step189533 : Forces 13 101 12 [1,11,0,4,0,6,10,8,0,7,2,3] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step189534 : Forces 13 101 12 [1,0,11,4,0,6,10,8,0,7,2,3] [] Required := by
  refine priced 9998 [(833,p 0x32625025271e394818a3122082),(417,p 0x12948d14a40a1082),(2083,p 0x4a5214a50a1082)] ?_
  decide +kernel

theorem step189535 : Forces 13 101 12 [1,0,0,4,11,6,10,8,0,7,2,3] [] Required := by
  refine priced 9998 [(714,p 0x1931281693894986922082),(1429,p 0x94a448a1082),(1428,p 0x38a1082)] ?_
  decide +kernel

theorem step189536 : Forces 13 101 12 [1,0,0,4,0,6,10,8,11,7,2,3] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step119209 : Forces 13 101 11 [1,0,0,4,0,6,10,8,0,7,2,3] [] Required := by
  refine splitGap ?_ step189532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step189533⟩, step189534⟩, True.intro⟩, step189535⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189536⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119210 : Forces 13 101 11 [1,0,0,4,0,6,0,8,10,7,2,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step64719 : Forces 13 101 10 [1,0,0,4,0,6,0,8,0,7,2,3] [] Required := by
  refine splitGap ?_ step119205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119206⟩, step119207⟩, True.intro⟩, step119208⟩, True.intro⟩, step119209⟩, True.intro⟩, step119210⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30550 : Forces 13 101 9 [1,0,0,4,0,6,0,8,0,7,2,3] [] Required := by
  refine advance 9 11 ?_ step64719
  decide +kernel

theorem step30551 : Forces 13 101 9 [1,0,0,4,0,6,0,0,8,7,2,3] [] Required := by
  refine priced 10001 [(857,p 0xca641cc3c72905922082),(572,p 0x9a641cc3c62904922082),(285,p 0x89e39cc34629038a1082)] ?_
  decide +kernel

theorem step14013 : Forces 13 101 8 [1,0,0,4,0,6,0,0,0,7,2,3] [] Required := by
  refine splitGap ?_ step30545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30546⟩, step30547⟩, True.intro⟩, step30548⟩, True.intro⟩, step30549⟩, step30550⟩, step30551⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14014 : Forces 13 101 8 [1,0,0,4,0,0,6,0,0,0,2,3] [7] Required := by
  refine priced 18 [(1,p 0xcb2c9283934472905962882),(1,p 0xcb299283913c62904922082),(1,p 0xca6990838f34529038e1882)] ?_
  decide +kernel

end Pure13L101
