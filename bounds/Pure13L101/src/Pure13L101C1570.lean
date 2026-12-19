import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42238 : Forces 13 101 9 [1,0,0,4,0,0,0,6,0,7,3,2] [8] Required := by
  refine priced 18 [(1,p 0x3262504d34472905962882),(1,p 0x324a504d13c62904922082),(1,p 0x264a5044f34529038e1882)] ?_
  decide +kernel

theorem step42239 : Forces 13 101 9 [1,8,0,4,0,0,0,6,0,7,3,2] [] Required := by
  refine priced 9 [(1,p 0x1931282689e31482c418820c2),(2,p 0xf34529418c6),(1,p 0x79a294a)] ?_
  decide +kernel

theorem step42240 : Forces 13 101 9 [1,0,8,4,0,0,0,6,0,7,3,2] [] Required := by
  refine collision 2 4 9 12 12 ?_
  decide +kernel

theorem step42241 : Forces 13 101 9 [1,0,0,4,8,0,0,6,0,7,3,2] [] Required := by
  refine collision 3 5 9 12 12 ?_
  decide +kernel

theorem step87381 : Forces 13 101 10 [1,0,0,4,0,8,0,6,0,7,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step87382 : Forces 13 101 10 [1,9,0,4,0,8,0,6,0,7,3,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step227500 : Forces 13 101 12 [1,0,9,4,0,8,0,6,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step227501 : Forces 13 101 12 [1,11,9,4,0,8,0,6,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step227502 : Forces 13 101 12 [1,0,9,4,11,8,0,6,0,7,3,2] [] Required := by
  refine priced 10000 [(1071,p 0x3262504c839841ca1ce4162882),(358,p 0x1294911ce60e1882),(357,p 0x39ce)] ?_
  decide +kernel

theorem step425261 : Forces 13 101 15 [1,0,9,4,0,8,11,6,0,7,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step448493 : Forces 13 101 17 [1,14,9,4,0,8,11,6,0,7,3,2] [16] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step448494 : Forces 13 101 17 [1,14,9,4,16,8,11,6,0,7,3,2] [] Required := by
  refine collision 0 3 4 6 24 ?_
  decide +kernel

theorem step448495 : Forces 13 101 17 [1,14,9,4,0,8,11,6,16,7,3,2] [] Required := by
  refine collision 0 4 8 12 28 ?_
  decide +kernel

theorem step441861 : Forces 13 101 16 [1,14,9,4,0,8,11,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step448493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448494⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448495⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425262 : Forces 13 101 15 [1,14,9,4,0,8,11,6,0,7,3,2] [] Required := by
  refine advance 0 2 ?_ step441861
  decide +kernel

theorem step425263 : Forces 13 101 15 [1,0,9,4,14,8,11,6,0,7,3,2] [] Required := by
  refine priced 9 [(1,p 0x3262502527122082)] ?_
  decide +kernel

theorem step425264 : Forces 13 101 15 [1,0,9,4,0,8,11,6,14,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x22394814a3162882),(1,p 0xf18a4122082),(1,p 0xd14a40e1882)] ?_
  decide +kernel

theorem step388790 : Forces 13 101 14 [1,0,9,4,0,8,11,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step425261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step425262⟩, True.intro⟩, True.intro⟩, step425263⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425264⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320797 : Forces 13 101 13 [1,0,9,4,0,8,11,6,0,7,3,2] [] Required := by
  refine advance 2 4 ?_ step388790
  decide +kernel

theorem step227503 : Forces 13 101 12 [1,0,9,4,0,8,11,6,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step320797
  decide +kernel

theorem step227504 : Forces 13 101 12 [1,0,9,4,0,8,0,6,11,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step149231 : Forces 13 101 11 [1,0,9,4,0,8,0,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step227500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step227501⟩, True.intro⟩, True.intro⟩, step227502⟩, True.intro⟩, step227503⟩, True.intro⟩, step227504⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87383 : Forces 13 101 10 [1,0,9,4,0,8,0,6,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step149231
  decide +kernel

theorem step87384 : Forces 13 101 10 [1,0,0,4,9,8,0,6,0,7,3,2] [] Required := by
  refine priced 20 [(1,p 0xc98941320e61072883906962882),(1,p 0xc98941320e61072873906922082),(2,p 0x12948739c38a1082),(1,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step227505 : Forces 13 101 12 [1,0,0,4,0,8,9,6,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c4472905962882),(1,p 0x6494a04a4e3c62904922082),(1,p 0x264a5034529038e1882)] ?_
  decide +kernel

theorem step227506 : Forces 13 101 12 [1,11,0,4,0,8,9,6,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step227507 : Forces 13 101 12 [1,0,11,4,0,8,9,6,0,7,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step227508 : Forces 13 101 12 [1,0,0,4,11,8,9,6,0,7,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step227509 : Forces 13 101 12 [1,0,0,4,0,8,9,6,11,7,3,2] [] Required := by
  refine collision 5 8 8 12 23 ?_
  decide +kernel

theorem step149232 : Forces 13 101 11 [1,0,0,4,0,8,9,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step227505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step227506⟩, step227507⟩, True.intro⟩, step227508⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227509⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87385 : Forces 13 101 10 [1,0,0,4,0,8,9,6,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step149232
  decide +kernel

theorem step87386 : Forces 13 101 10 [1,0,0,4,0,8,0,6,9,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step42242 : Forces 13 101 9 [1,0,0,4,0,8,0,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step87381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87382⟩, step87383⟩, True.intro⟩, step87384⟩, True.intro⟩, step87385⟩, True.intro⟩, step87386⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87387 : Forces 13 101 10 [1,0,0,4,0,0,8,6,0,7,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1931281293934472905962882),(1,p 0x1925281293913c62904922082),(1,p 0x992940f34529038e1882)] ?_
  decide +kernel

theorem step87388 : Forces 13 101 10 [1,9,0,4,0,0,8,6,0,7,3,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step87389 : Forces 13 101 10 [1,0,9,4,0,0,8,6,0,7,3,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98940949c89e314814a3122082),(1667,p 0xd14a50a1082),(1666,p 0x1a294a)] ?_
  decide +kernel

theorem step87390 : Forces 13 101 10 [1,0,0,4,9,0,8,6,0,7,3,2] [] Required := by
  refine priced 9998 [(833,p 0xc98940c49c89062873106962882),(834,p 0x34631438a1082),(833,p 0x631838a1082)] ?_
  decide +kernel

theorem step87391 : Forces 13 101 10 [1,0,0,4,0,9,8,6,0,7,3,2] [] Required := by
  refine priced 20 [(1,p 0xc98940c49c524c4482906962882),(2,p 0x4a522c529048a1082),(2,p 0x12948529448a1082),(2,p 0x12948529438a1082)] ?_
  decide +kernel

theorem step87392 : Forces 13 101 10 [1,0,0,4,0,0,8,6,9,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x134472905962882),(1,p 0x113c62904922082),(1,p 0xf34529038e1882)] ?_
  decide +kernel

theorem step42243 : Forces 13 101 9 [1,0,0,4,0,0,8,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step87387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87388⟩, step87389⟩, True.intro⟩, step87390⟩, step87391⟩, True.intro⟩, True.intro⟩, step87392⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42244 : Forces 13 101 9 [1,0,0,4,0,0,0,6,8,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x4d34472905962882),(1,p 0x4d13c62904922082),(1,p 0x44f34529038e1882)] ?_
  decide +kernel

theorem step19113 : Forces 13 101 8 [1,0,0,4,0,0,0,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step42238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42239⟩, step42240⟩, True.intro⟩, step42241⟩, step42242⟩, step42243⟩, True.intro⟩, step42244⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19114 : Forces 13 101 8 [1,0,0,4,0,0,0,0,6,0,3,2] [7] Required := by
  refine priced 18 [(1,p 0xc98a4994d34472905962882),(1,p 0xc98a4934d13c62904922082),(1,p 0x18a51344f34529038e1882)] ?_
  decide +kernel

end Pure13L101
