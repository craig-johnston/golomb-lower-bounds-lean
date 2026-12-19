import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7706 : Forces 14 118 9 [1,3,0,0,0,0,0,5,0,0,6,7,2] [8] Required := by
  refine priced 58 [(4,p 0xdb65a5055344f34518828c2),(2,p 0xdaa52504d13cd24418820c2),(2,p 0xaa64a5044f3491c318818c2)] ?_
  decide +kernel

theorem step7707 : Forces 14 118 9 [1,3,8,0,0,0,0,5,0,0,6,7,2] [] Required := by
  refine priced 10002 [(429,p 0x6d525282279a58a41842082102),(428,p 0x6d525282279a58841842082102),(429,p 0x5d325282279a58841842082102),(1000,p 0x5d325282279a2108),(714,p 0x5d325282269a2108),(286,p 0x55325282269a2108),(571,p 0x55325281e69a2108),(572,p 0xaa64a501ce7162108)] ?_
  decide +kernel

theorem step29420 : Forces 14 118 11 [1,3,0,8,0,0,0,5,0,0,6,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a9a2394834518828c2),(2,p 0x6d529282689e314824418820c2),(2,p 0x154c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step29421 : Forces 14 118 11 [1,3,10,8,0,0,0,5,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step54136 : Forces 14 118 12 [1,3,0,8,10,0,0,5,0,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9694154c8314398834518828c2),(2,p 0x36a949413447314318824418820c2),(2,p 0x154c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step54137 : Forces 14 118 12 [1,3,11,8,10,0,0,5,0,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step93888 : Forces 14 118 13 [1,3,0,8,10,11,0,5,0,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step93889 : Forces 14 118 13 [1,3,12,8,10,11,0,5,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step162975 : Forces 14 118 15 [1,3,0,8,10,11,12,5,0,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step162976 : Forces 14 118 15 [1,3,14,8,10,11,12,5,0,0,6,7,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step181302 : Forces 14 118 17 [1,3,0,8,10,11,12,5,14,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181303 : Forces 14 118 17 [1,3,16,8,10,11,12,5,14,0,6,7,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step181304 : Forces 14 118 17 [1,3,0,8,10,11,12,5,14,16,6,7,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step174611 : Forces 14 118 16 [1,3,0,8,10,11,12,5,14,0,6,7,2] [] Required := by
  refine splitGap ?_ step181302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181303⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181304⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162977 : Forces 14 118 15 [1,3,0,8,10,11,12,5,14,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step174611
  decide +kernel

theorem step162978 : Forces 14 118 15 [1,3,0,8,10,11,12,5,0,14,6,7,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step136576 : Forces 14 118 14 [1,3,0,8,10,11,12,5,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step162975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162977⟩, step162978⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93890 : Forces 14 118 13 [1,3,0,8,10,11,12,5,0,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step136576
  decide +kernel

theorem step162979 : Forces 14 118 15 [1,3,0,8,10,11,0,5,12,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step162980 : Forces 14 118 15 [1,3,14,8,10,11,0,5,12,0,6,7,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step181305 : Forces 14 118 17 [1,3,0,8,10,11,14,5,12,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181306 : Forces 14 118 17 [1,3,16,8,10,11,14,5,12,0,6,7,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step181307 : Forces 14 118 17 [1,3,0,8,10,11,14,5,12,16,6,7,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step174612 : Forces 14 118 16 [1,3,0,8,10,11,14,5,12,0,6,7,2] [] Required := by
  refine splitGap ?_ step181305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181306⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181307⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162981 : Forces 14 118 15 [1,3,0,8,10,11,14,5,12,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step174612
  decide +kernel

theorem step162982 : Forces 14 118 15 [1,3,0,8,10,11,0,5,12,14,6,7,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step136577 : Forces 14 118 14 [1,3,0,8,10,11,0,5,12,0,6,7,2] [] Required := by
  refine splitGap ?_ step162979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162980⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162981⟩, True.intro⟩, True.intro⟩, step162982⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93891 : Forces 14 118 13 [1,3,0,8,10,11,0,5,12,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step136577
  decide +kernel

theorem step93892 : Forces 14 118 13 [1,3,0,8,10,11,0,5,0,12,6,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step54138 : Forces 14 118 12 [1,3,0,8,10,11,0,5,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step93888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93889⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93890⟩, True.intro⟩, step93891⟩, step93892⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93893 : Forces 14 118 13 [1,3,0,8,10,0,11,5,0,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step93894 : Forces 14 118 13 [1,3,12,8,10,0,11,5,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step162983 : Forces 14 118 15 [1,3,0,8,10,12,11,5,0,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step162984 : Forces 14 118 15 [1,3,14,8,10,12,11,5,0,0,6,7,2] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step162985 : Forces 14 118 15 [1,3,0,8,10,12,11,5,14,0,6,7,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step185160 : Forces 14 118 18 [1,3,0,8,10,12,11,5,0,14,6,7,2] [17] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step185161 : Forces 14 118 18 [1,3,17,8,10,12,11,5,0,14,6,7,2] [] Required := by
  refine collision 0 4 9 13 29 ?_
  decide +kernel

theorem step185162 : Forces 14 118 18 [1,3,0,8,10,12,11,5,17,14,6,7,2] [] Required := by
  refine collision 3 8 8 13 46 ?_
  decide +kernel

theorem step181308 : Forces 14 118 17 [1,3,0,8,10,12,11,5,0,14,6,7,2] [] Required := by
  refine splitGap ?_ step185160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185161⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185162⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174613 : Forces 14 118 16 [1,3,0,8,10,12,11,5,0,14,6,7,2] [] Required := by
  refine advance 6 8 ?_ step181308
  decide +kernel

theorem step162986 : Forces 14 118 15 [1,3,0,8,10,12,11,5,0,14,6,7,2] [] Required := by
  refine advance 10 13 ?_ step174613
  decide +kernel

theorem step136578 : Forces 14 118 14 [1,3,0,8,10,12,11,5,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step162983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162984⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162985⟩, step162986⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93895 : Forces 14 118 13 [1,3,0,8,10,12,11,5,0,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step136578
  decide +kernel

theorem step93896 : Forces 14 118 13 [1,3,0,8,10,0,11,5,12,0,6,7,2] [] Required := by
  refine priced 1 [(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step93897 : Forces 14 118 13 [1,3,0,8,10,0,11,5,0,12,6,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step54139 : Forces 14 118 12 [1,3,0,8,10,0,11,5,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step93893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93894⟩, True.intro⟩, True.intro⟩, step93895⟩, True.intro⟩, True.intro⟩, step93896⟩, step93897⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93898 : Forces 14 118 13 [1,3,0,8,10,0,0,5,11,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step93899 : Forces 14 118 13 [1,3,12,8,10,0,0,5,11,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step162987 : Forces 14 118 15 [1,3,0,8,10,12,0,5,11,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step162988 : Forces 14 118 15 [1,3,14,8,10,12,0,5,11,0,6,7,2] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step162989 : Forces 14 118 15 [1,3,0,8,10,12,14,5,11,0,6,7,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step162990 : Forces 14 118 15 [1,3,0,8,10,12,0,5,11,14,6,7,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step136579 : Forces 14 118 14 [1,3,0,8,10,12,0,5,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step162987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162988⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162989⟩, True.intro⟩, True.intro⟩, step162990⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93900 : Forces 14 118 13 [1,3,0,8,10,12,0,5,11,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step136579
  decide +kernel

theorem step93901 : Forces 14 118 13 [1,3,0,8,10,0,12,5,11,0,6,7,2] [] Required := by
  refine priced 1 [(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step93902 : Forces 14 118 13 [1,3,0,8,10,0,0,5,11,12,6,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step54140 : Forces 14 118 12 [1,3,0,8,10,0,0,5,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step93898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93899⟩, True.intro⟩, True.intro⟩, step93900⟩, step93901⟩, True.intro⟩, True.intro⟩, step93902⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93903 : Forces 14 118 13 [1,3,0,8,10,0,0,5,0,11,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd9694154c8314398834518828c2),(2,p 0xa949413447314318824418820c2),(2,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step93904 : Forces 14 118 13 [1,3,12,8,10,0,0,5,0,11,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step162991 : Forces 14 118 15 [1,3,0,8,10,12,0,5,0,11,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step162992 : Forces 14 118 15 [1,3,14,8,10,12,0,5,0,11,6,7,2] [] Required := by
  refine collision 0 4 9 13 26 ?_
  decide +kernel

theorem step162993 : Forces 14 118 15 [1,3,0,8,10,12,14,5,0,11,6,7,2] [] Required := by
  refine collision 5 7 9 13 26 ?_
  decide +kernel

theorem step162994 : Forces 14 118 15 [1,3,0,8,10,12,0,5,14,11,6,7,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step136580 : Forces 14 118 14 [1,3,0,8,10,12,0,5,0,11,6,7,2] [] Required := by
  refine splitGap ?_ step162991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162992⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162993⟩, True.intro⟩, step162994⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93905 : Forces 14 118 13 [1,3,0,8,10,12,0,5,0,11,6,7,2] [] Required := by
  refine advance 10 12 ?_ step136580
  decide +kernel

theorem step93906 : Forces 14 118 13 [1,3,0,8,10,0,12,5,0,11,6,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step93907 : Forces 14 118 13 [1,3,0,8,10,0,0,5,12,11,6,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step54141 : Forces 14 118 12 [1,3,0,8,10,0,0,5,0,11,6,7,2] [] Required := by
  refine splitGap ?_ step93903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93904⟩, True.intro⟩, True.intro⟩, step93905⟩, step93906⟩, True.intro⟩, step93907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29422 : Forces 14 118 11 [1,3,0,8,10,0,0,5,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step54136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54137⟩, True.intro⟩, True.intro⟩, step54138⟩, step54139⟩, True.intro⟩, step54140⟩, step54141⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54142 : Forces 14 118 12 [1,3,0,8,0,10,0,5,0,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step54143 : Forces 14 118 12 [1,3,11,8,0,10,0,5,0,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step93908 : Forces 14 118 13 [1,3,0,8,11,10,0,5,0,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step93909 : Forces 14 118 13 [1,3,12,8,11,10,0,5,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step162995 : Forces 14 118 15 [1,3,0,8,11,10,12,5,0,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step162996 : Forces 14 118 15 [1,3,14,8,11,10,12,5,0,0,6,7,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step162997 : Forces 14 118 15 [1,3,0,8,11,10,12,5,14,0,6,7,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step162998 : Forces 14 118 15 [1,3,0,8,11,10,12,5,0,14,6,7,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step136581 : Forces 14 118 14 [1,3,0,8,11,10,12,5,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step162995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162997⟩, step162998⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93910 : Forces 14 118 13 [1,3,0,8,11,10,12,5,0,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step136581
  decide +kernel

theorem step162999 : Forces 14 118 15 [1,3,0,8,11,10,0,5,12,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163000 : Forces 14 118 15 [1,3,14,8,11,10,0,5,12,0,6,7,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step163001 : Forces 14 118 15 [1,3,0,8,11,10,14,5,12,0,6,7,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step163002 : Forces 14 118 15 [1,3,0,8,11,10,0,5,12,14,6,7,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step136582 : Forces 14 118 14 [1,3,0,8,11,10,0,5,12,0,6,7,2] [] Required := by
  refine splitGap ?_ step162999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163000⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163001⟩, True.intro⟩, True.intro⟩, step163002⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93911 : Forces 14 118 13 [1,3,0,8,11,10,0,5,12,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step136582
  decide +kernel

theorem step163003 : Forces 14 118 15 [1,3,0,8,11,10,0,5,0,12,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step163004 : Forces 14 118 15 [1,3,14,8,11,10,0,5,0,12,6,7,2] [] Required := by
  refine collision 1 4 9 12 25 ?_
  decide +kernel

theorem step163005 : Forces 14 118 15 [1,3,0,8,11,10,14,5,0,12,6,7,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step163006 : Forces 14 118 15 [1,3,0,8,11,10,0,5,14,12,6,7,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step136583 : Forces 14 118 14 [1,3,0,8,11,10,0,5,0,12,6,7,2] [] Required := by
  refine splitGap ?_ step163003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163004⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163005⟩, True.intro⟩, step163006⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93912 : Forces 14 118 13 [1,3,0,8,11,10,0,5,0,12,6,7,2] [] Required := by
  refine advance 10 12 ?_ step136583
  decide +kernel

theorem step54144 : Forces 14 118 12 [1,3,0,8,11,10,0,5,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step93908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93909⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93910⟩, True.intro⟩, step93911⟩, step93912⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93913 : Forces 14 118 13 [1,3,0,8,0,10,11,5,0,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step93914 : Forces 14 118 13 [1,3,12,8,0,10,11,5,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163007 : Forces 14 118 15 [1,3,0,8,12,10,11,5,0,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step163008 : Forces 14 118 15 [1,3,14,8,12,10,11,5,0,0,6,7,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step163009 : Forces 14 118 15 [1,3,0,8,12,10,11,5,14,0,6,7,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step163010 : Forces 14 118 15 [1,3,0,8,12,10,11,5,0,14,6,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step136584 : Forces 14 118 14 [1,3,0,8,12,10,11,5,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step163007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163008⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163009⟩, step163010⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93915 : Forces 14 118 13 [1,3,0,8,12,10,11,5,0,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step136584
  decide +kernel

theorem step163011 : Forces 14 118 15 [1,3,0,8,0,10,11,5,12,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step163012 : Forces 14 118 15 [1,3,14,8,0,10,11,5,12,0,6,7,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step186483 : Forces 14 118 19 [1,3,0,8,14,10,11,5,12,0,6,7,2] [18] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step186484 : Forces 14 118 19 [1,3,18,8,14,10,11,5,12,0,6,7,2] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step186485 : Forces 14 118 19 [1,3,0,8,14,10,11,5,12,18,6,7,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step185163 : Forces 14 118 18 [1,3,0,8,14,10,11,5,12,0,6,7,2] [] Required := by
  refine splitGap ?_ step186483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186485⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181309 : Forces 14 118 17 [1,3,0,8,14,10,11,5,12,0,6,7,2] [] Required := by
  refine advance 7 9 ?_ step185163
  decide +kernel

theorem step174614 : Forces 14 118 16 [1,3,0,8,14,10,11,5,12,0,6,7,2] [] Required := by
  refine advance 6 8 ?_ step181309
  decide +kernel

theorem step163013 : Forces 14 118 15 [1,3,0,8,14,10,11,5,12,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step174614
  decide +kernel

theorem step163014 : Forces 14 118 15 [1,3,0,8,0,10,11,5,12,14,6,7,2] [] Required := by
  refine collision 5 8 8 10 26 ?_
  decide +kernel

theorem step136585 : Forces 14 118 14 [1,3,0,8,0,10,11,5,12,0,6,7,2] [] Required := by
  refine splitGap ?_ step163011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163012⟩, True.intro⟩, step163013⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163014⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93916 : Forces 14 118 13 [1,3,0,8,0,10,11,5,12,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step136585
  decide +kernel

theorem step93917 : Forces 14 118 13 [1,3,0,8,0,10,11,5,0,12,6,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x2a525025271e314824418820c2),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step54145 : Forces 14 118 12 [1,3,0,8,0,10,11,5,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step93913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93914⟩, True.intro⟩, step93915⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93916⟩, step93917⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93918 : Forces 14 118 13 [1,3,0,8,0,10,0,5,11,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step93919 : Forces 14 118 13 [1,3,12,8,0,10,0,5,11,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163015 : Forces 14 118 15 [1,3,0,8,12,10,0,5,11,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163016 : Forces 14 118 15 [1,3,14,8,12,10,0,5,11,0,6,7,2] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step163017 : Forces 14 118 15 [1,3,0,8,12,10,14,5,11,0,6,7,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step163018 : Forces 14 118 15 [1,3,0,8,12,10,0,5,11,14,6,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step136586 : Forces 14 118 14 [1,3,0,8,12,10,0,5,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step163015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163016⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163017⟩, True.intro⟩, True.intro⟩, step163018⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93920 : Forces 14 118 13 [1,3,0,8,12,10,0,5,11,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step136586
  decide +kernel

theorem step163019 : Forces 14 118 15 [1,3,0,8,0,10,12,5,11,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step163020 : Forces 14 118 15 [1,3,14,8,0,10,12,5,11,0,6,7,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step163021 : Forces 14 118 15 [1,3,0,8,14,10,12,5,11,0,6,7,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step163022 : Forces 14 118 15 [1,3,0,8,0,10,12,5,11,14,6,7,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step136587 : Forces 14 118 14 [1,3,0,8,0,10,12,5,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step163019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163020⟩, True.intro⟩, step163021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163022⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93921 : Forces 14 118 13 [1,3,0,8,0,10,12,5,11,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step136587
  decide +kernel

theorem step93922 : Forces 14 118 13 [1,3,0,8,0,10,0,5,11,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step54146 : Forces 14 118 12 [1,3,0,8,0,10,0,5,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step93918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93919⟩, True.intro⟩, step93920⟩, True.intro⟩, step93921⟩, True.intro⟩, True.intro⟩, step93922⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54147 : Forces 14 118 12 [1,3,0,8,0,10,0,5,0,11,6,7,2] [] Required := by
  refine priced 6 [(1,p 0xb94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step29423 : Forces 14 118 11 [1,3,0,8,0,10,0,5,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step54142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54143⟩, True.intro⟩, step54144⟩, True.intro⟩, step54145⟩, True.intro⟩, step54146⟩, step54147⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29424 : Forces 14 118 11 [1,3,0,8,0,0,10,5,0,0,6,7,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step29425 : Forces 14 118 11 [1,3,0,8,0,0,0,5,10,0,6,7,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step29426 : Forces 14 118 11 [1,3,0,8,0,0,0,5,0,10,6,7,2] [] Required := by
  refine priced 9997 [(270,p 0x1b35282a9a2414834518828c2),(811,p 0x1729282689e31482c418820c2),(270,p 0x1729282689e314824418820c2),(541,p 0x79a294a)] ?_
  decide +kernel

theorem step15891 : Forces 14 118 10 [1,3,0,8,0,0,0,5,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step29420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29421⟩, True.intro⟩, step29422⟩, step29423⟩, step29424⟩, True.intro⟩, step29425⟩, step29426⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7708 : Forces 14 118 9 [1,3,0,8,0,0,0,5,0,0,6,7,2] [] Required := by
  refine advance 11 13 ?_ step15891
  decide +kernel

theorem step29427 : Forces 14 118 11 [1,3,0,0,8,0,0,5,0,0,6,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a990628f34518828c2),(2,p 0x6d529282688e628d24418820c2),(2,p 0x55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step29428 : Forces 14 118 11 [1,3,10,0,8,0,0,5,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step54148 : Forces 14 118 12 [1,3,0,10,8,0,0,5,0,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9694154c8314398834518828c2),(2,p 0x36a949413447314318824418820c2),(2,p 0x154c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step54149 : Forces 14 118 12 [1,3,11,10,8,0,0,5,0,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step93923 : Forces 14 118 13 [1,3,0,10,8,11,0,5,0,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step93924 : Forces 14 118 13 [1,3,12,10,8,11,0,5,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163023 : Forces 14 118 15 [1,3,0,10,8,11,12,5,0,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step163024 : Forces 14 118 15 [1,3,14,10,8,11,12,5,0,0,6,7,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step163025 : Forces 14 118 15 [1,3,0,10,8,11,12,5,14,0,6,7,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step163026 : Forces 14 118 15 [1,3,0,10,8,11,12,5,0,14,6,7,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step136588 : Forces 14 118 14 [1,3,0,10,8,11,12,5,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step163023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163024⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163025⟩, step163026⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93925 : Forces 14 118 13 [1,3,0,10,8,11,12,5,0,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step136588
  decide +kernel

theorem step163027 : Forces 14 118 15 [1,3,0,10,8,11,0,5,12,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163028 : Forces 14 118 15 [1,3,14,10,8,11,0,5,12,0,6,7,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step163029 : Forces 14 118 15 [1,3,0,10,8,11,14,5,12,0,6,7,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step163030 : Forces 14 118 15 [1,3,0,10,8,11,0,5,12,14,6,7,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step136589 : Forces 14 118 14 [1,3,0,10,8,11,0,5,12,0,6,7,2] [] Required := by
  refine splitGap ?_ step163027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163028⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163029⟩, True.intro⟩, True.intro⟩, step163030⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93926 : Forces 14 118 13 [1,3,0,10,8,11,0,5,12,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step136589
  decide +kernel

theorem step93927 : Forces 14 118 13 [1,3,0,10,8,11,0,5,0,12,6,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step54150 : Forces 14 118 12 [1,3,0,10,8,11,0,5,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step93923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93924⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93925⟩, True.intro⟩, step93926⟩, step93927⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93928 : Forces 14 118 13 [1,3,0,10,8,0,11,5,0,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step93929 : Forces 14 118 13 [1,3,12,10,8,0,11,5,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163031 : Forces 14 118 15 [1,3,0,10,8,12,11,5,0,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step163032 : Forces 14 118 15 [1,3,14,10,8,12,11,5,0,0,6,7,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step163033 : Forces 14 118 15 [1,3,0,10,8,12,11,5,14,0,6,7,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step163034 : Forces 14 118 15 [1,3,0,10,8,12,11,5,0,14,6,7,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step136590 : Forces 14 118 14 [1,3,0,10,8,12,11,5,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step163031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163032⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163033⟩, step163034⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93930 : Forces 14 118 13 [1,3,0,10,8,12,11,5,0,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step136590
  decide +kernel

theorem step93931 : Forces 14 118 13 [1,3,0,10,8,0,11,5,12,0,6,7,2] [] Required := by
  refine priced 1 [(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step93932 : Forces 14 118 13 [1,3,0,10,8,0,11,5,0,12,6,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step54151 : Forces 14 118 12 [1,3,0,10,8,0,11,5,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step93928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93929⟩, True.intro⟩, True.intro⟩, step93930⟩, True.intro⟩, True.intro⟩, step93931⟩, step93932⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93933 : Forces 14 118 13 [1,3,0,10,8,0,0,5,11,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step93934 : Forces 14 118 13 [1,3,12,10,8,0,0,5,11,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163035 : Forces 14 118 15 [1,3,0,10,8,12,0,5,11,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163036 : Forces 14 118 15 [1,3,14,10,8,12,0,5,11,0,6,7,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step163037 : Forces 14 118 15 [1,3,0,10,8,12,14,5,11,0,6,7,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step163038 : Forces 14 118 15 [1,3,0,10,8,12,0,5,11,14,6,7,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step136591 : Forces 14 118 14 [1,3,0,10,8,12,0,5,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step163035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163036⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163037⟩, True.intro⟩, True.intro⟩, step163038⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93935 : Forces 14 118 13 [1,3,0,10,8,12,0,5,11,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step136591
  decide +kernel

theorem step93936 : Forces 14 118 13 [1,3,0,10,8,0,12,5,11,0,6,7,2] [] Required := by
  refine priced 1 [(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step93937 : Forces 14 118 13 [1,3,0,10,8,0,0,5,11,12,6,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step54152 : Forces 14 118 12 [1,3,0,10,8,0,0,5,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step93933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93934⟩, True.intro⟩, True.intro⟩, step93935⟩, step93936⟩, True.intro⟩, True.intro⟩, step93937⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93938 : Forces 14 118 13 [1,3,0,10,8,0,0,5,0,11,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd9694154c8314398834518828c2),(2,p 0xa949413447314318824418820c2),(2,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step93939 : Forces 14 118 13 [1,3,12,10,8,0,0,5,0,11,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163039 : Forces 14 118 15 [1,3,0,10,8,12,0,5,0,11,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step163040 : Forces 14 118 15 [1,3,14,10,8,12,0,5,0,11,6,7,2] [] Required := by
  refine collision 2 4 9 12 24 ?_
  decide +kernel

theorem step163041 : Forces 14 118 15 [1,3,0,10,8,12,14,5,0,11,6,7,2] [] Required := by
  refine collision 5 7 9 13 26 ?_
  decide +kernel

theorem step163042 : Forces 14 118 15 [1,3,0,10,8,12,0,5,14,11,6,7,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step136592 : Forces 14 118 14 [1,3,0,10,8,12,0,5,0,11,6,7,2] [] Required := by
  refine splitGap ?_ step163039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163040⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163041⟩, True.intro⟩, step163042⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93940 : Forces 14 118 13 [1,3,0,10,8,12,0,5,0,11,6,7,2] [] Required := by
  refine advance 10 12 ?_ step136592
  decide +kernel

theorem step93941 : Forces 14 118 13 [1,3,0,10,8,0,12,5,0,11,6,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step93942 : Forces 14 118 13 [1,3,0,10,8,0,0,5,12,11,6,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step54153 : Forces 14 118 12 [1,3,0,10,8,0,0,5,0,11,6,7,2] [] Required := by
  refine splitGap ?_ step93938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93939⟩, True.intro⟩, True.intro⟩, step93940⟩, step93941⟩, True.intro⟩, step93942⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29429 : Forces 14 118 11 [1,3,0,10,8,0,0,5,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step54148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54149⟩, True.intro⟩, True.intro⟩, step54150⟩, step54151⟩, True.intro⟩, step54152⟩, step54153⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54154 : Forces 14 118 12 [1,3,0,0,8,10,0,5,0,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step54155 : Forces 14 118 12 [1,3,11,0,8,10,0,5,0,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step93943 : Forces 14 118 13 [1,3,0,11,8,10,0,5,0,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step93944 : Forces 14 118 13 [1,3,12,11,8,10,0,5,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163043 : Forces 14 118 15 [1,3,0,11,8,10,12,5,0,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step163044 : Forces 14 118 15 [1,3,14,11,8,10,12,5,0,0,6,7,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step163045 : Forces 14 118 15 [1,3,0,11,8,10,12,5,14,0,6,7,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step163046 : Forces 14 118 15 [1,3,0,11,8,10,12,5,0,14,6,7,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step136593 : Forces 14 118 14 [1,3,0,11,8,10,12,5,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step163043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163044⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163045⟩, step163046⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93945 : Forces 14 118 13 [1,3,0,11,8,10,12,5,0,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step136593
  decide +kernel

theorem step163047 : Forces 14 118 15 [1,3,0,11,8,10,0,5,12,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163048 : Forces 14 118 15 [1,3,14,11,8,10,0,5,12,0,6,7,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step163049 : Forces 14 118 15 [1,3,0,11,8,10,14,5,12,0,6,7,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step163050 : Forces 14 118 15 [1,3,0,11,8,10,0,5,12,14,6,7,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step136594 : Forces 14 118 14 [1,3,0,11,8,10,0,5,12,0,6,7,2] [] Required := by
  refine splitGap ?_ step163047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163048⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163049⟩, True.intro⟩, True.intro⟩, step163050⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93946 : Forces 14 118 13 [1,3,0,11,8,10,0,5,12,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step136594
  decide +kernel

theorem step93947 : Forces 14 118 13 [1,3,0,11,8,10,0,5,0,12,6,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step54156 : Forces 14 118 12 [1,3,0,11,8,10,0,5,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step93943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93944⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93945⟩, True.intro⟩, step93946⟩, step93947⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54157 : Forces 14 118 12 [1,3,0,0,8,10,11,5,0,0,6,7,2] [] Required := by
  refine priced 4 [(1,p 0x2e992940b1c318818c2),(1,p 0x5d325281618c6)] ?_
  decide +kernel

theorem step93948 : Forces 14 118 13 [1,3,0,0,8,10,0,5,11,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step93949 : Forces 14 118 13 [1,3,12,0,8,10,0,5,11,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163051 : Forces 14 118 15 [1,3,0,12,8,10,0,5,11,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163052 : Forces 14 118 15 [1,3,14,12,8,10,0,5,11,0,6,7,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step163053 : Forces 14 118 15 [1,3,0,12,8,10,14,5,11,0,6,7,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step163054 : Forces 14 118 15 [1,3,0,12,8,10,0,5,11,14,6,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step136595 : Forces 14 118 14 [1,3,0,12,8,10,0,5,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step163051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163052⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163053⟩, True.intro⟩, True.intro⟩, step163054⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93950 : Forces 14 118 13 [1,3,0,12,8,10,0,5,11,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step136595
  decide +kernel

theorem step93951 : Forces 14 118 13 [1,3,0,0,8,10,12,5,11,0,6,7,2] [] Required := by
  refine priced 1 [(1,p 0x294a1218c6)] ?_
  decide +kernel

theorem step93952 : Forces 14 118 13 [1,3,0,0,8,10,0,5,11,12,6,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step54158 : Forces 14 118 12 [1,3,0,0,8,10,0,5,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step93948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93949⟩, step93950⟩, True.intro⟩, True.intro⟩, step93951⟩, True.intro⟩, True.intro⟩, step93952⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54159 : Forces 14 118 12 [1,3,0,0,8,10,0,5,0,11,6,7,2] [] Required := by
  refine priced 3 [(1,p 0x5494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step29430 : Forces 14 118 11 [1,3,0,0,8,10,0,5,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step54154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54155⟩, step54156⟩, True.intro⟩, True.intro⟩, step54157⟩, True.intro⟩, step54158⟩, step54159⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29431 : Forces 14 118 11 [1,3,0,0,8,0,10,5,0,0,6,7,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step29432 : Forces 14 118 11 [1,3,0,0,8,0,0,5,10,0,6,7,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step29433 : Forces 14 118 11 [1,3,0,0,8,0,0,5,0,10,6,7,2] [] Required := by
  refine priced 9999 [(333,p 0x1b35282e99062912c518828c2),(667,p 0x1525282288c628b1c318818c2),(1667,p 0x1325282268c628b1c318818c2),(666,p 0x63182108)] ?_
  decide +kernel

theorem step15892 : Forces 14 118 10 [1,3,0,0,8,0,0,5,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step29427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29428⟩, step29429⟩, True.intro⟩, step29430⟩, step29431⟩, True.intro⟩, step29432⟩, step29433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7709 : Forces 14 118 9 [1,3,0,0,8,0,0,5,0,0,6,7,2] [] Required := by
  refine advance 11 13 ?_ step15892
  decide +kernel

theorem step29434 : Forces 14 118 11 [1,3,0,0,0,8,0,5,0,0,6,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step29435 : Forces 14 118 11 [1,3,10,0,0,8,0,5,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step54160 : Forces 14 118 12 [1,3,0,10,0,8,0,5,0,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step54161 : Forces 14 118 12 [1,3,11,10,0,8,0,5,0,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step93953 : Forces 14 118 13 [1,3,0,10,11,8,0,5,0,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step93954 : Forces 14 118 13 [1,3,12,10,11,8,0,5,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163055 : Forces 14 118 15 [1,3,0,10,11,8,12,5,0,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step163056 : Forces 14 118 15 [1,3,14,10,11,8,12,5,0,0,6,7,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step163057 : Forces 14 118 15 [1,3,0,10,11,8,12,5,14,0,6,7,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step163058 : Forces 14 118 15 [1,3,0,10,11,8,12,5,0,14,6,7,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step136596 : Forces 14 118 14 [1,3,0,10,11,8,12,5,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step163055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163056⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163057⟩, step163058⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93955 : Forces 14 118 13 [1,3,0,10,11,8,12,5,0,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step136596
  decide +kernel

theorem step163059 : Forces 14 118 15 [1,3,0,10,11,8,0,5,12,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163060 : Forces 14 118 15 [1,3,14,10,11,8,0,5,12,0,6,7,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step163061 : Forces 14 118 15 [1,3,0,10,11,8,14,5,12,0,6,7,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step163062 : Forces 14 118 15 [1,3,0,10,11,8,0,5,12,14,6,7,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step136597 : Forces 14 118 14 [1,3,0,10,11,8,0,5,12,0,6,7,2] [] Required := by
  refine splitGap ?_ step163059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163060⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163061⟩, True.intro⟩, True.intro⟩, step163062⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93956 : Forces 14 118 13 [1,3,0,10,11,8,0,5,12,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step136597
  decide +kernel

theorem step163063 : Forces 14 118 15 [1,3,0,10,11,8,0,5,0,12,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step163064 : Forces 14 118 15 [1,3,14,10,11,8,0,5,0,12,6,7,2] [] Required := by
  refine collision 1 4 9 13 27 ?_
  decide +kernel

theorem step163065 : Forces 14 118 15 [1,3,0,10,11,8,14,5,0,12,6,7,2] [] Required := by
  refine collision 5 8 9 13 27 ?_
  decide +kernel

theorem step163066 : Forces 14 118 15 [1,3,0,10,11,8,0,5,14,12,6,7,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step136598 : Forces 14 118 14 [1,3,0,10,11,8,0,5,0,12,6,7,2] [] Required := by
  refine splitGap ?_ step163063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163064⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163065⟩, True.intro⟩, step163066⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93957 : Forces 14 118 13 [1,3,0,10,11,8,0,5,0,12,6,7,2] [] Required := by
  refine advance 10 12 ?_ step136598
  decide +kernel

theorem step54162 : Forces 14 118 12 [1,3,0,10,11,8,0,5,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step93953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93954⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93955⟩, True.intro⟩, step93956⟩, step93957⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93958 : Forces 14 118 13 [1,3,0,10,0,8,11,5,0,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step93959 : Forces 14 118 13 [1,3,12,10,0,8,11,5,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step93960 : Forces 14 118 13 [1,3,0,10,12,8,11,5,0,0,6,7,2] [] Required := by
  refine priced 10000 [(3333,p 0xba64a501c318818c2),(3334,p 0x2a4a52)] ?_
  decide +kernel

theorem step163067 : Forces 14 118 15 [1,3,0,10,0,8,11,5,12,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step163068 : Forces 14 118 15 [1,3,14,10,0,8,11,5,12,0,6,7,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step163069 : Forces 14 118 15 [1,3,0,10,14,8,11,5,12,0,6,7,2] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step163070 : Forces 14 118 15 [1,3,0,10,0,8,11,5,12,14,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step136599 : Forces 14 118 14 [1,3,0,10,0,8,11,5,12,0,6,7,2] [] Required := by
  refine splitGap ?_ step163067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163068⟩, True.intro⟩, step163069⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163070⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93961 : Forces 14 118 13 [1,3,0,10,0,8,11,5,12,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step136599
  decide +kernel

theorem step93962 : Forces 14 118 13 [1,3,0,10,0,8,11,5,0,12,6,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x2a525025271e314824418820c2),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step54163 : Forces 14 118 12 [1,3,0,10,0,8,11,5,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step93958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93959⟩, True.intro⟩, step93960⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93961⟩, step93962⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93963 : Forces 14 118 13 [1,3,0,10,0,8,0,5,11,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step93964 : Forces 14 118 13 [1,3,12,10,0,8,0,5,11,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163071 : Forces 14 118 15 [1,3,0,10,12,8,0,5,11,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163072 : Forces 14 118 15 [1,3,14,10,12,8,0,5,11,0,6,7,2] [] Required := by
  refine priced 1 [(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step163073 : Forces 14 118 15 [1,3,0,10,12,8,14,5,11,0,6,7,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step163074 : Forces 14 118 15 [1,3,0,10,12,8,0,5,11,14,6,7,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step136600 : Forces 14 118 14 [1,3,0,10,12,8,0,5,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step163071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163072⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163073⟩, True.intro⟩, True.intro⟩, step163074⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93965 : Forces 14 118 13 [1,3,0,10,12,8,0,5,11,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step136600
  decide +kernel

theorem step163075 : Forces 14 118 15 [1,3,0,10,0,8,12,5,11,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step163076 : Forces 14 118 15 [1,3,14,10,0,8,12,5,11,0,6,7,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step186486 : Forces 14 118 19 [1,3,0,10,14,8,12,5,11,0,6,7,2] [18] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step186487 : Forces 14 118 19 [1,3,18,10,14,8,12,5,11,0,6,7,2] [] Required := by
  refine collision 2 4 6 9 28 ?_
  decide +kernel

theorem step186488 : Forces 14 118 19 [1,3,0,10,14,8,12,5,11,18,6,7,2] [] Required := by
  refine collision 3 5 9 11 24 ?_
  decide +kernel

theorem step185164 : Forces 14 118 18 [1,3,0,10,14,8,12,5,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step186486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186487⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186488⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181310 : Forces 14 118 17 [1,3,0,10,14,8,12,5,11,0,6,7,2] [] Required := by
  refine advance 6 8 ?_ step185164
  decide +kernel

theorem step174615 : Forces 14 118 16 [1,3,0,10,14,8,12,5,11,0,6,7,2] [] Required := by
  refine advance 7 9 ?_ step181310
  decide +kernel

theorem step163077 : Forces 14 118 15 [1,3,0,10,14,8,12,5,11,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step174615
  decide +kernel

theorem step163078 : Forces 14 118 15 [1,3,0,10,0,8,12,5,11,14,6,7,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step136601 : Forces 14 118 14 [1,3,0,10,0,8,12,5,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step163075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163076⟩, True.intro⟩, step163077⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163078⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93966 : Forces 14 118 13 [1,3,0,10,0,8,12,5,11,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step136601
  decide +kernel

theorem step93967 : Forces 14 118 13 [1,3,0,10,0,8,0,5,11,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step54164 : Forces 14 118 12 [1,3,0,10,0,8,0,5,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step93963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93964⟩, True.intro⟩, step93965⟩, True.intro⟩, step93966⟩, True.intro⟩, True.intro⟩, step93967⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54165 : Forces 14 118 12 [1,3,0,10,0,8,0,5,0,11,6,7,2] [] Required := by
  refine priced 6 [(1,p 0xb94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step29436 : Forces 14 118 11 [1,3,0,10,0,8,0,5,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step54160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54161⟩, True.intro⟩, step54162⟩, True.intro⟩, step54163⟩, True.intro⟩, step54164⟩, step54165⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54166 : Forces 14 118 12 [1,3,0,0,10,8,0,5,0,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step54167 : Forces 14 118 12 [1,3,11,0,10,8,0,5,0,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step93968 : Forces 14 118 13 [1,3,0,11,10,8,0,5,0,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step93969 : Forces 14 118 13 [1,3,12,11,10,8,0,5,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step93970 : Forces 14 118 13 [1,3,0,11,10,8,12,5,0,0,6,7,2] [] Required := by
  refine priced 4 [(1,p 0xba64a501c318818c2),(1,p 0x174c94a018c6)] ?_
  decide +kernel

theorem step163079 : Forces 14 118 15 [1,3,0,11,10,8,0,5,12,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163080 : Forces 14 118 15 [1,3,14,11,10,8,0,5,12,0,6,7,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step181311 : Forces 14 118 17 [1,3,0,11,10,8,14,5,12,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181312 : Forces 14 118 17 [1,3,16,11,10,8,14,5,12,0,6,7,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step181313 : Forces 14 118 17 [1,3,0,11,10,8,14,5,12,16,6,7,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step174616 : Forces 14 118 16 [1,3,0,11,10,8,14,5,12,0,6,7,2] [] Required := by
  refine splitGap ?_ step181311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181312⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181313⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163081 : Forces 14 118 15 [1,3,0,11,10,8,14,5,12,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step174616
  decide +kernel

theorem step163082 : Forces 14 118 15 [1,3,0,11,10,8,0,5,12,14,6,7,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step136602 : Forces 14 118 14 [1,3,0,11,10,8,0,5,12,0,6,7,2] [] Required := by
  refine splitGap ?_ step163079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163080⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163081⟩, True.intro⟩, True.intro⟩, step163082⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93971 : Forces 14 118 13 [1,3,0,11,10,8,0,5,12,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step136602
  decide +kernel

theorem step93972 : Forces 14 118 13 [1,3,0,11,10,8,0,5,0,12,6,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step54168 : Forces 14 118 12 [1,3,0,11,10,8,0,5,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step93968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93969⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93970⟩, True.intro⟩, step93971⟩, step93972⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54169 : Forces 14 118 12 [1,3,0,0,10,8,11,5,0,0,6,7,2] [] Required := by
  refine priced 4 [(1,p 0x2e992940b1c318818c2),(1,p 0x5d325281618c6)] ?_
  decide +kernel

theorem step93973 : Forces 14 118 13 [1,3,0,0,10,8,0,5,11,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step93974 : Forces 14 118 13 [1,3,12,0,10,8,0,5,11,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163083 : Forces 14 118 15 [1,3,0,12,10,8,0,5,11,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163084 : Forces 14 118 15 [1,3,14,12,10,8,0,5,11,0,6,7,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step163085 : Forces 14 118 15 [1,3,0,12,10,8,14,5,11,0,6,7,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step163086 : Forces 14 118 15 [1,3,0,12,10,8,0,5,11,14,6,7,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step136603 : Forces 14 118 14 [1,3,0,12,10,8,0,5,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step163083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163084⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163085⟩, True.intro⟩, True.intro⟩, step163086⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93975 : Forces 14 118 13 [1,3,0,12,10,8,0,5,11,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step136603
  decide +kernel

theorem step93976 : Forces 14 118 13 [1,3,0,0,10,8,12,5,11,0,6,7,2] [] Required := by
  refine priced 9999 [(476,p 0x366a92314816a3912c518828c2),(1905,p 0x16a50b1c318818c2)] ?_
  decide +kernel

theorem step93977 : Forces 14 118 13 [1,3,0,0,10,8,0,5,11,12,6,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step54170 : Forces 14 118 12 [1,3,0,0,10,8,0,5,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step93973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93974⟩, step93975⟩, True.intro⟩, True.intro⟩, step93976⟩, True.intro⟩, True.intro⟩, step93977⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54171 : Forces 14 118 12 [1,3,0,0,10,8,0,5,0,11,6,7,2] [] Required := by
  refine priced 3 [(1,p 0x5494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step29437 : Forces 14 118 11 [1,3,0,0,10,8,0,5,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step54166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54167⟩, step54168⟩, True.intro⟩, True.intro⟩, step54169⟩, True.intro⟩, step54170⟩, step54171⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29438 : Forces 14 118 11 [1,3,0,0,0,8,10,5,0,0,6,7,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step29439 : Forces 14 118 11 [1,3,0,0,0,8,0,5,10,0,6,7,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step29440 : Forces 14 118 11 [1,3,0,0,0,8,0,5,0,10,6,7,2] [] Required := by
  refine priced 9998 [(161,p 0x1b35282e51cc4d134618830c2),(968,p 0x1729282241cc3cd24418820c2),(323,p 0x1529282241cc3cd24318818c2),(322,p 0x1529282241cc34b1c318818c2)] ?_
  decide +kernel

theorem step15893 : Forces 14 118 10 [1,3,0,0,0,8,0,5,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step29434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29435⟩, step29436⟩, step29437⟩, True.intro⟩, step29438⟩, True.intro⟩, step29439⟩, step29440⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7710 : Forces 14 118 9 [1,3,0,0,0,8,0,5,0,0,6,7,2] [] Required := by
  refine advance 11 13 ?_ step15893
  decide +kernel

theorem step7711 : Forces 14 118 9 [1,3,0,0,0,0,8,5,0,0,6,7,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step7712 : Forces 14 118 9 [1,3,0,0,0,0,0,5,8,0,6,7,2] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step7713 : Forces 14 118 9 [1,3,0,0,0,0,0,5,0,8,6,7,2] [] Required := by
  refine priced 3 [(1,p 0x2a4a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step3281 : Forces 14 118 8 [1,3,0,0,0,0,0,5,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step7706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7707⟩, step7708⟩, step7709⟩, step7710⟩, step7711⟩, True.intro⟩, step7712⟩, step7713⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3282 : Forces 14 118 8 [1,3,0,0,0,0,0,5,0,0,0,6,2] [7] Required := by
  refine priced 58 [(4,p 0x36db65a5055344f34518828c2),(2,p 0x36daa52504d13cd24418820c2),(2,p 0x36aa64a5044f3491c318818c2)] ?_
  decide +kernel

theorem step3283 : Forces 14 118 8 [1,3,7,0,0,0,0,5,0,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5d525291e6962108)] ?_
  decide +kernel

theorem step15894 : Forces 14 118 10 [1,3,0,7,0,0,0,5,0,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a9a2394834518828c2),(2,p 0x1b6d529282689e314824418820c2),(2,p 0x6d54c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step15895 : Forces 14 118 10 [1,3,9,7,0,0,0,5,0,0,0,6,2] [] Required := by
  refine priced 10000 [(270,p 0xdb6a94941544d18a40a51852882942),(541,p 0xdb6a94941344d14a40a51852882942),(270,p 0xdaea9494133cd14a40a51852882942),(541,p 0x1b55529282679a2948),(810,p 0x6d54c94a089e314a)] ?_
  decide +kernel

end Pure14L118
