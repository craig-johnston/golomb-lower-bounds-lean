import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22242 : Forces 13 101 9 [1,2,0,0,0,0,0,4,0,7,6,5] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step22243 : Forces 13 101 9 [1,2,8,0,0,0,0,4,0,7,6,5] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step50147 : Forces 13 101 10 [1,2,0,8,0,0,0,4,0,7,6,5] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step50148 : Forces 13 101 10 [1,2,9,8,0,0,0,4,0,7,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step100780 : Forces 13 101 11 [1,2,0,8,9,0,0,4,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step100781 : Forces 13 101 11 [1,2,10,8,9,0,0,4,0,7,6,5] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step253241 : Forces 13 101 13 [1,2,0,8,9,10,0,4,0,7,6,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step253242 : Forces 13 101 13 [1,2,12,8,9,10,0,4,0,7,6,5] [] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step403979 : Forces 13 101 15 [1,2,0,8,9,10,12,4,0,7,6,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step403980 : Forces 13 101 15 [1,2,14,8,9,10,12,4,0,7,6,5] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step403981 : Forces 13 101 15 [1,2,0,8,9,10,12,4,14,7,6,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step349134 : Forces 13 101 14 [1,2,0,8,9,10,12,4,0,7,6,5] [] Required := by
  refine splitGap ?_ step403979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403980⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403981⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253243 : Forces 13 101 13 [1,2,0,8,9,10,12,4,0,7,6,5] [] Required := by
  refine advance 9 11 ?_ step349134
  decide +kernel

theorem step253244 : Forces 13 101 13 [1,2,0,8,9,10,0,4,12,7,6,5] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step165906 : Forces 13 101 12 [1,2,0,8,9,10,0,4,0,7,6,5] [] Required := by
  refine splitGap ?_ step253241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253242⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253243⟩, True.intro⟩, step253244⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100782 : Forces 13 101 11 [1,2,0,8,9,10,0,4,0,7,6,5] [] Required := by
  refine advance 10 12 ?_ step165906
  decide +kernel

theorem step253245 : Forces 13 101 13 [1,2,0,8,9,0,10,4,0,7,6,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step253246 : Forces 13 101 13 [1,2,12,8,9,0,10,4,0,7,6,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step432201 : Forces 13 101 16 [1,2,0,8,9,12,10,4,0,7,6,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432202 : Forces 13 101 16 [1,2,15,8,9,12,10,4,0,7,6,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step432203 : Forces 13 101 16 [1,2,0,8,9,12,10,4,15,7,6,5] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step403982 : Forces 13 101 15 [1,2,0,8,9,12,10,4,0,7,6,5] [] Required := by
  refine splitGap ?_ step432201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432203⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349135 : Forces 13 101 14 [1,2,0,8,9,12,10,4,0,7,6,5] [] Required := by
  refine advance 6 8 ?_ step403982
  decide +kernel

theorem step253247 : Forces 13 101 13 [1,2,0,8,9,12,10,4,0,7,6,5] [] Required := by
  refine advance 9 11 ?_ step349135
  decide +kernel

theorem step253248 : Forces 13 101 13 [1,2,0,8,9,0,10,4,12,7,6,5] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step165907 : Forces 13 101 12 [1,2,0,8,9,0,10,4,0,7,6,5] [] Required := by
  refine splitGap ?_ step253245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253246⟩, True.intro⟩, True.intro⟩, step253247⟩, True.intro⟩, True.intro⟩, step253248⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100783 : Forces 13 101 11 [1,2,0,8,9,0,10,4,0,7,6,5] [] Required := by
  refine advance 10 12 ?_ step165907
  decide +kernel

theorem step100784 : Forces 13 101 11 [1,2,0,8,9,0,0,4,10,7,6,5] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step50149 : Forces 13 101 10 [1,2,0,8,9,0,0,4,0,7,6,5] [] Required := by
  refine splitGap ?_ step100780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100781⟩, True.intro⟩, True.intro⟩, step100782⟩, step100783⟩, True.intro⟩, step100784⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100785 : Forces 13 101 11 [1,2,0,8,0,9,0,4,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step100786 : Forces 13 101 11 [1,2,10,8,0,9,0,4,0,7,6,5] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step100787 : Forces 13 101 11 [1,2,0,8,10,9,0,4,0,7,6,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step253249 : Forces 13 101 13 [1,2,0,8,0,9,10,4,0,7,6,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step253250 : Forces 13 101 13 [1,2,12,8,0,9,10,4,0,7,6,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step432204 : Forces 13 101 16 [1,2,0,8,12,9,10,4,0,7,6,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432205 : Forces 13 101 16 [1,2,15,8,12,9,10,4,0,7,6,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step432206 : Forces 13 101 16 [1,2,0,8,12,9,10,4,15,7,6,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step403983 : Forces 13 101 15 [1,2,0,8,12,9,10,4,0,7,6,5] [] Required := by
  refine splitGap ?_ step432204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432206⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349136 : Forces 13 101 14 [1,2,0,8,12,9,10,4,0,7,6,5] [] Required := by
  refine advance 6 8 ?_ step403983
  decide +kernel

theorem step253251 : Forces 13 101 13 [1,2,0,8,12,9,10,4,0,7,6,5] [] Required := by
  refine advance 9 11 ?_ step349136
  decide +kernel

theorem step253252 : Forces 13 101 13 [1,2,0,8,0,9,10,4,12,7,6,5] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step165908 : Forces 13 101 12 [1,2,0,8,0,9,10,4,0,7,6,5] [] Required := by
  refine splitGap ?_ step253249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253250⟩, True.intro⟩, step253251⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253252⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100788 : Forces 13 101 11 [1,2,0,8,0,9,10,4,0,7,6,5] [] Required := by
  refine advance 10 12 ?_ step165908
  decide +kernel

theorem step100789 : Forces 13 101 11 [1,2,0,8,0,9,0,4,10,7,6,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step50150 : Forces 13 101 10 [1,2,0,8,0,9,0,4,0,7,6,5] [] Required := by
  refine splitGap ?_ step100785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100786⟩, True.intro⟩, step100787⟩, True.intro⟩, step100788⟩, True.intro⟩, step100789⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50151 : Forces 13 101 10 [1,2,0,8,0,0,9,4,0,7,6,5] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step50152 : Forces 13 101 10 [1,2,0,8,0,0,0,4,9,7,6,5] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step22244 : Forces 13 101 9 [1,2,0,8,0,0,0,4,0,7,6,5] [] Required := by
  refine splitGap ?_ step50147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50148⟩, True.intro⟩, step50149⟩, step50150⟩, step50151⟩, True.intro⟩, step50152⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50153 : Forces 13 101 10 [1,2,0,0,8,0,0,4,0,7,6,5] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step50154 : Forces 13 101 10 [1,2,9,0,8,0,0,4,0,7,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step100790 : Forces 13 101 11 [1,2,0,9,8,0,0,4,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step100791 : Forces 13 101 11 [1,2,10,9,8,0,0,4,0,7,6,5] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step100792 : Forces 13 101 11 [1,2,0,9,8,10,0,4,0,7,6,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step253253 : Forces 13 101 13 [1,2,0,9,8,0,10,4,0,7,6,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step253254 : Forces 13 101 13 [1,2,12,9,8,0,10,4,0,7,6,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step432207 : Forces 13 101 16 [1,2,0,9,8,12,10,4,0,7,6,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432208 : Forces 13 101 16 [1,2,15,9,8,12,10,4,0,7,6,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step432209 : Forces 13 101 16 [1,2,0,9,8,12,10,4,15,7,6,5] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step403984 : Forces 13 101 15 [1,2,0,9,8,12,10,4,0,7,6,5] [] Required := by
  refine splitGap ?_ step432207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432208⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432209⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349137 : Forces 13 101 14 [1,2,0,9,8,12,10,4,0,7,6,5] [] Required := by
  refine advance 6 8 ?_ step403984
  decide +kernel

theorem step253255 : Forces 13 101 13 [1,2,0,9,8,12,10,4,0,7,6,5] [] Required := by
  refine advance 9 11 ?_ step349137
  decide +kernel

theorem step253256 : Forces 13 101 13 [1,2,0,9,8,0,10,4,12,7,6,5] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step165909 : Forces 13 101 12 [1,2,0,9,8,0,10,4,0,7,6,5] [] Required := by
  refine splitGap ?_ step253253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253254⟩, True.intro⟩, True.intro⟩, step253255⟩, True.intro⟩, True.intro⟩, step253256⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100793 : Forces 13 101 11 [1,2,0,9,8,0,10,4,0,7,6,5] [] Required := by
  refine advance 10 12 ?_ step165909
  decide +kernel

theorem step100794 : Forces 13 101 11 [1,2,0,9,8,0,0,4,10,7,6,5] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step50155 : Forces 13 101 10 [1,2,0,9,8,0,0,4,0,7,6,5] [] Required := by
  refine splitGap ?_ step100790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100791⟩, True.intro⟩, True.intro⟩, step100792⟩, step100793⟩, True.intro⟩, step100794⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100795 : Forces 13 101 11 [1,2,0,0,8,9,0,4,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step100796 : Forces 13 101 11 [1,2,10,0,8,9,0,4,0,7,6,5] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step100797 : Forces 13 101 11 [1,2,0,10,8,9,0,4,0,7,6,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step253257 : Forces 13 101 13 [1,2,0,0,8,9,10,4,0,7,6,5] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step253258 : Forces 13 101 13 [1,2,12,0,8,9,10,4,0,7,6,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step432210 : Forces 13 101 16 [1,2,0,12,8,9,10,4,0,7,6,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432211 : Forces 13 101 16 [1,2,15,12,8,9,10,4,0,7,6,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step432212 : Forces 13 101 16 [1,2,0,12,8,9,10,4,15,7,6,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step403985 : Forces 13 101 15 [1,2,0,12,8,9,10,4,0,7,6,5] [] Required := by
  refine splitGap ?_ step432210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432211⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432212⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349138 : Forces 13 101 14 [1,2,0,12,8,9,10,4,0,7,6,5] [] Required := by
  refine advance 6 8 ?_ step403985
  decide +kernel

theorem step253259 : Forces 13 101 13 [1,2,0,12,8,9,10,4,0,7,6,5] [] Required := by
  refine advance 9 11 ?_ step349138
  decide +kernel

theorem step253260 : Forces 13 101 13 [1,2,0,0,8,9,10,4,12,7,6,5] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step165910 : Forces 13 101 12 [1,2,0,0,8,9,10,4,0,7,6,5] [] Required := by
  refine splitGap ?_ step253257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253258⟩, step253259⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253260⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100798 : Forces 13 101 11 [1,2,0,0,8,9,10,4,0,7,6,5] [] Required := by
  refine advance 10 12 ?_ step165910
  decide +kernel

theorem step100799 : Forces 13 101 11 [1,2,0,0,8,9,0,4,10,7,6,5] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step50156 : Forces 13 101 10 [1,2,0,0,8,9,0,4,0,7,6,5] [] Required := by
  refine splitGap ?_ step100795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100796⟩, step100797⟩, True.intro⟩, True.intro⟩, step100798⟩, True.intro⟩, step100799⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50157 : Forces 13 101 10 [1,2,0,0,8,0,9,4,0,7,6,5] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step50158 : Forces 13 101 10 [1,2,0,0,8,0,0,4,9,7,6,5] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step22245 : Forces 13 101 9 [1,2,0,0,8,0,0,4,0,7,6,5] [] Required := by
  refine splitGap ?_ step50153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50154⟩, step50155⟩, True.intro⟩, step50156⟩, step50157⟩, True.intro⟩, step50158⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50159 : Forces 13 101 10 [1,2,0,0,0,8,0,4,0,7,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step50160 : Forces 13 101 10 [1,2,9,0,0,8,0,4,0,7,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step100800 : Forces 13 101 11 [1,2,0,9,0,8,0,4,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step100801 : Forces 13 101 11 [1,2,10,9,0,8,0,4,0,7,6,5] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step100802 : Forces 13 101 11 [1,2,0,9,10,8,0,4,0,7,6,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step100803 : Forces 13 101 11 [1,2,0,9,0,8,10,4,0,7,6,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step100804 : Forces 13 101 11 [1,2,0,9,0,8,0,4,10,7,6,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step50161 : Forces 13 101 10 [1,2,0,9,0,8,0,4,0,7,6,5] [] Required := by
  refine splitGap ?_ step100800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100801⟩, True.intro⟩, step100802⟩, True.intro⟩, step100803⟩, True.intro⟩, step100804⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100805 : Forces 13 101 11 [1,2,0,0,9,8,0,4,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step100806 : Forces 13 101 11 [1,2,10,0,9,8,0,4,0,7,6,5] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step253261 : Forces 13 101 13 [1,2,0,10,9,8,0,4,0,7,6,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step253262 : Forces 13 101 13 [1,2,12,10,9,8,0,4,0,7,6,5] [] Required := by
  refine priced 9 [(1,p 0x32525044839839ca),(1,p 0x1525282241cc)] ?_
  decide +kernel

theorem step403986 : Forces 13 101 15 [1,2,0,10,9,8,12,4,0,7,6,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step403987 : Forces 13 101 15 [1,2,14,10,9,8,12,4,0,7,6,5] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step403988 : Forces 13 101 15 [1,2,0,10,9,8,12,4,14,7,6,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step349139 : Forces 13 101 14 [1,2,0,10,9,8,12,4,0,7,6,5] [] Required := by
  refine splitGap ?_ step403986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403987⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403988⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253263 : Forces 13 101 13 [1,2,0,10,9,8,12,4,0,7,6,5] [] Required := by
  refine advance 9 11 ?_ step349139
  decide +kernel

theorem step253264 : Forces 13 101 13 [1,2,0,10,9,8,0,4,12,7,6,5] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step165911 : Forces 13 101 12 [1,2,0,10,9,8,0,4,0,7,6,5] [] Required := by
  refine splitGap ?_ step253261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253262⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253263⟩, True.intro⟩, step253264⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100807 : Forces 13 101 11 [1,2,0,10,9,8,0,4,0,7,6,5] [] Required := by
  refine advance 10 12 ?_ step165911
  decide +kernel

theorem step100808 : Forces 13 101 11 [1,2,0,0,9,8,10,4,0,7,6,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step100809 : Forces 13 101 11 [1,2,0,0,9,8,0,4,10,7,6,5] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step50162 : Forces 13 101 10 [1,2,0,0,9,8,0,4,0,7,6,5] [] Required := by
  refine splitGap ?_ step100805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100806⟩, step100807⟩, True.intro⟩, True.intro⟩, step100808⟩, True.intro⟩, step100809⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50163 : Forces 13 101 10 [1,2,0,0,0,8,9,4,0,7,6,5] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step50164 : Forces 13 101 10 [1,2,0,0,0,8,0,4,9,7,6,5] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step22246 : Forces 13 101 9 [1,2,0,0,0,8,0,4,0,7,6,5] [] Required := by
  refine splitGap ?_ step50159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50160⟩, step50161⟩, step50162⟩, True.intro⟩, step50163⟩, True.intro⟩, step50164⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50165 : Forces 13 101 10 [1,2,0,0,0,0,8,4,0,7,6,5] [9] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step50166 : Forces 13 101 10 [1,2,9,0,0,0,8,4,0,7,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step100810 : Forces 13 101 11 [1,2,0,9,0,0,8,4,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step100811 : Forces 13 101 11 [1,2,10,9,0,0,8,4,0,7,6,5] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step403989 : Forces 13 101 15 [1,2,0,9,10,0,8,4,0,7,6,5] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step403990 : Forces 13 101 15 [1,2,14,9,10,0,8,4,0,7,6,5] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e4483143988),(2,p 0x318c)] ?_
  decide +kernel

theorem step432213 : Forces 13 101 16 [1,2,0,9,10,14,8,4,0,7,6,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432214 : Forces 13 101 16 [1,2,15,9,10,14,8,4,0,7,6,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step432215 : Forces 13 101 16 [1,2,0,9,10,14,8,4,15,7,6,5] [] Required := by
  refine collision 3 6 8 12 33 ?_
  decide +kernel

theorem step403991 : Forces 13 101 15 [1,2,0,9,10,14,8,4,0,7,6,5] [] Required := by
  refine splitGap ?_ step432213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432214⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432215⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403992 : Forces 13 101 15 [1,2,0,9,10,0,8,4,14,7,6,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step349140 : Forces 13 101 14 [1,2,0,9,10,0,8,4,0,7,6,5] [] Required := by
  refine splitGap ?_ step403989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403990⟩, True.intro⟩, True.intro⟩, step403991⟩, True.intro⟩, True.intro⟩, step403992⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253265 : Forces 13 101 13 [1,2,0,9,10,0,8,4,0,7,6,5] [] Required := by
  refine advance 9 11 ?_ step349140
  decide +kernel

theorem step165912 : Forces 13 101 12 [1,2,0,9,10,0,8,4,0,7,6,5] [] Required := by
  refine advance 6 8 ?_ step253265
  decide +kernel

theorem step100812 : Forces 13 101 11 [1,2,0,9,10,0,8,4,0,7,6,5] [] Required := by
  refine advance 10 12 ?_ step165912
  decide +kernel

theorem step100813 : Forces 13 101 11 [1,2,0,9,0,10,8,4,0,7,6,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step100814 : Forces 13 101 11 [1,2,0,9,0,0,8,4,10,7,6,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step50167 : Forces 13 101 10 [1,2,0,9,0,0,8,4,0,7,6,5] [] Required := by
  refine splitGap ?_ step100810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100811⟩, True.intro⟩, step100812⟩, step100813⟩, True.intro⟩, True.intro⟩, step100814⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100815 : Forces 13 101 11 [1,2,0,0,9,0,8,4,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step100816 : Forces 13 101 11 [1,2,10,0,9,0,8,4,0,7,6,5] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step403993 : Forces 13 101 15 [1,2,0,10,9,0,8,4,0,7,6,5] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step403994 : Forces 13 101 15 [1,2,14,10,9,0,8,4,0,7,6,5] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e4483143988),(2,p 0x318c)] ?_
  decide +kernel

theorem step432216 : Forces 13 101 16 [1,2,0,10,9,14,8,4,0,7,6,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432217 : Forces 13 101 16 [1,2,15,10,9,14,8,4,0,7,6,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step432218 : Forces 13 101 16 [1,2,0,10,9,14,8,4,15,7,6,5] [] Required := by
  refine collision 3 6 8 12 33 ?_
  decide +kernel

theorem step403995 : Forces 13 101 15 [1,2,0,10,9,14,8,4,0,7,6,5] [] Required := by
  refine splitGap ?_ step432216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432217⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432218⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403996 : Forces 13 101 15 [1,2,0,10,9,0,8,4,14,7,6,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step349141 : Forces 13 101 14 [1,2,0,10,9,0,8,4,0,7,6,5] [] Required := by
  refine splitGap ?_ step403993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403994⟩, True.intro⟩, True.intro⟩, step403995⟩, True.intro⟩, True.intro⟩, step403996⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253266 : Forces 13 101 13 [1,2,0,10,9,0,8,4,0,7,6,5] [] Required := by
  refine advance 9 11 ?_ step349141
  decide +kernel

theorem step165913 : Forces 13 101 12 [1,2,0,10,9,0,8,4,0,7,6,5] [] Required := by
  refine advance 6 8 ?_ step253266
  decide +kernel

theorem step100817 : Forces 13 101 11 [1,2,0,10,9,0,8,4,0,7,6,5] [] Required := by
  refine advance 10 12 ?_ step165913
  decide +kernel

theorem step100818 : Forces 13 101 11 [1,2,0,0,9,10,8,4,0,7,6,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step100819 : Forces 13 101 11 [1,2,0,0,9,0,8,4,10,7,6,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step50168 : Forces 13 101 10 [1,2,0,0,9,0,8,4,0,7,6,5] [] Required := by
  refine splitGap ?_ step100815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100816⟩, step100817⟩, True.intro⟩, step100818⟩, True.intro⟩, True.intro⟩, step100819⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100820 : Forces 13 101 11 [1,2,0,0,0,9,8,4,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step100821 : Forces 13 101 11 [1,2,10,0,0,9,8,4,0,7,6,5] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step403997 : Forces 13 101 15 [1,2,0,10,0,9,8,4,0,7,6,5] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step403998 : Forces 13 101 15 [1,2,14,10,0,9,8,4,0,7,6,5] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step432219 : Forces 13 101 16 [1,2,0,10,14,9,8,4,0,7,6,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432220 : Forces 13 101 16 [1,2,15,10,14,9,8,4,0,7,6,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step432221 : Forces 13 101 16 [1,2,0,10,14,9,8,4,15,7,6,5] [] Required := by
  refine collision 3 6 8 12 33 ?_
  decide +kernel

theorem step403999 : Forces 13 101 15 [1,2,0,10,14,9,8,4,0,7,6,5] [] Required := by
  refine splitGap ?_ step432219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432220⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432221⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404000 : Forces 13 101 15 [1,2,0,10,0,9,8,4,14,7,6,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step349142 : Forces 13 101 14 [1,2,0,10,0,9,8,4,0,7,6,5] [] Required := by
  refine splitGap ?_ step403997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403998⟩, True.intro⟩, step403999⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404000⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253267 : Forces 13 101 13 [1,2,0,10,0,9,8,4,0,7,6,5] [] Required := by
  refine advance 9 11 ?_ step349142
  decide +kernel

theorem step165914 : Forces 13 101 12 [1,2,0,10,0,9,8,4,0,7,6,5] [] Required := by
  refine advance 6 8 ?_ step253267
  decide +kernel

theorem step100822 : Forces 13 101 11 [1,2,0,10,0,9,8,4,0,7,6,5] [] Required := by
  refine advance 10 12 ?_ step165914
  decide +kernel

theorem step100823 : Forces 13 101 11 [1,2,0,0,10,9,8,4,0,7,6,5] [] Required := by
  refine priced 9999 [(476,p 0x64c4a05a4e25261292912c518828c2),(1905,p 0x992940b1c318818c2),(952,p 0x2108)] ?_
  decide +kernel

theorem step100824 : Forces 13 101 11 [1,2,0,0,0,9,8,4,10,7,6,5] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step50169 : Forces 13 101 10 [1,2,0,0,0,9,8,4,0,7,6,5] [] Required := by
  refine splitGap ?_ step100820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100821⟩, step100822⟩, step100823⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100824⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50170 : Forces 13 101 10 [1,2,0,0,0,0,8,4,9,7,6,5] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step22247 : Forces 13 101 9 [1,2,0,0,0,0,8,4,0,7,6,5] [] Required := by
  refine splitGap ?_ step50165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50166⟩, step50167⟩, step50168⟩, step50169⟩, True.intro⟩, True.intro⟩, step50170⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22248 : Forces 13 101 9 [1,2,0,0,0,0,0,4,8,7,6,5] [] Required := by
  refine priced 18 [(1,p 0x4d344f2c518828c2),(1,p 0x4d13cd24418820c2),(1,p 0x44f34b1c318818c2)] ?_
  decide +kernel

theorem step10428 : Forces 13 101 8 [1,2,0,0,0,0,0,4,0,7,6,5] [] Required := by
  refine splitGap ?_ step22242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22243⟩, step22244⟩, step22245⟩, step22246⟩, step22247⟩, True.intro⟩, step22248⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1472 : Forces 13 101 6 [1,2,0,0,0,0,0,0,4,0,0,0] [5] Required := by
  refine priced 18 [(1,p 0xcb2c98a4994d344f2c518828c2),(1,p 0xcb2c98a4934d13cd24418820c2),(1,p 0x32c98a51344f34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step1473 : Forces 13 101 6 [1,2,5,0,0,0,0,0,4,0,0,0] [] Required := by
  refine priced 9999 [(96,p 0x65964c524baa9a278c41862083102),(385,p 0x65964c524aa689e68a41852082902),(384,p 0x65964b5249a689e58841842082102),(289,p 0x65964a5249a289e58841842082102),(384,p 0x65964a5249a279a58841842082102),(1026,p 0x659294a2679a294a),(353,p 0x657294a2279a294a),(96,p 0x6318294a2279a294a),(352,p 0x18c60a52879a294a)] ?_
  decide +kernel

theorem step1474 : Forces 13 101 6 [1,2,0,5,0,0,0,0,4,0,0,0] [] Required := by
  refine priced 10000 [(667,p 0x65964c524ca69a239482c518828c2),(666,p 0x65964c5249a689e314824418820c2),(4000,p 0x6318)] ?_
  decide +kernel

theorem step1475 : Forces 13 101 6 [1,2,0,0,5,0,0,0,4,0,0,0] [] Required := by
  refine priced 10001 [(417,p 0x65964c524cae992628f34618830c2),(208,p 0x65964c524baa990628d2c518828c2),(208,p 0x65964c524aa688e628d2c518828c2),(417,p 0x65964b5249a278e628b1c318818c2),(208,p 0x64b5ac39ce)] ?_
  decide +kernel

theorem step1476 : Forces 13 101 6 [1,2,0,0,0,5,0,0,4,0,0,0] [] Required := by
  refine priced 10002 [(26,p 0x65964c524cb259cc5513c718838c2),(394,p 0x65964c524caa51cc4cf34618830c2),(394,p 0x65964c524aa641cc3cd24418820c2),(315,p 0x65964c5249a641cc3cd24418820c2),(26,p 0x6595ca5249a241cc3c91c318818c2),(157,p 0x6595ca52499e39cc3491c318818c2),(27,p 0xcb2b94a4933c7398314a1c318818c2)] ?_
  decide +kernel

theorem step1477 : Forces 13 101 6 [1,2,0,0,0,0,5,0,4,0,0,0] [] Required := by
  refine priced 10002 [(476,p 0x65964c524b9483934cf2c518828c2),(476,p 0x65964c52499283913cd24418820c2),(477,p 0x65964c52499283913cb24418820c2),(476,p 0x64b5ac294a),(476,p 0x325ad6)] ?_
  decide +kernel

theorem step1478 : Forces 13 101 6 [1,2,0,0,0,0,0,5,4,0,0,0] [] Required := by
  refine priced 10003 [(400,p 0x65964c52462905534cf34518828c2),(89,p 0x65964c52462904d344f2c518828c2),(400,p 0x65964c52462904d344d2c518828c2),(44,p 0x65964c5245a904d33cb24418820c2),(89,p 0x65964b52452904d33c924418820c2),(45,p 0x65964b52452904d134924418820c2),(89,p 0x6595cb52452904d134924418820c2)] ?_
  decide +kernel

theorem step1479 : Forces 13 101 6 [1,2,0,0,0,0,0,0,4,5,0,0] [] Required := by
  refine priced 10002 [(139,p 0x659316a18b4995d54cf34618830c2),(139,p 0x659316a18b49955344f2c518828c2),(278,p 0x659316a18b4975513cd24418820c2),(138,p 0x659316a18b4974d13cd24418820c2),(278,p 0x659316a18b4934d13cd24418820c2),(417,p 0x659316a18b4934cf3cd24418820c2),(139,p 0x6592d6a16b4933cf3491c318818c2)] ?_
  decide +kernel

end Pure13L101
