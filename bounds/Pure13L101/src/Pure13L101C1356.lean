import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38939 : Forces 13 101 9 [1,4,0,0,0,0,0,3,0,6,7,2] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step38940 : Forces 13 101 9 [1,4,8,0,0,0,0,3,0,6,7,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step142253 : Forces 13 101 11 [1,4,0,8,0,0,0,3,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step142254 : Forces 13 101 11 [1,4,10,8,0,0,0,3,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step220190 : Forces 13 101 12 [1,4,0,8,10,0,0,3,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step220191 : Forces 13 101 12 [1,4,11,8,10,0,0,3,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step313371 : Forces 13 101 13 [1,4,0,8,10,11,0,3,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step421960 : Forces 13 101 15 [1,4,12,8,10,11,0,3,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step421961 : Forces 13 101 15 [1,4,12,8,10,11,14,3,0,6,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step421962 : Forces 13 101 15 [1,4,12,8,10,11,0,3,14,6,7,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step384053 : Forces 13 101 14 [1,4,12,8,10,11,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step421960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421961⟩, True.intro⟩, step421962⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313372 : Forces 13 101 13 [1,4,12,8,10,11,0,3,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step384053
  decide +kernel

theorem step313373 : Forces 13 101 13 [1,4,0,8,10,11,12,3,0,6,7,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step313374 : Forces 13 101 13 [1,4,0,8,10,11,0,3,12,6,7,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step220192 : Forces 13 101 12 [1,4,0,8,10,11,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step313371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313372⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313373⟩, True.intro⟩, step313374⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313375 : Forces 13 101 13 [1,4,0,8,10,0,11,3,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step313376 : Forces 13 101 13 [1,4,12,8,10,0,11,3,0,6,7,2] [] Required := by
  refine priced 4 [(1,p 0x1325281e318a),(1,p 0x4c94a0318c)] ?_
  decide +kernel

theorem step447585 : Forces 13 101 17 [1,4,0,8,10,12,11,3,0,6,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450071 : Forces 13 101 18 [1,4,16,8,10,12,11,3,0,6,7,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step450072 : Forces 13 101 18 [1,4,16,8,10,12,11,3,17,6,7,2] [] Required := by
  refine collision 3 6 8 11 30 ?_
  decide +kernel

theorem step447586 : Forces 13 101 17 [1,4,16,8,10,12,11,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step450071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450072⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step447587 : Forces 13 101 17 [1,4,0,8,10,12,11,3,16,6,7,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step440131 : Forces 13 101 16 [1,4,0,8,10,12,11,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step447585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447586⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447587⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421963 : Forces 13 101 15 [1,4,0,8,10,12,11,3,0,6,7,2] [] Required := by
  refine advance 9 12 ?_ step440131
  decide +kernel

theorem step384054 : Forces 13 101 14 [1,4,0,8,10,12,11,3,0,6,7,2] [] Required := by
  refine advance 6 8 ?_ step421963
  decide +kernel

theorem step313377 : Forces 13 101 13 [1,4,0,8,10,12,11,3,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step384054
  decide +kernel

theorem step313378 : Forces 13 101 13 [1,4,0,8,10,0,11,3,12,6,7,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step220193 : Forces 13 101 12 [1,4,0,8,10,0,11,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step313375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313376⟩, True.intro⟩, True.intro⟩, step313377⟩, True.intro⟩, True.intro⟩, step313378⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220194 : Forces 13 101 12 [1,4,0,8,10,0,0,3,11,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step142255 : Forces 13 101 11 [1,4,0,8,10,0,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step220190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220191⟩, True.intro⟩, True.intro⟩, step220192⟩, step220193⟩, True.intro⟩, step220194⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220195 : Forces 13 101 12 [1,4,0,8,0,10,0,3,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step220196 : Forces 13 101 12 [1,4,11,8,0,10,0,3,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step313379 : Forces 13 101 13 [1,4,0,8,11,10,0,3,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step421964 : Forces 13 101 15 [1,4,12,8,11,10,0,3,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step421965 : Forces 13 101 15 [1,4,12,8,11,10,14,3,0,6,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step421966 : Forces 13 101 15 [1,4,12,8,11,10,0,3,14,6,7,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step384055 : Forces 13 101 14 [1,4,12,8,11,10,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step421964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421965⟩, True.intro⟩, step421966⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313380 : Forces 13 101 13 [1,4,12,8,11,10,0,3,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step384055
  decide +kernel

theorem step313381 : Forces 13 101 13 [1,4,0,8,11,10,12,3,0,6,7,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step313382 : Forces 13 101 13 [1,4,0,8,11,10,0,3,12,6,7,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step220197 : Forces 13 101 12 [1,4,0,8,11,10,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step313379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313380⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313381⟩, True.intro⟩, step313382⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313383 : Forces 13 101 13 [1,4,0,8,0,10,11,3,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step313384 : Forces 13 101 13 [1,4,12,8,0,10,11,3,0,6,7,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step447588 : Forces 13 101 17 [1,4,0,8,12,10,11,3,0,6,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447589 : Forces 13 101 17 [1,4,16,8,12,10,11,3,0,6,7,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step447590 : Forces 13 101 17 [1,4,0,8,12,10,11,3,16,6,7,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step440132 : Forces 13 101 16 [1,4,0,8,12,10,11,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step447588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447590⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421967 : Forces 13 101 15 [1,4,0,8,12,10,11,3,0,6,7,2] [] Required := by
  refine advance 9 12 ?_ step440132
  decide +kernel

theorem step384056 : Forces 13 101 14 [1,4,0,8,12,10,11,3,0,6,7,2] [] Required := by
  refine advance 6 8 ?_ step421967
  decide +kernel

theorem step313385 : Forces 13 101 13 [1,4,0,8,12,10,11,3,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step384056
  decide +kernel

theorem step313386 : Forces 13 101 13 [1,4,0,8,0,10,11,3,12,6,7,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step220198 : Forces 13 101 12 [1,4,0,8,0,10,11,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step313383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313384⟩, True.intro⟩, step313385⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313386⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220199 : Forces 13 101 12 [1,4,0,8,0,10,0,3,11,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step142256 : Forces 13 101 11 [1,4,0,8,0,10,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step220195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220196⟩, True.intro⟩, step220197⟩, True.intro⟩, step220198⟩, True.intro⟩, step220199⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142257 : Forces 13 101 11 [1,4,0,8,0,0,10,3,0,6,7,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step142258 : Forces 13 101 11 [1,4,0,8,0,0,0,3,10,6,7,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step81551 : Forces 13 101 10 [1,4,0,8,0,0,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step142253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142254⟩, True.intro⟩, step142255⟩, step142256⟩, step142257⟩, True.intro⟩, step142258⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38941 : Forces 13 101 9 [1,4,0,8,0,0,0,3,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step81551
  decide +kernel

theorem step142259 : Forces 13 101 11 [1,4,0,0,8,0,0,3,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step142260 : Forces 13 101 11 [1,4,10,0,8,0,0,3,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step220200 : Forces 13 101 12 [1,4,0,10,8,0,0,3,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step220201 : Forces 13 101 12 [1,4,11,10,8,0,0,3,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step313387 : Forces 13 101 13 [1,4,0,10,8,11,0,3,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step421968 : Forces 13 101 15 [1,4,12,10,8,11,0,3,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step421969 : Forces 13 101 15 [1,4,12,10,8,11,14,3,0,6,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step421970 : Forces 13 101 15 [1,4,12,10,8,11,0,3,14,6,7,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step384057 : Forces 13 101 14 [1,4,12,10,8,11,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step421968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421969⟩, True.intro⟩, step421970⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313388 : Forces 13 101 13 [1,4,12,10,8,11,0,3,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step384057
  decide +kernel

theorem step313389 : Forces 13 101 13 [1,4,0,10,8,11,12,3,0,6,7,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step313390 : Forces 13 101 13 [1,4,0,10,8,11,0,3,12,6,7,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step220202 : Forces 13 101 12 [1,4,0,10,8,11,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step313387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313388⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313389⟩, True.intro⟩, step313390⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313391 : Forces 13 101 13 [1,4,0,10,8,0,11,3,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step313392 : Forces 13 101 13 [1,4,12,10,8,0,11,3,0,6,7,2] [] Required := by
  refine priced 1 [(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step447591 : Forces 13 101 17 [1,4,0,10,8,12,11,3,0,6,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447592 : Forces 13 101 17 [1,4,16,10,8,12,11,3,0,6,7,2] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step447593 : Forces 13 101 17 [1,4,0,10,8,12,11,3,16,6,7,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step440133 : Forces 13 101 16 [1,4,0,10,8,12,11,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step447591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447592⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421971 : Forces 13 101 15 [1,4,0,10,8,12,11,3,0,6,7,2] [] Required := by
  refine advance 9 12 ?_ step440133
  decide +kernel

theorem step384058 : Forces 13 101 14 [1,4,0,10,8,12,11,3,0,6,7,2] [] Required := by
  refine advance 6 8 ?_ step421971
  decide +kernel

theorem step313393 : Forces 13 101 13 [1,4,0,10,8,12,11,3,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step384058
  decide +kernel

theorem step313394 : Forces 13 101 13 [1,4,0,10,8,0,11,3,12,6,7,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step220203 : Forces 13 101 12 [1,4,0,10,8,0,11,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step313391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313392⟩, True.intro⟩, True.intro⟩, step313393⟩, True.intro⟩, True.intro⟩, step313394⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220204 : Forces 13 101 12 [1,4,0,10,8,0,0,3,11,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step142261 : Forces 13 101 11 [1,4,0,10,8,0,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step220200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220201⟩, True.intro⟩, True.intro⟩, step220202⟩, step220203⟩, True.intro⟩, step220204⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220205 : Forces 13 101 12 [1,4,0,0,8,10,0,3,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step220206 : Forces 13 101 12 [1,4,11,0,8,10,0,3,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step313395 : Forces 13 101 13 [1,4,0,11,8,10,0,3,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step421972 : Forces 13 101 15 [1,4,12,11,8,10,0,3,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step421973 : Forces 13 101 15 [1,4,12,11,8,10,14,3,0,6,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step421974 : Forces 13 101 15 [1,4,12,11,8,10,0,3,14,6,7,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step384059 : Forces 13 101 14 [1,4,12,11,8,10,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step421972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421973⟩, True.intro⟩, step421974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313396 : Forces 13 101 13 [1,4,12,11,8,10,0,3,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step384059
  decide +kernel

theorem step313397 : Forces 13 101 13 [1,4,0,11,8,10,12,3,0,6,7,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step313398 : Forces 13 101 13 [1,4,0,11,8,10,0,3,12,6,7,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step220207 : Forces 13 101 12 [1,4,0,11,8,10,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step313395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313396⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313397⟩, True.intro⟩, step313398⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313399 : Forces 13 101 13 [1,4,0,0,8,10,11,3,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step313400 : Forces 13 101 13 [1,4,12,0,8,10,11,3,0,6,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x4c94a02908),(1667,p 0x4c94a02108)] ?_
  decide +kernel

theorem step447594 : Forces 13 101 17 [1,4,0,12,8,10,11,3,0,6,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447595 : Forces 13 101 17 [1,4,16,12,8,10,11,3,0,6,7,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step447596 : Forces 13 101 17 [1,4,0,12,8,10,11,3,16,6,7,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step440134 : Forces 13 101 16 [1,4,0,12,8,10,11,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step447594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447595⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447596⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421975 : Forces 13 101 15 [1,4,0,12,8,10,11,3,0,6,7,2] [] Required := by
  refine advance 9 12 ?_ step440134
  decide +kernel

theorem step384060 : Forces 13 101 14 [1,4,0,12,8,10,11,3,0,6,7,2] [] Required := by
  refine advance 6 8 ?_ step421975
  decide +kernel

theorem step313401 : Forces 13 101 13 [1,4,0,12,8,10,11,3,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step384060
  decide +kernel

theorem step313402 : Forces 13 101 13 [1,4,0,0,8,10,11,3,12,6,7,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step220208 : Forces 13 101 12 [1,4,0,0,8,10,11,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step313399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313400⟩, step313401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313402⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220209 : Forces 13 101 12 [1,4,0,0,8,10,0,3,11,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step142262 : Forces 13 101 11 [1,4,0,0,8,10,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step220205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220206⟩, step220207⟩, True.intro⟩, True.intro⟩, step220208⟩, True.intro⟩, step220209⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142263 : Forces 13 101 11 [1,4,0,0,8,0,10,3,0,6,7,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step142264 : Forces 13 101 11 [1,4,0,0,8,0,0,3,10,6,7,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step81552 : Forces 13 101 10 [1,4,0,0,8,0,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step142259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142260⟩, step142261⟩, True.intro⟩, step142262⟩, step142263⟩, True.intro⟩, step142264⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38942 : Forces 13 101 9 [1,4,0,0,8,0,0,3,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step81552
  decide +kernel

theorem step142265 : Forces 13 101 11 [1,4,0,0,0,8,0,3,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step142266 : Forces 13 101 11 [1,4,10,0,0,8,0,3,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step220210 : Forces 13 101 12 [1,4,0,10,0,8,0,3,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step220211 : Forces 13 101 12 [1,4,11,10,0,8,0,3,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step313403 : Forces 13 101 13 [1,4,0,10,11,8,0,3,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step421976 : Forces 13 101 15 [1,4,12,10,11,8,0,3,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step421977 : Forces 13 101 15 [1,4,12,10,11,8,14,3,0,6,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step421978 : Forces 13 101 15 [1,4,12,10,11,8,0,3,14,6,7,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step384061 : Forces 13 101 14 [1,4,12,10,11,8,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step421976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421977⟩, True.intro⟩, step421978⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313404 : Forces 13 101 13 [1,4,12,10,11,8,0,3,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step384061
  decide +kernel

theorem step313405 : Forces 13 101 13 [1,4,0,10,11,8,12,3,0,6,7,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step313406 : Forces 13 101 13 [1,4,0,10,11,8,0,3,12,6,7,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step220212 : Forces 13 101 12 [1,4,0,10,11,8,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step313403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313404⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313405⟩, True.intro⟩, step313406⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313407 : Forces 13 101 13 [1,4,0,10,0,8,11,3,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step313408 : Forces 13 101 13 [1,4,12,10,0,8,11,3,0,6,7,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step313409 : Forces 13 101 13 [1,4,0,10,12,8,11,3,0,6,7,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step313410 : Forces 13 101 13 [1,4,0,10,0,8,11,3,12,6,7,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step220213 : Forces 13 101 12 [1,4,0,10,0,8,11,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step313407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313408⟩, True.intro⟩, step313409⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313410⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220214 : Forces 13 101 12 [1,4,0,10,0,8,0,3,11,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step142267 : Forces 13 101 11 [1,4,0,10,0,8,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step220210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220211⟩, True.intro⟩, step220212⟩, True.intro⟩, step220213⟩, True.intro⟩, step220214⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220215 : Forces 13 101 12 [1,4,0,0,10,8,0,3,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step220216 : Forces 13 101 12 [1,4,11,0,10,8,0,3,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step313411 : Forces 13 101 13 [1,4,0,11,10,8,0,3,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step421979 : Forces 13 101 15 [1,4,12,11,10,8,0,3,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step421980 : Forces 13 101 15 [1,4,12,11,10,8,14,3,0,6,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step421981 : Forces 13 101 15 [1,4,12,11,10,8,0,3,14,6,7,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step384062 : Forces 13 101 14 [1,4,12,11,10,8,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step421979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421980⟩, True.intro⟩, step421981⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313412 : Forces 13 101 13 [1,4,12,11,10,8,0,3,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step384062
  decide +kernel

theorem step313413 : Forces 13 101 13 [1,4,0,11,10,8,12,3,0,6,7,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step313414 : Forces 13 101 13 [1,4,0,11,10,8,0,3,12,6,7,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step220217 : Forces 13 101 12 [1,4,0,11,10,8,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step313411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313412⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313413⟩, True.intro⟩, step313414⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313415 : Forces 13 101 13 [1,4,0,0,10,8,11,3,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step313416 : Forces 13 101 13 [1,4,12,0,10,8,11,3,0,6,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x4c94a02908),(1667,p 0x4c94a02108)] ?_
  decide +kernel

theorem step313417 : Forces 13 101 13 [1,4,0,12,10,8,11,3,0,6,7,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step313418 : Forces 13 101 13 [1,4,0,0,10,8,11,3,12,6,7,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step220218 : Forces 13 101 12 [1,4,0,0,10,8,11,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step313415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313416⟩, step313417⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313418⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220219 : Forces 13 101 12 [1,4,0,0,10,8,0,3,11,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step142268 : Forces 13 101 11 [1,4,0,0,10,8,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step220215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220216⟩, step220217⟩, True.intro⟩, True.intro⟩, step220218⟩, True.intro⟩, step220219⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142269 : Forces 13 101 11 [1,4,0,0,0,8,10,3,0,6,7,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step142270 : Forces 13 101 11 [1,4,0,0,0,8,0,3,10,6,7,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step81553 : Forces 13 101 10 [1,4,0,0,0,8,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step142265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142266⟩, step142267⟩, step142268⟩, True.intro⟩, step142269⟩, True.intro⟩, step142270⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38943 : Forces 13 101 9 [1,4,0,0,0,8,0,3,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step81553
  decide +kernel

theorem step142271 : Forces 13 101 11 [1,4,0,0,0,0,8,3,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step142272 : Forces 13 101 11 [1,4,10,0,0,0,8,3,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step313419 : Forces 13 101 13 [1,4,0,10,0,0,8,3,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step313420 : Forces 13 101 13 [1,4,12,10,0,0,8,3,0,6,7,2] [] Required := by
  refine priced 2 [(1,p 0x1325281a294a),(1,p 0x1a294a)] ?_
  decide +kernel

theorem step421982 : Forces 13 101 15 [1,4,0,10,12,0,8,3,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step447597 : Forces 13 101 17 [1,4,14,10,12,0,8,3,0,6,7,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step447598 : Forces 13 101 17 [1,4,14,10,12,16,8,3,0,6,7,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step447599 : Forces 13 101 17 [1,4,14,10,12,0,8,3,16,6,7,2] [] Required := by
  refine collision 0 4 8 11 29 ?_
  decide +kernel

theorem step440135 : Forces 13 101 16 [1,4,14,10,12,0,8,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step447597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447598⟩, True.intro⟩, True.intro⟩, step447599⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421983 : Forces 13 101 15 [1,4,14,10,12,0,8,3,0,6,7,2] [] Required := by
  refine advance 9 12 ?_ step440135
  decide +kernel

theorem step421984 : Forces 13 101 15 [1,4,0,10,12,14,8,3,0,6,7,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step421985 : Forces 13 101 15 [1,4,0,10,12,0,8,3,14,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step384063 : Forces 13 101 14 [1,4,0,10,12,0,8,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step421982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421983⟩, True.intro⟩, True.intro⟩, step421984⟩, True.intro⟩, True.intro⟩, step421985⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313421 : Forces 13 101 13 [1,4,0,10,12,0,8,3,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step384063
  decide +kernel

theorem step421986 : Forces 13 101 15 [1,4,0,10,0,12,8,3,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step421987 : Forces 13 101 15 [1,4,14,10,0,12,8,3,0,6,7,2] [] Required := by
  refine priced 2 [(1,p 0x4c94a0294a),(1,p 0x294a)] ?_
  decide +kernel

theorem step447600 : Forces 13 101 17 [1,4,0,10,14,12,8,3,0,6,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447601 : Forces 13 101 17 [1,4,16,10,14,12,8,3,0,6,7,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step447602 : Forces 13 101 17 [1,4,0,10,14,12,8,3,16,6,7,2] [] Required := by
  refine collision 4 7 7 12 34 ?_
  decide +kernel

theorem step440136 : Forces 13 101 16 [1,4,0,10,14,12,8,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step447600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447601⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447602⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421988 : Forces 13 101 15 [1,4,0,10,14,12,8,3,0,6,7,2] [] Required := by
  refine advance 9 12 ?_ step440136
  decide +kernel

theorem step421989 : Forces 13 101 15 [1,4,0,10,0,12,8,3,14,6,7,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step384064 : Forces 13 101 14 [1,4,0,10,0,12,8,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step421986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421987⟩, True.intro⟩, step421988⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421989⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313422 : Forces 13 101 13 [1,4,0,10,0,12,8,3,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step384064
  decide +kernel

theorem step313423 : Forces 13 101 13 [1,4,0,10,0,0,8,3,12,6,7,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step220220 : Forces 13 101 12 [1,4,0,10,0,0,8,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step313419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313420⟩, True.intro⟩, step313421⟩, step313422⟩, True.intro⟩, True.intro⟩, step313423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142273 : Forces 13 101 11 [1,4,0,10,0,0,8,3,0,6,7,2] [] Required := by
  refine advance 6 8 ?_ step220220
  decide +kernel

theorem step313424 : Forces 13 101 13 [1,4,0,0,10,0,8,3,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step313425 : Forces 13 101 13 [1,4,12,0,10,0,8,3,0,6,7,2] [] Required := by
  refine priced 1 [(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step421990 : Forces 13 101 15 [1,4,0,12,10,0,8,3,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step447603 : Forces 13 101 17 [1,4,14,12,10,0,8,3,0,6,7,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step447604 : Forces 13 101 17 [1,4,14,12,10,16,8,3,0,6,7,2] [] Required := by
  refine collision 2 4 4 6 26 ?_
  decide +kernel

theorem step447605 : Forces 13 101 17 [1,4,14,12,10,0,8,3,16,6,7,2] [] Required := by
  refine collision 0 4 8 12 31 ?_
  decide +kernel

theorem step440137 : Forces 13 101 16 [1,4,14,12,10,0,8,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step447603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447604⟩, True.intro⟩, True.intro⟩, step447605⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421991 : Forces 13 101 15 [1,4,14,12,10,0,8,3,0,6,7,2] [] Required := by
  refine advance 9 12 ?_ step440137
  decide +kernel

theorem step421992 : Forces 13 101 15 [1,4,0,12,10,14,8,3,0,6,7,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step421993 : Forces 13 101 15 [1,4,0,12,10,0,8,3,14,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step384065 : Forces 13 101 14 [1,4,0,12,10,0,8,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step421990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421991⟩, True.intro⟩, True.intro⟩, step421992⟩, True.intro⟩, True.intro⟩, step421993⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313426 : Forces 13 101 13 [1,4,0,12,10,0,8,3,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step384065
  decide +kernel

theorem step421994 : Forces 13 101 15 [1,4,0,0,10,12,8,3,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step421995 : Forces 13 101 15 [1,4,14,0,10,12,8,3,0,6,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x5494a02108),(6667,p 0x2108)] ?_
  decide +kernel

theorem step447606 : Forces 13 101 17 [1,4,0,14,10,12,8,3,0,6,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447607 : Forces 13 101 17 [1,4,16,14,10,12,8,3,0,6,7,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step447608 : Forces 13 101 17 [1,4,0,14,10,12,8,3,16,6,7,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step440138 : Forces 13 101 16 [1,4,0,14,10,12,8,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step447606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447607⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447608⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421996 : Forces 13 101 15 [1,4,0,14,10,12,8,3,0,6,7,2] [] Required := by
  refine advance 9 12 ?_ step440138
  decide +kernel

theorem step421997 : Forces 13 101 15 [1,4,0,0,10,12,8,3,14,6,7,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step384066 : Forces 13 101 14 [1,4,0,0,10,12,8,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step421994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421995⟩, step421996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421997⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313427 : Forces 13 101 13 [1,4,0,0,10,12,8,3,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step384066
  decide +kernel

theorem step313428 : Forces 13 101 13 [1,4,0,0,10,0,8,3,12,6,7,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step220221 : Forces 13 101 12 [1,4,0,0,10,0,8,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step313424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313425⟩, step313426⟩, True.intro⟩, step313427⟩, True.intro⟩, True.intro⟩, step313428⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142274 : Forces 13 101 11 [1,4,0,0,10,0,8,3,0,6,7,2] [] Required := by
  refine advance 6 8 ?_ step220221
  decide +kernel

theorem step142275 : Forces 13 101 11 [1,4,0,0,0,10,8,3,0,6,7,2] [] Required := by
  refine priced 10000 [(909,p 0xc98940a49c4a4c44d24418820c2),(4546,p 0x59218c6)] ?_
  decide +kernel

theorem step142276 : Forces 13 101 11 [1,4,0,0,0,0,8,3,10,6,7,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step81554 : Forces 13 101 10 [1,4,0,0,0,0,8,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step142271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142272⟩, step142273⟩, step142274⟩, step142275⟩, True.intro⟩, True.intro⟩, step142276⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38944 : Forces 13 101 9 [1,4,0,0,0,0,8,3,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step81554
  decide +kernel

theorem step38945 : Forces 13 101 9 [1,4,0,0,0,0,0,3,8,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x4d344f2c518828c2),(1,p 0x4d13cd24418820c2),(1,p 0x44f34b1c318818c2)] ?_
  decide +kernel

theorem step17457 : Forces 13 101 8 [1,4,0,0,0,0,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step38939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38940⟩, step38941⟩, step38942⟩, step38943⟩, step38944⟩, True.intro⟩, step38945⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17458 : Forces 13 101 8 [1,4,0,0,0,0,0,3,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0xcb262504d344f2c518828c2),(1,p 0xcb24a504d13cd24418820c2),(1,p 0xca64a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step81555 : Forces 13 101 10 [1,4,7,0,0,0,0,3,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x6593128269a278a41852082902),(1,p 0x65925282689e68841842082102),(1,p 0x65325282279a2908)] ?_
  decide +kernel

theorem step81556 : Forces 13 101 10 [1,4,7,9,0,0,0,3,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step142277 : Forces 13 101 11 [1,4,7,0,9,0,0,3,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step142278 : Forces 13 101 11 [1,4,7,10,9,0,0,3,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step384067 : Forces 13 101 14 [1,4,7,0,9,10,0,3,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step421998 : Forces 13 101 15 [1,4,7,13,9,10,0,3,0,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step421999 : Forces 13 101 15 [1,4,7,13,9,10,14,3,0,0,6,2] [] Required := by
  refine collision 1 4 5 7 24 ?_
  decide +kernel

theorem step440139 : Forces 13 101 16 [1,4,7,13,9,10,0,3,14,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step440140 : Forces 13 101 16 [1,4,7,13,9,10,15,3,14,0,6,2] [] Required := by
  refine collision 3 6 6 9 32 ?_
  decide +kernel

theorem step440141 : Forces 13 101 16 [1,4,7,13,9,10,0,3,14,15,6,2] [] Required := by
  refine collision 2 5 8 10 29 ?_
  decide +kernel

theorem step422000 : Forces 13 101 15 [1,4,7,13,9,10,0,3,14,0,6,2] [] Required := by
  refine splitGap ?_ step440139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440140⟩, True.intro⟩, True.intro⟩, step440141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422001 : Forces 13 101 15 [1,4,7,13,9,10,0,3,0,14,6,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step384068 : Forces 13 101 14 [1,4,7,13,9,10,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step421998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421999⟩, True.intro⟩, step422000⟩, step422001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384069 : Forces 13 101 14 [1,4,7,0,9,10,13,3,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step384070 : Forces 13 101 14 [1,4,7,0,9,10,0,3,13,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step384071 : Forces 13 101 14 [1,4,7,0,9,10,0,3,0,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step313429 : Forces 13 101 13 [1,4,7,0,9,10,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step384067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384068⟩, True.intro⟩, True.intro⟩, step384069⟩, True.intro⟩, step384070⟩, step384071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220222 : Forces 13 101 12 [1,4,7,0,9,10,0,3,0,0,6,2] [] Required := by
  refine advance 0 3 ?_ step313429
  decide +kernel

theorem step142279 : Forces 13 101 11 [1,4,7,0,9,10,0,3,0,0,6,2] [] Required := by
  refine advance 1 3 ?_ step220222
  decide +kernel

theorem step142280 : Forces 13 101 11 [1,4,7,0,9,0,10,3,0,0,6,2] [] Required := by
  refine priced 2 [(1,p 0x2a99294063182108),(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step142281 : Forces 13 101 11 [1,4,7,0,9,0,0,3,10,0,6,2] [] Required := by
  refine priced 9998 [(833,p 0x19314918a4134c831468c41852082902),(834,p 0x14a51118c6122106),(1666,p 0x294a1e318c)] ?_
  decide +kernel

theorem step142282 : Forces 13 101 11 [1,4,7,0,9,0,0,3,0,10,6,2] [] Required := by
  refine priced 2 [(1,p 0x264a5044d18c5122106)] ?_
  decide +kernel

theorem step81557 : Forces 13 101 10 [1,4,7,0,9,0,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step142277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142278⟩, True.intro⟩, step142279⟩, step142280⟩, True.intro⟩, step142281⟩, step142282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142283 : Forces 13 101 11 [1,4,7,0,0,9,0,3,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step142284 : Forces 13 101 11 [1,4,7,10,0,9,0,3,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step384072 : Forces 13 101 14 [1,4,7,0,10,9,0,3,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step422002 : Forces 13 101 15 [1,4,7,13,10,9,0,3,0,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step422003 : Forces 13 101 15 [1,4,7,13,10,9,14,3,0,0,6,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step440142 : Forces 13 101 16 [1,4,7,13,10,9,0,3,14,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step440143 : Forces 13 101 16 [1,4,7,13,10,9,15,3,14,0,6,2] [] Required := by
  refine collision 3 6 6 9 32 ?_
  decide +kernel

theorem step440144 : Forces 13 101 16 [1,4,7,13,10,9,0,3,14,15,6,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step422004 : Forces 13 101 15 [1,4,7,13,10,9,0,3,14,0,6,2] [] Required := by
  refine splitGap ?_ step440142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440143⟩, True.intro⟩, True.intro⟩, step440144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422005 : Forces 13 101 15 [1,4,7,13,10,9,0,3,0,14,6,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step384073 : Forces 13 101 14 [1,4,7,13,10,9,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step422002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422003⟩, True.intro⟩, step422004⟩, step422005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384074 : Forces 13 101 14 [1,4,7,0,10,9,13,3,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step384075 : Forces 13 101 14 [1,4,7,0,10,9,0,3,13,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step384076 : Forces 13 101 14 [1,4,7,0,10,9,0,3,0,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step313430 : Forces 13 101 13 [1,4,7,0,10,9,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step384072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384073⟩, True.intro⟩, True.intro⟩, step384074⟩, True.intro⟩, step384075⟩, step384076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220223 : Forces 13 101 12 [1,4,7,0,10,9,0,3,0,0,6,2] [] Required := by
  refine advance 0 3 ?_ step313430
  decide +kernel

theorem step142285 : Forces 13 101 11 [1,4,7,0,10,9,0,3,0,0,6,2] [] Required := by
  refine advance 1 3 ?_ step220223
  decide +kernel

theorem step142286 : Forces 13 101 11 [1,4,7,0,0,9,10,3,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x152529162108)] ?_
  decide +kernel

theorem step142287 : Forces 13 101 11 [1,4,7,0,0,9,0,3,10,0,6,2] [] Required := by
  refine priced 10000 [(909,p 0x19314918a41320e61a58a41842082102),(455,p 0x529420e7162108),(1363,p 0x52941ce7162108),(2728,p 0x1ce7162108),(454,p 0x739c294a),(1364,p 0x294a)] ?_
  decide +kernel

theorem step142288 : Forces 13 101 11 [1,4,7,0,0,9,0,3,0,10,6,2] [] Required := by
  refine priced 2 [(1,p 0x264a5020e7162108),(1,p 0x162108)] ?_
  decide +kernel

theorem step81558 : Forces 13 101 10 [1,4,7,0,0,9,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step142283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142284⟩, step142285⟩, True.intro⟩, step142286⟩, True.intro⟩, step142287⟩, step142288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81559 : Forces 13 101 10 [1,4,7,0,0,0,9,3,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step81560 : Forces 13 101 10 [1,4,7,0,0,0,0,3,9,0,6,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step81561 : Forces 13 101 10 [1,4,7,0,0,0,0,3,0,9,6,2] [] Required := by
  refine priced 9998 [(333,p 0x1931282689e68a41852082902),(1000,p 0x1525282289a58841842082102),(2000,p 0x1325282269a2108)] ?_
  decide +kernel

theorem step38946 : Forces 13 101 9 [1,4,7,0,0,0,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step81555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81556⟩, step81557⟩, step81558⟩, step81559⟩, True.intro⟩, step81560⟩, step81561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17459 : Forces 13 101 8 [1,4,7,0,0,0,0,3,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step38946
  decide +kernel

theorem step81562 : Forces 13 101 10 [1,4,0,7,0,0,0,3,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step81563 : Forces 13 101 10 [1,4,9,7,0,0,0,3,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x65325282279a2948)] ?_
  decide +kernel

end Pure13L101
