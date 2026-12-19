import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step47687 : Forces 13 101 9 [4,1,0,0,0,0,0,3,0,6,7,2] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step47688 : Forces 13 101 9 [4,1,8,0,0,0,0,3,0,6,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step163530 : Forces 13 101 11 [4,1,0,8,0,0,0,3,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step163531 : Forces 13 101 11 [4,1,10,8,0,0,0,3,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step250495 : Forces 13 101 12 [4,1,0,8,10,0,0,3,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step250496 : Forces 13 101 12 [4,1,11,8,10,0,0,3,0,6,7,2] [] Required := by
  refine priced 16 [(1,p 0xc9894113c63143188),(4,p 0x4c94a089e318a)] ?_
  decide +kernel

theorem step347370 : Forces 13 101 13 [4,1,0,8,10,11,0,3,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step347371 : Forces 13 101 13 [4,1,12,8,10,11,0,3,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step347372 : Forces 13 101 13 [4,1,0,8,10,11,12,3,0,6,7,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step347373 : Forces 13 101 13 [4,1,0,8,10,11,0,3,12,6,7,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step250497 : Forces 13 101 12 [4,1,0,8,10,11,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step347370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347371⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347372⟩, True.intro⟩, step347373⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347374 : Forces 13 101 13 [4,1,0,8,10,0,11,3,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step347375 : Forces 13 101 13 [4,1,12,8,10,0,11,3,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step449138 : Forces 13 101 17 [4,1,0,8,10,12,11,3,0,6,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450991 : Forces 13 101 20 [4,1,16,8,10,12,11,3,0,6,7,2] [19] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step450992 : Forces 13 101 20 [4,1,16,8,10,12,11,3,19,6,7,2] [] Required := by
  refine collision 2 5 8 12 34 ?_
  decide +kernel

theorem step450880 : Forces 13 101 19 [4,1,16,8,10,12,11,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step450991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450992⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step450496 : Forces 13 101 18 [4,1,16,8,10,12,11,3,0,6,7,2] [] Required := by
  refine advance 3 5 ?_ step450880
  decide +kernel

theorem step449139 : Forces 13 101 17 [4,1,16,8,10,12,11,3,0,6,7,2] [] Required := by
  refine advance 1 3 ?_ step450496
  decide +kernel

theorem step449140 : Forces 13 101 17 [4,1,0,8,10,12,11,3,16,6,7,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step444319 : Forces 13 101 16 [4,1,0,8,10,12,11,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step449138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449139⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449140⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431664 : Forces 13 101 15 [4,1,0,8,10,12,11,3,0,6,7,2] [] Required := by
  refine advance 9 12 ?_ step444319
  decide +kernel

theorem step403010 : Forces 13 101 14 [4,1,0,8,10,12,11,3,0,6,7,2] [] Required := by
  refine advance 6 8 ?_ step431664
  decide +kernel

theorem step347376 : Forces 13 101 13 [4,1,0,8,10,12,11,3,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step403010
  decide +kernel

theorem step347377 : Forces 13 101 13 [4,1,0,8,10,0,11,3,12,6,7,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step250498 : Forces 13 101 12 [4,1,0,8,10,0,11,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step347374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347375⟩, True.intro⟩, True.intro⟩, step347376⟩, True.intro⟩, True.intro⟩, step347377⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250499 : Forces 13 101 12 [4,1,0,8,10,0,0,3,11,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step163532 : Forces 13 101 11 [4,1,0,8,10,0,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step250495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250496⟩, True.intro⟩, True.intro⟩, step250497⟩, step250498⟩, True.intro⟩, step250499⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250500 : Forces 13 101 12 [4,1,0,8,0,10,0,3,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step250501 : Forces 13 101 12 [4,1,11,8,0,10,0,3,0,6,7,2] [] Required := by
  refine priced 25 [(1,p 0xc94941120e61a3148),(1,p 0xc9494111ce61a3148),(1,p 0xa9294111ce61a2948),(4,p 0x99294111ce61a2948),(1,p 0x264a50447398314a)] ?_
  decide +kernel

theorem step347378 : Forces 13 101 13 [4,1,0,8,11,10,0,3,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step347379 : Forces 13 101 13 [4,1,12,8,11,10,0,3,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step347380 : Forces 13 101 13 [4,1,0,8,11,10,12,3,0,6,7,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step347381 : Forces 13 101 13 [4,1,0,8,11,10,0,3,12,6,7,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step250502 : Forces 13 101 12 [4,1,0,8,11,10,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step347378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347379⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347380⟩, True.intro⟩, step347381⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347382 : Forces 13 101 13 [4,1,0,8,0,10,11,3,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step347383 : Forces 13 101 13 [4,1,12,8,0,10,11,3,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step449141 : Forces 13 101 17 [4,1,0,8,12,10,11,3,0,6,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449142 : Forces 13 101 17 [4,1,16,8,12,10,11,3,0,6,7,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step449143 : Forces 13 101 17 [4,1,0,8,12,10,11,3,16,6,7,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step444320 : Forces 13 101 16 [4,1,0,8,12,10,11,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step449141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449142⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449143⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431665 : Forces 13 101 15 [4,1,0,8,12,10,11,3,0,6,7,2] [] Required := by
  refine advance 9 12 ?_ step444320
  decide +kernel

theorem step403011 : Forces 13 101 14 [4,1,0,8,12,10,11,3,0,6,7,2] [] Required := by
  refine advance 6 8 ?_ step431665
  decide +kernel

theorem step347384 : Forces 13 101 13 [4,1,0,8,12,10,11,3,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step403011
  decide +kernel

theorem step347385 : Forces 13 101 13 [4,1,0,8,0,10,11,3,12,6,7,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step250503 : Forces 13 101 12 [4,1,0,8,0,10,11,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step347382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347383⟩, True.intro⟩, step347384⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347385⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250504 : Forces 13 101 12 [4,1,0,8,0,10,0,3,11,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step163533 : Forces 13 101 11 [4,1,0,8,0,10,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step250500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250501⟩, True.intro⟩, step250502⟩, True.intro⟩, step250503⟩, True.intro⟩, step250504⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163534 : Forces 13 101 11 [4,1,0,8,0,0,10,3,0,6,7,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step163535 : Forces 13 101 11 [4,1,0,8,0,0,0,3,10,6,7,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step97649 : Forces 13 101 10 [4,1,0,8,0,0,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step163530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163531⟩, True.intro⟩, step163532⟩, step163533⟩, step163534⟩, True.intro⟩, step163535⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47689 : Forces 13 101 9 [4,1,0,8,0,0,0,3,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step97649
  decide +kernel

theorem step163536 : Forces 13 101 11 [4,1,0,0,8,0,0,3,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step163537 : Forces 13 101 11 [4,1,10,0,8,0,0,3,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step250505 : Forces 13 101 12 [4,1,0,10,8,0,0,3,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step250506 : Forces 13 101 12 [4,1,11,10,8,0,0,3,0,6,7,2] [] Required := by
  refine priced 16 [(1,p 0xc9894113c63143188),(4,p 0x4c94a089e318a)] ?_
  decide +kernel

theorem step347386 : Forces 13 101 13 [4,1,0,10,8,11,0,3,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step347387 : Forces 13 101 13 [4,1,12,10,8,11,0,3,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step347388 : Forces 13 101 13 [4,1,0,10,8,11,12,3,0,6,7,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step347389 : Forces 13 101 13 [4,1,0,10,8,11,0,3,12,6,7,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step250507 : Forces 13 101 12 [4,1,0,10,8,11,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step347386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347387⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347388⟩, True.intro⟩, step347389⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347390 : Forces 13 101 13 [4,1,0,10,8,0,11,3,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step347391 : Forces 13 101 13 [4,1,12,10,8,0,11,3,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step449144 : Forces 13 101 17 [4,1,0,10,8,12,11,3,0,6,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449145 : Forces 13 101 17 [4,1,16,10,8,12,11,3,0,6,7,2] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step449146 : Forces 13 101 17 [4,1,0,10,8,12,11,3,16,6,7,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step444321 : Forces 13 101 16 [4,1,0,10,8,12,11,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step449144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449145⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449146⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431666 : Forces 13 101 15 [4,1,0,10,8,12,11,3,0,6,7,2] [] Required := by
  refine advance 9 12 ?_ step444321
  decide +kernel

theorem step403012 : Forces 13 101 14 [4,1,0,10,8,12,11,3,0,6,7,2] [] Required := by
  refine advance 6 8 ?_ step431666
  decide +kernel

theorem step347392 : Forces 13 101 13 [4,1,0,10,8,12,11,3,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step403012
  decide +kernel

theorem step347393 : Forces 13 101 13 [4,1,0,10,8,0,11,3,12,6,7,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step250508 : Forces 13 101 12 [4,1,0,10,8,0,11,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step347390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347391⟩, True.intro⟩, True.intro⟩, step347392⟩, True.intro⟩, True.intro⟩, step347393⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250509 : Forces 13 101 12 [4,1,0,10,8,0,0,3,11,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step163538 : Forces 13 101 11 [4,1,0,10,8,0,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step250505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250506⟩, True.intro⟩, True.intro⟩, step250507⟩, step250508⟩, True.intro⟩, step250509⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250510 : Forces 13 101 12 [4,1,0,0,8,10,0,3,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step250511 : Forces 13 101 12 [4,1,11,0,8,10,0,3,0,6,7,2] [] Required := by
  refine priced 9998 [(714,p 0x64c4a0a90730839468c41862082902),(357,p 0xa92940839c2108),(1786,p 0x12948839c2108)] ?_
  decide +kernel

theorem step347394 : Forces 13 101 13 [4,1,0,11,8,10,0,3,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step347395 : Forces 13 101 13 [4,1,12,11,8,10,0,3,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step347396 : Forces 13 101 13 [4,1,0,11,8,10,12,3,0,6,7,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step347397 : Forces 13 101 13 [4,1,0,11,8,10,0,3,12,6,7,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step250512 : Forces 13 101 12 [4,1,0,11,8,10,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step347394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347395⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347396⟩, True.intro⟩, step347397⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347398 : Forces 13 101 13 [4,1,0,0,8,10,11,3,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step347399 : Forces 13 101 13 [4,1,12,0,8,10,11,3,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step449147 : Forces 13 101 17 [4,1,0,12,8,10,11,3,0,6,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449148 : Forces 13 101 17 [4,1,16,12,8,10,11,3,0,6,7,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step449149 : Forces 13 101 17 [4,1,0,12,8,10,11,3,16,6,7,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step444322 : Forces 13 101 16 [4,1,0,12,8,10,11,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step449147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449148⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449149⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431667 : Forces 13 101 15 [4,1,0,12,8,10,11,3,0,6,7,2] [] Required := by
  refine advance 9 12 ?_ step444322
  decide +kernel

theorem step403013 : Forces 13 101 14 [4,1,0,12,8,10,11,3,0,6,7,2] [] Required := by
  refine advance 6 8 ?_ step431667
  decide +kernel

theorem step347400 : Forces 13 101 13 [4,1,0,12,8,10,11,3,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step403013
  decide +kernel

theorem step347401 : Forces 13 101 13 [4,1,0,0,8,10,11,3,12,6,7,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step250513 : Forces 13 101 12 [4,1,0,0,8,10,11,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step347398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347399⟩, step347400⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347401⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250514 : Forces 13 101 12 [4,1,0,0,8,10,0,3,11,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step163539 : Forces 13 101 11 [4,1,0,0,8,10,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step250510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250511⟩, step250512⟩, True.intro⟩, True.intro⟩, step250513⟩, True.intro⟩, step250514⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163540 : Forces 13 101 11 [4,1,0,0,8,0,10,3,0,6,7,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step163541 : Forces 13 101 11 [4,1,0,0,8,0,0,3,10,6,7,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step97650 : Forces 13 101 10 [4,1,0,0,8,0,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step163536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163537⟩, step163538⟩, True.intro⟩, step163539⟩, step163540⟩, True.intro⟩, step163541⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47690 : Forces 13 101 9 [4,1,0,0,8,0,0,3,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step97650
  decide +kernel

theorem step163542 : Forces 13 101 11 [4,1,0,0,0,8,0,3,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step163543 : Forces 13 101 11 [4,1,10,0,0,8,0,3,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step250515 : Forces 13 101 12 [4,1,0,10,0,8,0,3,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step250516 : Forces 13 101 12 [4,1,11,10,0,8,0,3,0,6,7,2] [] Required := by
  refine priced 25 [(1,p 0xc94941120e61a3148),(1,p 0xc9494111ce61a3148),(1,p 0xa9294111ce61a2948),(4,p 0x99294111ce61a2948),(1,p 0x264a50447398314a)] ?_
  decide +kernel

theorem step347402 : Forces 13 101 13 [4,1,0,10,11,8,0,3,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step347403 : Forces 13 101 13 [4,1,12,10,11,8,0,3,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step347404 : Forces 13 101 13 [4,1,0,10,11,8,12,3,0,6,7,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step347405 : Forces 13 101 13 [4,1,0,10,11,8,0,3,12,6,7,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step250517 : Forces 13 101 12 [4,1,0,10,11,8,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step347402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347403⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347404⟩, True.intro⟩, step347405⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347406 : Forces 13 101 13 [4,1,0,10,0,8,11,3,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step347407 : Forces 13 101 13 [4,1,12,10,0,8,11,3,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step347408 : Forces 13 101 13 [4,1,0,10,12,8,11,3,0,6,7,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step347409 : Forces 13 101 13 [4,1,0,10,0,8,11,3,12,6,7,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step250518 : Forces 13 101 12 [4,1,0,10,0,8,11,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step347406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347407⟩, True.intro⟩, step347408⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347409⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250519 : Forces 13 101 12 [4,1,0,10,0,8,0,3,11,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step163544 : Forces 13 101 11 [4,1,0,10,0,8,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step250515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250516⟩, True.intro⟩, step250517⟩, True.intro⟩, step250518⟩, True.intro⟩, step250519⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250520 : Forces 13 101 12 [4,1,0,0,10,8,0,3,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step250521 : Forces 13 101 12 [4,1,11,0,10,8,0,3,0,6,7,2] [] Required := by
  refine priced 9998 [(714,p 0x64c4a0a90730839468c41862082902),(357,p 0xa92940839c2108),(1786,p 0x12948839c2108)] ?_
  decide +kernel

theorem step347410 : Forces 13 101 13 [4,1,0,11,10,8,0,3,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step347411 : Forces 13 101 13 [4,1,12,11,10,8,0,3,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step347412 : Forces 13 101 13 [4,1,0,11,10,8,12,3,0,6,7,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step347413 : Forces 13 101 13 [4,1,0,11,10,8,0,3,12,6,7,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step250522 : Forces 13 101 12 [4,1,0,11,10,8,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step347410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347411⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347412⟩, True.intro⟩, step347413⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250523 : Forces 13 101 12 [4,1,0,0,10,8,11,3,0,6,7,2] [] Required := by
  refine priced 3 [(1,p 0xa92940b1c318818c2)] ?_
  decide +kernel

theorem step250524 : Forces 13 101 12 [4,1,0,0,10,8,0,3,11,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step163545 : Forces 13 101 11 [4,1,0,0,10,8,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step250520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250521⟩, step250522⟩, True.intro⟩, True.intro⟩, step250523⟩, True.intro⟩, step250524⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163546 : Forces 13 101 11 [4,1,0,0,0,8,10,3,0,6,7,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step163547 : Forces 13 101 11 [4,1,0,0,0,8,0,3,10,6,7,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step97651 : Forces 13 101 10 [4,1,0,0,0,8,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step163542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163543⟩, step163544⟩, step163545⟩, True.intro⟩, step163546⟩, True.intro⟩, step163547⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47691 : Forces 13 101 9 [4,1,0,0,0,8,0,3,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step97651
  decide +kernel

theorem step47692 : Forces 13 101 9 [4,1,0,0,0,0,8,3,0,6,7,2] [] Required := by
  refine priced 9998 [(714,p 0x1931281893954512c518828c2),(1786,p 0x69648e18c4),(357,p 0x63182108)] ?_
  decide +kernel

theorem step47693 : Forces 13 101 9 [4,1,0,0,0,0,0,3,8,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x4d344f2c518828c2),(1,p 0x4d13cd24418820c2),(1,p 0x44f34b1c318818c2)] ?_
  decide +kernel

theorem step20800 : Forces 13 101 8 [4,1,0,0,0,0,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step47687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47688⟩, step47689⟩, step47690⟩, step47691⟩, step47692⟩, True.intro⟩, step47693⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20801 : Forces 13 101 8 [4,1,0,0,0,0,0,3,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0xcb262504d344f2c518828c2),(1,p 0xcb24a504d13cd24418820c2),(1,p 0xca64a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step20802 : Forces 13 101 8 [4,1,7,0,0,0,0,3,0,0,6,2] [] Required := by
  refine collision 1 3 10 12 8 ?_
  decide +kernel

end Pure13L101
