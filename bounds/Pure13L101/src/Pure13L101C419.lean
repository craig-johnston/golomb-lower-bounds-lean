import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step59838 : Forces 13 101 10 [1,5,0,0,0,0,0,2,0,8,3,4] [9] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step59839 : Forces 13 101 10 [1,5,9,0,0,0,0,2,0,8,3,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step112406 : Forces 13 101 11 [1,5,0,9,0,0,0,2,0,8,3,4] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step112407 : Forces 13 101 11 [1,5,10,9,0,0,0,2,0,8,3,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step267935 : Forces 13 101 13 [1,5,0,9,10,0,0,2,0,8,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step267936 : Forces 13 101 13 [1,5,12,9,10,0,0,2,0,8,3,4] [] Required := by
  refine priced 2 [(1,p 0x13252822318c)] ?_
  decide +kernel

theorem step357492 : Forces 13 101 14 [1,5,0,9,10,12,0,2,0,8,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step357493 : Forces 13 101 14 [1,5,13,9,10,12,0,2,0,8,3,4] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step357494 : Forces 13 101 14 [1,5,0,9,10,12,13,2,0,8,3,4] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step357495 : Forces 13 101 14 [1,5,0,9,10,12,0,2,13,8,3,4] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step267937 : Forces 13 101 13 [1,5,0,9,10,12,0,2,0,8,3,4] [] Required := by
  refine splitGap ?_ step357492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357493⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357494⟩, True.intro⟩, step357495⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357496 : Forces 13 101 14 [1,5,0,9,10,0,12,2,0,8,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step357497 : Forces 13 101 14 [1,5,13,9,10,0,12,2,0,8,3,4] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step445086 : Forces 13 101 17 [1,5,0,9,10,13,12,2,0,8,3,4] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445087 : Forces 13 101 17 [1,5,16,9,10,13,12,2,0,8,3,4] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step445088 : Forces 13 101 17 [1,5,0,9,10,13,12,2,16,8,3,4] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step433850 : Forces 13 101 16 [1,5,0,9,10,13,12,2,0,8,3,4] [] Required := by
  refine splitGap ?_ step445086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445087⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445088⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408142 : Forces 13 101 15 [1,5,0,9,10,13,12,2,0,8,3,4] [] Required := by
  refine advance 9 12 ?_ step433850
  decide +kernel

theorem step357498 : Forces 13 101 14 [1,5,0,9,10,13,12,2,0,8,3,4] [] Required := by
  refine advance 6 8 ?_ step408142
  decide +kernel

theorem step357499 : Forces 13 101 14 [1,5,0,9,10,0,12,2,13,8,3,4] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step267938 : Forces 13 101 13 [1,5,0,9,10,0,12,2,0,8,3,4] [] Required := by
  refine splitGap ?_ step357496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357497⟩, True.intro⟩, True.intro⟩, step357498⟩, True.intro⟩, True.intro⟩, step357499⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267939 : Forces 13 101 13 [1,5,0,9,10,0,0,2,12,8,3,4] [] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step180018 : Forces 13 101 12 [1,5,0,9,10,0,0,2,0,8,3,4] [] Required := by
  refine splitGap ?_ step267935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267936⟩, True.intro⟩, True.intro⟩, step267937⟩, step267938⟩, True.intro⟩, step267939⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112408 : Forces 13 101 11 [1,5,0,9,10,0,0,2,0,8,3,4] [] Required := by
  refine advance 9 11 ?_ step180018
  decide +kernel

theorem step267940 : Forces 13 101 13 [1,5,0,9,0,10,0,2,0,8,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step357500 : Forces 13 101 14 [1,5,12,9,0,10,0,2,0,8,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step408143 : Forces 13 101 15 [1,5,12,9,13,10,0,2,0,8,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step408144 : Forces 13 101 15 [1,5,12,9,13,10,14,2,0,8,3,4] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step408145 : Forces 13 101 15 [1,5,12,9,13,10,0,2,14,8,3,4] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step357501 : Forces 13 101 14 [1,5,12,9,13,10,0,2,0,8,3,4] [] Required := by
  refine splitGap ?_ step408143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408144⟩, True.intro⟩, step408145⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357502 : Forces 13 101 14 [1,5,12,9,0,10,13,2,0,8,3,4] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step357503 : Forces 13 101 14 [1,5,12,9,0,10,0,2,13,8,3,4] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step267941 : Forces 13 101 13 [1,5,12,9,0,10,0,2,0,8,3,4] [] Required := by
  refine splitGap ?_ step357500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357501⟩, True.intro⟩, step357502⟩, True.intro⟩, step357503⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357504 : Forces 13 101 14 [1,5,0,9,12,10,0,2,0,8,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step357505 : Forces 13 101 14 [1,5,13,9,12,10,0,2,0,8,3,4] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step357506 : Forces 13 101 14 [1,5,0,9,12,10,13,2,0,8,3,4] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step357507 : Forces 13 101 14 [1,5,0,9,12,10,0,2,13,8,3,4] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step267942 : Forces 13 101 13 [1,5,0,9,12,10,0,2,0,8,3,4] [] Required := by
  refine splitGap ?_ step357504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357505⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357506⟩, True.intro⟩, step357507⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357508 : Forces 13 101 14 [1,5,0,9,0,10,12,2,0,8,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step357509 : Forces 13 101 14 [1,5,13,9,0,10,12,2,0,8,3,4] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step357510 : Forces 13 101 14 [1,5,0,9,13,10,12,2,0,8,3,4] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step357511 : Forces 13 101 14 [1,5,0,9,0,10,12,2,13,8,3,4] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step267943 : Forces 13 101 13 [1,5,0,9,0,10,12,2,0,8,3,4] [] Required := by
  refine splitGap ?_ step357508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357509⟩, True.intro⟩, step357510⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357511⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267944 : Forces 13 101 13 [1,5,0,9,0,10,0,2,12,8,3,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step180019 : Forces 13 101 12 [1,5,0,9,0,10,0,2,0,8,3,4] [] Required := by
  refine splitGap ?_ step267940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267941⟩, True.intro⟩, step267942⟩, True.intro⟩, step267943⟩, True.intro⟩, step267944⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112409 : Forces 13 101 11 [1,5,0,9,0,10,0,2,0,8,3,4] [] Required := by
  refine advance 9 11 ?_ step180019
  decide +kernel

theorem step112410 : Forces 13 101 11 [1,5,0,9,0,0,10,2,0,8,3,4] [] Required := by
  refine priced 1 [(1,p 0x4a5234529418c6)] ?_
  decide +kernel

theorem step112411 : Forces 13 101 11 [1,5,0,9,0,0,0,2,10,8,3,4] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step59840 : Forces 13 101 10 [1,5,0,9,0,0,0,2,0,8,3,4] [] Required := by
  refine splitGap ?_ step112406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112407⟩, True.intro⟩, step112408⟩, step112409⟩, step112410⟩, True.intro⟩, step112411⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112412 : Forces 13 101 11 [1,5,0,0,9,0,0,2,0,8,3,4] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step112413 : Forces 13 101 11 [1,5,10,0,9,0,0,2,0,8,3,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step267945 : Forces 13 101 13 [1,5,0,10,9,0,0,2,0,8,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step267946 : Forces 13 101 13 [1,5,12,10,9,0,0,2,0,8,3,4] [] Required := by
  refine priced 2 [(1,p 0x13252822318c)] ?_
  decide +kernel

theorem step357512 : Forces 13 101 14 [1,5,0,10,9,12,0,2,0,8,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step357513 : Forces 13 101 14 [1,5,13,10,9,12,0,2,0,8,3,4] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step357514 : Forces 13 101 14 [1,5,0,10,9,12,13,2,0,8,3,4] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step357515 : Forces 13 101 14 [1,5,0,10,9,12,0,2,13,8,3,4] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step267947 : Forces 13 101 13 [1,5,0,10,9,12,0,2,0,8,3,4] [] Required := by
  refine splitGap ?_ step357512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357513⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357514⟩, True.intro⟩, step357515⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357516 : Forces 13 101 14 [1,5,0,10,9,0,12,2,0,8,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step357517 : Forces 13 101 14 [1,5,13,10,9,0,12,2,0,8,3,4] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step445089 : Forces 13 101 17 [1,5,0,10,9,13,12,2,0,8,3,4] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445090 : Forces 13 101 17 [1,5,16,10,9,13,12,2,0,8,3,4] [] Required := by
  refine collision 0 3 4 6 22 ?_
  decide +kernel

theorem step445091 : Forces 13 101 17 [1,5,0,10,9,13,12,2,16,8,3,4] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step433851 : Forces 13 101 16 [1,5,0,10,9,13,12,2,0,8,3,4] [] Required := by
  refine splitGap ?_ step445089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445090⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445091⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408146 : Forces 13 101 15 [1,5,0,10,9,13,12,2,0,8,3,4] [] Required := by
  refine advance 9 12 ?_ step433851
  decide +kernel

theorem step357518 : Forces 13 101 14 [1,5,0,10,9,13,12,2,0,8,3,4] [] Required := by
  refine advance 6 8 ?_ step408146
  decide +kernel

theorem step357519 : Forces 13 101 14 [1,5,0,10,9,0,12,2,13,8,3,4] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step267948 : Forces 13 101 13 [1,5,0,10,9,0,12,2,0,8,3,4] [] Required := by
  refine splitGap ?_ step357516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357517⟩, True.intro⟩, True.intro⟩, step357518⟩, True.intro⟩, True.intro⟩, step357519⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267949 : Forces 13 101 13 [1,5,0,10,9,0,0,2,12,8,3,4] [] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step180020 : Forces 13 101 12 [1,5,0,10,9,0,0,2,0,8,3,4] [] Required := by
  refine splitGap ?_ step267945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267946⟩, True.intro⟩, True.intro⟩, step267947⟩, step267948⟩, True.intro⟩, step267949⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112414 : Forces 13 101 11 [1,5,0,10,9,0,0,2,0,8,3,4] [] Required := by
  refine advance 9 11 ?_ step180020
  decide +kernel

theorem step267950 : Forces 13 101 13 [1,5,0,0,9,10,0,2,0,8,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step267951 : Forces 13 101 13 [1,5,12,0,9,10,0,2,0,8,3,4] [] Required := by
  refine priced 2 [(1,p 0x992940839c2908)] ?_
  decide +kernel

theorem step357520 : Forces 13 101 14 [1,5,0,12,9,10,0,2,0,8,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step357521 : Forces 13 101 14 [1,5,13,12,9,10,0,2,0,8,3,4] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step357522 : Forces 13 101 14 [1,5,0,12,9,10,13,2,0,8,3,4] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step357523 : Forces 13 101 14 [1,5,0,12,9,10,0,2,13,8,3,4] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step267952 : Forces 13 101 13 [1,5,0,12,9,10,0,2,0,8,3,4] [] Required := by
  refine splitGap ?_ step357520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357521⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357522⟩, True.intro⟩, step357523⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357524 : Forces 13 101 14 [1,5,0,0,9,10,12,2,0,8,3,4] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step357525 : Forces 13 101 14 [1,5,13,0,9,10,12,2,0,8,3,4] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step357526 : Forces 13 101 14 [1,5,0,13,9,10,12,2,0,8,3,4] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step357527 : Forces 13 101 14 [1,5,0,0,9,10,12,2,13,8,3,4] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step267953 : Forces 13 101 13 [1,5,0,0,9,10,12,2,0,8,3,4] [] Required := by
  refine splitGap ?_ step357524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357525⟩, step357526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357527⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267954 : Forces 13 101 13 [1,5,0,0,9,10,0,2,12,8,3,4] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step180021 : Forces 13 101 12 [1,5,0,0,9,10,0,2,0,8,3,4] [] Required := by
  refine splitGap ?_ step267950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267951⟩, step267952⟩, True.intro⟩, True.intro⟩, step267953⟩, True.intro⟩, step267954⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112415 : Forces 13 101 11 [1,5,0,0,9,10,0,2,0,8,3,4] [] Required := by
  refine advance 9 11 ?_ step180021
  decide +kernel

theorem step112416 : Forces 13 101 11 [1,5,0,0,9,0,10,2,0,8,3,4] [] Required := by
  refine priced 10001 [(1667,p 0x1325280c63091c318818c2),(3333,p 0x264a5018c61218c6),(1667,p 0x18c61218c6),(3333,p 0x63182108)] ?_
  decide +kernel

theorem step112417 : Forces 13 101 11 [1,5,0,0,9,0,0,2,10,8,3,4] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step59841 : Forces 13 101 10 [1,5,0,0,9,0,0,2,0,8,3,4] [] Required := by
  refine splitGap ?_ step112412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112413⟩, step112414⟩, True.intro⟩, step112415⟩, step112416⟩, True.intro⟩, step112417⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112418 : Forces 13 101 11 [1,5,0,0,0,9,0,2,0,8,3,4] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step112419 : Forces 13 101 11 [1,5,10,0,0,9,0,2,0,8,3,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step267955 : Forces 13 101 13 [1,5,0,10,0,9,0,2,0,8,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step357528 : Forces 13 101 14 [1,5,12,10,0,9,0,2,0,8,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step357529 : Forces 13 101 14 [1,5,12,10,13,9,0,2,0,8,3,4] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step357530 : Forces 13 101 14 [1,5,12,10,0,9,13,2,0,8,3,4] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step357531 : Forces 13 101 14 [1,5,12,10,0,9,0,2,13,8,3,4] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step267956 : Forces 13 101 13 [1,5,12,10,0,9,0,2,0,8,3,4] [] Required := by
  refine splitGap ?_ step357528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357529⟩, True.intro⟩, step357530⟩, True.intro⟩, step357531⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357532 : Forces 13 101 14 [1,5,0,10,12,9,0,2,0,8,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step408147 : Forces 13 101 15 [1,5,13,10,12,9,0,2,0,8,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step408148 : Forces 13 101 15 [1,5,13,10,12,9,14,2,0,8,3,4] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step408149 : Forces 13 101 15 [1,5,13,10,12,9,0,2,14,8,3,4] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step357533 : Forces 13 101 14 [1,5,13,10,12,9,0,2,0,8,3,4] [] Required := by
  refine splitGap ?_ step408147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408148⟩, True.intro⟩, step408149⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357534 : Forces 13 101 14 [1,5,0,10,12,9,13,2,0,8,3,4] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step357535 : Forces 13 101 14 [1,5,0,10,12,9,0,2,13,8,3,4] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step267957 : Forces 13 101 13 [1,5,0,10,12,9,0,2,0,8,3,4] [] Required := by
  refine splitGap ?_ step357532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357533⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357534⟩, True.intro⟩, step357535⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267958 : Forces 13 101 13 [1,5,0,10,0,9,12,2,0,8,3,4] [] Required := by
  refine priced 9 [(1,p 0x326250252722314824418820c2),(3,p 0x529418c6)] ?_
  decide +kernel

theorem step267959 : Forces 13 101 13 [1,5,0,10,0,9,0,2,12,8,3,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step180022 : Forces 13 101 12 [1,5,0,10,0,9,0,2,0,8,3,4] [] Required := by
  refine splitGap ?_ step267955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267956⟩, True.intro⟩, step267957⟩, True.intro⟩, step267958⟩, True.intro⟩, step267959⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112420 : Forces 13 101 11 [1,5,0,10,0,9,0,2,0,8,3,4] [] Required := by
  refine advance 9 11 ?_ step180022
  decide +kernel

theorem step267960 : Forces 13 101 13 [1,5,0,0,10,9,0,2,0,8,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step267961 : Forces 13 101 13 [1,5,12,0,10,9,0,2,0,8,3,4] [] Required := by
  refine priced 2 [(1,p 0x992940839c2108)] ?_
  decide +kernel

theorem step357536 : Forces 13 101 14 [1,5,0,12,10,9,0,2,0,8,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step357537 : Forces 13 101 14 [1,5,13,12,10,9,0,2,0,8,3,4] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step357538 : Forces 13 101 14 [1,5,0,12,10,9,13,2,0,8,3,4] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step357539 : Forces 13 101 14 [1,5,0,12,10,9,0,2,13,8,3,4] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step267962 : Forces 13 101 13 [1,5,0,12,10,9,0,2,0,8,3,4] [] Required := by
  refine splitGap ?_ step357536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357537⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357538⟩, True.intro⟩, step357539⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267963 : Forces 13 101 13 [1,5,0,0,10,9,12,2,0,8,3,4] [] Required := by
  refine priced 9 [(1,p 0x19312812938d24418820c2),(3,p 0x1218c6)] ?_
  decide +kernel

theorem step267964 : Forces 13 101 13 [1,5,0,0,10,9,0,2,12,8,3,4] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step180023 : Forces 13 101 12 [1,5,0,0,10,9,0,2,0,8,3,4] [] Required := by
  refine splitGap ?_ step267960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267961⟩, step267962⟩, True.intro⟩, True.intro⟩, step267963⟩, True.intro⟩, step267964⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112421 : Forces 13 101 11 [1,5,0,0,10,9,0,2,0,8,3,4] [] Required := by
  refine advance 9 11 ?_ step180023
  decide +kernel

theorem step112422 : Forces 13 101 11 [1,5,0,0,0,9,10,2,0,8,3,4] [] Required := by
  refine priced 9997 [(571,p 0xc98940c49c524c44f2c418820c2),(2000,p 0x4a522c91c318818c2),(3429,p 0x162108)] ?_
  decide +kernel

theorem step112423 : Forces 13 101 11 [1,5,0,0,0,9,0,2,10,8,3,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step59842 : Forces 13 101 10 [1,5,0,0,0,9,0,2,0,8,3,4] [] Required := by
  refine splitGap ?_ step112418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112419⟩, step112420⟩, step112421⟩, True.intro⟩, step112422⟩, True.intro⟩, step112423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59843 : Forces 13 101 10 [1,5,0,0,0,0,9,2,0,8,3,4] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step59844 : Forces 13 101 10 [1,5,0,0,0,0,0,2,9,8,3,4] [] Required := by
  refine collision 7 9 9 11 11 ?_
  decide +kernel

theorem step27859 : Forces 13 101 9 [1,5,0,0,0,0,0,2,0,8,3,4] [] Required := by
  refine splitGap ?_ step59838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59839⟩, step59840⟩, step59841⟩, step59842⟩, step59843⟩, True.intro⟩, step59844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5818 : Forces 13 101 7 [1,0,5,0,0,0,0,2,0,0,3,4] [6] Required := by
  refine priced 18 [(1,p 0xcb262504d344f1483162882),(1,p 0xcb24a504d13cd1083122082),(1,p 0x3299294113cd14840e1882)] ?_
  decide +kernel

theorem step5819 : Forces 13 101 7 [1,6,5,0,0,0,0,2,0,0,3,4] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step5820 : Forces 13 101 7 [1,0,5,6,0,0,0,2,0,0,3,4] [] Required := by
  refine priced 10001 [(114,p 0x659312832ba2414820a31a3082),(113,p 0x6593128269a2394818a3162882),(228,p 0x6593128269a2394814a3162882),(113,p 0x6593128269a2314814a3122082),(114,p 0x6572d282699a314814a3122082),(113,p 0x6572d282689a314814a3122082),(682,p 0x65525282289a294814a3122082)] ?_
  decide +kernel

theorem step27860 : Forces 13 101 9 [1,0,5,0,6,0,0,2,0,0,3,4] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step112424 : Forces 13 101 11 [1,8,5,0,6,0,0,2,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step112425 : Forces 13 101 11 [1,8,5,10,6,0,0,2,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step112426 : Forces 13 101 11 [1,8,5,0,6,10,0,2,0,0,3,4] [] Required := by
  refine priced 10000 [(714,p 0x1964c4a0992730839468c41852082902),(715,p 0x32992941120e6162106),(714,p 0x2e992940839c2108)] ?_
  decide +kernel

theorem step180024 : Forces 13 101 12 [1,8,5,0,6,0,10,2,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step180025 : Forces 13 101 12 [1,8,5,11,6,0,10,2,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step180026 : Forces 13 101 12 [1,8,5,0,6,11,10,2,0,0,3,4] [] Required := by
  refine priced 10000 [(1667,p 0x6532528162106),(1666,p 0x174c94a02908),(1667,p 0x154c94a02108)] ?_
  decide +kernel

theorem step180027 : Forces 13 101 12 [1,8,5,0,6,0,10,2,11,0,3,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step180028 : Forces 13 101 12 [1,8,5,0,6,0,10,2,0,11,3,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step112427 : Forces 13 101 11 [1,8,5,0,6,0,10,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step180024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180025⟩, True.intro⟩, step180026⟩, True.intro⟩, True.intro⟩, step180027⟩, step180028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112428 : Forces 13 101 11 [1,8,5,0,6,0,0,2,10,0,3,4] [] Required := by
  refine priced 9997 [(1034,p 0x19314918a4134c831468a41852082902),(345,p 0x5a944463182108),(345,p 0x4463182108),(345,p 0x1e318c)] ?_
  decide +kernel

theorem step112429 : Forces 13 101 11 [1,8,5,0,6,0,0,2,0,10,3,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step59845 : Forces 13 101 10 [1,8,5,0,6,0,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step112424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112425⟩, True.intro⟩, step112426⟩, step112427⟩, True.intro⟩, step112428⟩, step112429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27861 : Forces 13 101 9 [1,8,5,0,6,0,0,2,0,0,3,4] [] Required := by
  refine advance 0 2 ?_ step59845
  decide +kernel

theorem step27862 : Forces 13 101 9 [1,0,5,8,6,0,0,2,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a09a6418a1cc4162882),(1,p 0x196494a09a2398a18c4122082),(1,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step27863 : Forces 13 101 9 [1,0,5,0,6,8,0,2,0,0,3,4] [] Required := by
  refine priced 10000 [(156,p 0x32c98941524e612728d1883162882),(625,p 0x32c98941324e610728d1883162882),(625,p 0x194c94a0890730b10830e1882),(313,p 0x65325282239cc10840e1882)] ?_
  decide +kernel

theorem step59846 : Forces 13 101 10 [1,0,5,0,6,0,8,2,0,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step59847 : Forces 13 101 10 [1,9,5,0,6,0,8,2,0,0,3,4] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step59848 : Forces 13 101 10 [1,0,5,9,6,0,8,2,0,0,3,4] [] Required := by
  refine priced 10004 [(417,p 0x1964c4a0624e4c831441881cc3162882),(833,p 0x65525281293911cc5122082),(417,p 0x194c94a04a4e1cc60e1882)] ?_
  decide +kernel

theorem step59849 : Forces 13 101 10 [1,0,5,0,6,9,8,2,0,0,3,4] [] Required := by
  refine priced 10000 [(313,p 0x1964c4a0624e312612929120831e3882),(138,p 0xcb2625031271693111c83162882),(487,p 0x653252812938910830e1882),(312,p 0xc92948910830e1882),(486,p 0xb92948910830e1882)] ?_
  decide +kernel

theorem step59850 : Forces 13 101 10 [1,0,5,0,6,0,8,2,9,0,3,4] [] Required := by
  refine priced 10000 [(385,p 0x19314918a40c51c99262911c83162882),(384,p 0x19314918a40c51c990628f1883162882),(385,p 0x2d4a10630910830e1882)] ?_
  decide +kernel

theorem step59851 : Forces 13 101 10 [1,0,5,0,6,0,8,2,0,9,3,4] [] Required := by
  refine priced 10003 [(667,p 0xc98940c49c99062911883162882),(666,p 0x4c94a088c628b10830e1882),(1000,p 0xa1082)] ?_
  decide +kernel

theorem step27864 : Forces 13 101 9 [1,0,5,0,6,0,8,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step59846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step59847⟩, True.intro⟩, step59848⟩, True.intro⟩, step59849⟩, True.intro⟩, True.intro⟩, step59850⟩, step59851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27865 : Forces 13 101 9 [1,0,5,0,6,0,0,2,8,0,3,4] [] Required := by
  refine priced 10 [(1,p 0x32629231482a992628d1883162882)] ?_
  decide +kernel

theorem step27866 : Forces 13 101 9 [1,0,5,0,6,0,0,2,0,8,3,4] [] Required := by
  refine priced 9999 [(500,p 0x1931282a890628d1883162882),(333,p 0x19312826890628d1483122082),(834,p 0x1325282288c628b10830e1882),(166,p 0x4c94a089a318a10840e1882)] ?_
  decide +kernel

theorem step12738 : Forces 13 101 8 [1,0,5,0,6,0,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step27860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step27861⟩, True.intro⟩, step27862⟩, True.intro⟩, step27863⟩, step27864⟩, True.intro⟩, step27865⟩, step27866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5821 : Forces 13 101 7 [1,0,5,0,6,0,0,2,0,0,3,4] [] Required := by
  refine advance 10 12 ?_ step12738
  decide +kernel

theorem step5822 : Forces 13 101 7 [1,0,5,0,0,6,0,2,0,0,3,4] [] Required := by
  refine priced 10000 [(833,p 0x65931282649cc44d1883162882),(834,p 0x65325282241cc34910830e1882)] ?_
  decide +kernel

theorem step5823 : Forces 13 101 7 [1,0,5,0,0,0,6,2,0,0,3,4] [] Required := by
  refine priced 10004 [(242,p 0x65931281893934511c83162882),(296,p 0x659312818939344f1883162882),(161,p 0x65525281293913cb1483122082),(699,p 0x653252812939134b10830e1882),(269,p 0xc92948f2c910830e1882),(430,p 0x14a50a1082)] ?_
  decide +kernel

theorem step5824 : Forces 13 101 7 [1,0,5,0,0,0,0,2,6,0,3,4] [] Required := by
  refine priced 9999 [(648,p 0x64c52462904d34cd1883162882),(185,p 0x64c52462904d344d1483122082),(278,p 0x64c52462904d334b1483122082),(46,p 0x44d2c910830e1882),(417,p 0x1134b10840e1882),(46,p 0x22318c10840e1882)] ?_
  decide +kernel

theorem step5825 : Forces 13 101 7 [1,0,5,0,0,0,0,2,0,6,3,4] [] Required := by
  refine priced 10000 [(319,p 0x3262505d144d1883162882),(532,p 0x3262504d144d1883122082),(638,p 0x264a5045134b10830e1882),(213,p 0x264a5044d34910830e1882),(213,p 0x1134b10840e1882)] ?_
  decide +kernel

theorem step2229 : Forces 13 101 6 [1,0,5,0,0,0,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step5818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5819⟩, True.intro⟩, step5820⟩, step5821⟩, step5822⟩, step5823⟩, True.intro⟩, step5824⟩, step5825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5826 : Forces 13 101 7 [1,0,0,5,0,0,0,2,0,0,3,4] [6] Required := by
  refine priced 18 [(1,p 0xcb262504d34472905962882),(1,p 0xcb24a504d13c62904922082),(1,p 0xca64a5044f34529038e1882)] ?_
  decide +kernel

theorem step5827 : Forces 13 101 7 [1,6,0,5,0,0,0,2,0,0,3,4] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step5828 : Forces 13 101 7 [1,0,6,5,0,0,0,2,0,0,3,4] [] Required := by
  refine priced 10001 [(114,p 0x659312832ba2414820a31a3082),(113,p 0x6593128269a2394818a3162882),(228,p 0x6593128269a2394814a3162882),(113,p 0x6593128269a2314814a3122082),(114,p 0x6572d282699a314814a3122082),(113,p 0x6572d282689a314814a3122082),(682,p 0x65525282289a294814a3122082)] ?_
  decide +kernel

theorem step5829 : Forces 13 101 7 [1,0,0,5,6,0,0,2,0,0,3,4] [] Required := by
  refine priced 10 [(1,p 0x65931282a89062883106962882)] ?_
  decide +kernel

theorem step27867 : Forces 13 101 9 [1,0,0,5,0,6,0,2,0,0,3,4] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step112430 : Forces 13 101 11 [1,8,0,5,0,6,0,2,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step112431 : Forces 13 101 11 [1,8,10,5,0,6,0,2,0,0,3,4] [] Required := by
  refine priced 10000 [(417,p 0x1964c4a0992731118a40c51852882942),(416,p 0x65931282649cc4462903146),(834,p 0x32992941120e61a2948)] ?_
  decide +kernel

theorem step112432 : Forces 13 101 11 [1,8,0,5,10,6,0,2,0,0,3,4] [] Required := by
  refine priced 12 [(1,p 0x1964c4a0b92730839441c834618830c2)] ?_
  decide +kernel

theorem step180029 : Forces 13 101 12 [1,8,0,5,0,6,10,2,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step180030 : Forces 13 101 12 [1,8,11,5,0,6,10,2,0,0,3,4] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step180031 : Forces 13 101 12 [1,8,0,5,11,6,10,2,0,0,3,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step180032 : Forces 13 101 12 [1,8,0,5,0,6,10,2,11,0,3,4] [] Required := by
  refine priced 10002 [(714,p 0x3262922d4822394834418820c2),(715,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step180033 : Forces 13 101 12 [1,8,0,5,0,6,10,2,0,11,3,4] [] Required := by
  refine collision 5 8 9 12 18 ?_
  decide +kernel

theorem step112433 : Forces 13 101 11 [1,8,0,5,0,6,10,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step180029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180030⟩, True.intro⟩, step180031⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180032⟩, step180033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112434 : Forces 13 101 11 [1,8,0,5,0,6,0,2,10,0,3,4] [] Required := by
  refine priced 17 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0x19314916a41324e62231482c418820c2)] ?_
  decide +kernel

theorem step180034 : Forces 13 101 12 [1,8,0,5,0,6,0,2,0,10,3,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step180035 : Forces 13 101 12 [1,8,11,5,0,6,0,2,0,10,3,4] [] Required := by
  refine priced 25 [(1,p 0x192d282641cc3462902946),(1,p 0xb94941120e61a3148),(4,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step180036 : Forces 13 101 12 [1,8,0,5,11,6,0,2,0,10,3,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step180037 : Forces 13 101 12 [1,8,0,5,0,6,11,2,0,10,3,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step180038 : Forces 13 101 12 [1,8,0,5,0,6,0,2,11,10,3,4] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step112435 : Forces 13 101 11 [1,8,0,5,0,6,0,2,0,10,3,4] [] Required := by
  refine splitGap ?_ step180034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180035⟩, True.intro⟩, step180036⟩, True.intro⟩, step180037⟩, True.intro⟩, step180038⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59852 : Forces 13 101 10 [1,8,0,5,0,6,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step112430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112431⟩, True.intro⟩, step112432⟩, True.intro⟩, step112433⟩, True.intro⟩, step112434⟩, step112435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27868 : Forces 13 101 9 [1,8,0,5,0,6,0,2,0,0,3,4] [] Required := by
  refine advance 0 2 ?_ step59852
  decide +kernel

theorem step27869 : Forces 13 101 9 [1,0,8,5,0,6,0,2,0,0,3,4] [] Required := by
  refine priced 10003 [(281,p 0x32c98941724e622414818a3162882),(337,p 0x32c98941324e622394818a3162882),(225,p 0x32c98941320e61a314814a3122082),(393,p 0x194c94a0890730d18a4122082),(225,p 0x65325282241cc14a5122082)] ?_
  decide +kernel

theorem step27870 : Forces 13 101 9 [1,0,0,5,8,6,0,2,0,0,3,4] [] Required := by
  refine priced 10004 [(192,p 0x32c98941524e610728839069a3082),(577,p 0x32c98941524e61072883906962882),(193,p 0x32c98941120e61072883906962882)] ?_
  decide +kernel

theorem step27871 : Forces 13 101 9 [1,0,0,5,0,6,8,2,0,0,3,4] [] Required := by
  refine priced 9999 [(476,p 0x32c98940c49c624c4c829089a3082),(476,p 0xca64a5034529048e1882),(477,p 0x32992940529438e1882)] ?_
  decide +kernel

theorem step27872 : Forces 13 101 9 [1,0,0,5,0,6,0,2,8,0,3,4] [] Required := by
  refine priced 9 [(1,p 0x32629231482649cc4472906922082)] ?_
  decide +kernel

theorem step59853 : Forces 13 101 10 [1,0,0,5,0,6,0,2,0,8,3,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step267965 : Forces 13 101 13 [1,9,0,5,0,6,0,2,0,8,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step267966 : Forces 13 101 13 [1,9,12,5,0,6,0,2,0,8,3,4] [] Required := by
  refine priced 10001 [(1667,p 0xb94941120e61a3148),(833,p 0x992941120e61a3148)] ?_
  decide +kernel

theorem step267967 : Forces 13 101 13 [1,9,0,5,12,6,0,2,0,8,3,4] [] Required := by
  refine priced 10002 [(208,p 0x64c4a0b92730839441c834518828c2),(625,p 0x64c4a0990730839441c834518828c2),(209,p 0x64c4a0990730839441c834418820c2)] ?_
  decide +kernel

theorem step357540 : Forces 13 101 14 [1,9,0,5,0,6,12,2,0,8,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step357541 : Forces 13 101 14 [1,9,13,5,0,6,12,2,0,8,3,4] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step357542 : Forces 13 101 14 [1,9,0,5,13,6,12,2,0,8,3,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step357543 : Forces 13 101 14 [1,9,0,5,0,6,12,2,13,8,3,4] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step267968 : Forces 13 101 13 [1,9,0,5,0,6,12,2,0,8,3,4] [] Required := by
  refine splitGap ?_ step357540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357541⟩, True.intro⟩, step357542⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357543⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267969 : Forces 13 101 13 [1,9,0,5,0,6,0,2,12,8,3,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step180039 : Forces 13 101 12 [1,9,0,5,0,6,0,2,0,8,3,4] [] Required := by
  refine splitGap ?_ step267965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267966⟩, True.intro⟩, step267967⟩, True.intro⟩, step267968⟩, True.intro⟩, step267969⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112436 : Forces 13 101 11 [1,9,0,5,0,6,0,2,0,8,3,4] [] Required := by
  refine advance 9 11 ?_ step180039
  decide +kernel

theorem step59854 : Forces 13 101 10 [1,9,0,5,0,6,0,2,0,8,3,4] [] Required := by
  refine advance 0 2 ?_ step112436
  decide +kernel

theorem step59855 : Forces 13 101 10 [1,0,9,5,0,6,0,2,0,8,3,4] [] Required := by
  refine priced 20 [(2,p 0xc98941320e622314818a3122082),(1,p 0x4c94a0890730d18a4122082),(1,p 0x20e70a1082)] ?_
  decide +kernel

theorem step59856 : Forces 13 101 10 [1,0,0,5,9,6,0,2,0,8,3,4] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step59857 : Forces 13 101 10 [1,0,0,5,0,6,9,2,0,8,3,4] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step59858 : Forces 13 101 10 [1,0,0,5,0,6,0,2,9,8,3,4] [] Required := by
  refine collision 7 9 9 11 11 ?_
  decide +kernel

theorem step27873 : Forces 13 101 9 [1,0,0,5,0,6,0,2,0,8,3,4] [] Required := by
  refine splitGap ?_ step59853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step59854⟩, step59855⟩, True.intro⟩, step59856⟩, True.intro⟩, step59857⟩, True.intro⟩, step59858⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12739 : Forces 13 101 8 [1,0,0,5,0,6,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step27867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step27868⟩, step27869⟩, True.intro⟩, step27870⟩, True.intro⟩, step27871⟩, True.intro⟩, step27872⟩, step27873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5830 : Forces 13 101 7 [1,0,0,5,0,6,0,2,0,0,3,4] [] Required := by
  refine advance 10 12 ?_ step12739
  decide +kernel

theorem step5831 : Forces 13 101 7 [1,0,0,5,0,0,6,2,0,0,3,4] [] Required := by
  refine priced 10002 [(526,p 0x65931281893934482907962882),(211,p 0x65931281893934482906962882),(52,p 0x65325281293912c52904922082),(264,p 0xc9294912c52904922082),(210,p 0x14a50731838a1082),(895,p 0xa1082)] ?_
  decide +kernel

theorem step5832 : Forces 13 101 7 [1,0,0,5,0,0,0,2,6,0,3,4] [] Required := by
  refine priced 10000 [(889,p 0x64c52462904d34472905962882),(222,p 0x64c52462904d33462905922082),(222,p 0x631848a1082)] ?_
  decide +kernel

theorem step5833 : Forces 13 101 7 [1,0,0,5,0,0,0,2,0,6,3,4] [] Required := by
  refine priced 10005 [(556,p 0x3262505d34482906962882),(101,p 0x3262504d13c62905922082),(404,p 0x2e5a504513462905922082),(353,p 0x44d2c529048a1082),(202,p 0x44631838a1082),(707,p 0x18c60a1082)] ?_
  decide +kernel

theorem step2230 : Forces 13 101 6 [1,0,0,5,0,0,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step5826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5827⟩, step5828⟩, True.intro⟩, step5829⟩, step5830⟩, step5831⟩, True.intro⟩, step5832⟩, step5833⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
