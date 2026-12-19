import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24664 : Forces 13 101 9 [1,2,0,0,0,0,0,6,0,7,5,4] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step24665 : Forces 13 101 9 [1,2,8,0,0,0,0,6,0,7,5,4] [] Required := by
  refine priced 1 [(1,p 0x4a521ce7162108)] ?_
  decide +kernel

theorem step106845 : Forces 13 101 11 [1,2,0,8,0,0,0,6,0,7,5,4] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step106846 : Forces 13 101 11 [1,2,10,8,0,0,0,6,0,7,5,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step173229 : Forces 13 101 12 [1,2,0,8,10,0,0,6,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step173230 : Forces 13 101 12 [1,2,11,8,10,0,0,6,0,7,5,4] [] Required := by
  refine priced 9999 [(588,p 0xc9894154483143988),(588,p 0xb9494114473143188),(589,p 0xa4a489e318a)] ?_
  decide +kernel

theorem step352436 : Forces 13 101 14 [1,2,0,8,10,11,0,6,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step352437 : Forces 13 101 14 [1,2,13,8,10,11,0,6,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step405552 : Forces 13 101 15 [1,2,0,8,10,11,13,6,0,7,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405553 : Forces 13 101 15 [1,2,14,8,10,11,13,6,0,7,5,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step405554 : Forces 13 101 15 [1,2,0,8,10,11,13,6,14,7,5,4] [] Required := by
  refine collision 5 8 8 12 30 ?_
  decide +kernel

theorem step352438 : Forces 13 101 14 [1,2,0,8,10,11,13,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step405552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405553⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405554⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352439 : Forces 13 101 14 [1,2,0,8,10,11,0,6,13,7,5,4] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step261308 : Forces 13 101 13 [1,2,0,8,10,11,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step352436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352437⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352438⟩, True.intro⟩, step352439⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173231 : Forces 13 101 12 [1,2,0,8,10,11,0,6,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step261308
  decide +kernel

theorem step352440 : Forces 13 101 14 [1,2,0,8,10,0,11,6,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step352441 : Forces 13 101 14 [1,2,13,8,10,0,11,6,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step405555 : Forces 13 101 15 [1,2,0,8,10,13,11,6,0,7,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405556 : Forces 13 101 15 [1,2,14,8,10,13,11,6,0,7,5,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step405557 : Forces 13 101 15 [1,2,0,8,10,13,11,6,14,7,5,4] [] Required := by
  refine collision 5 8 8 12 30 ?_
  decide +kernel

theorem step352442 : Forces 13 101 14 [1,2,0,8,10,13,11,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step405555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405556⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405557⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352443 : Forces 13 101 14 [1,2,0,8,10,0,11,6,13,7,5,4] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step261309 : Forces 13 101 13 [1,2,0,8,10,0,11,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step352440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352441⟩, True.intro⟩, True.intro⟩, step352442⟩, True.intro⟩, True.intro⟩, step352443⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173232 : Forces 13 101 12 [1,2,0,8,10,0,11,6,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step261309
  decide +kernel

theorem step173233 : Forces 13 101 12 [1,2,0,8,10,0,0,6,11,7,5,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step106847 : Forces 13 101 11 [1,2,0,8,10,0,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step173229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173230⟩, True.intro⟩, True.intro⟩, step173231⟩, step173232⟩, True.intro⟩, step173233⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173234 : Forces 13 101 12 [1,2,0,8,0,10,0,6,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step173235 : Forces 13 101 12 [1,2,11,8,0,10,0,6,0,7,5,4] [] Required := by
  refine priced 10000 [(769,p 0xc9694111ce61a3148),(2308,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step352444 : Forces 13 101 14 [1,2,0,8,11,10,0,6,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step352445 : Forces 13 101 14 [1,2,13,8,11,10,0,6,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step352446 : Forces 13 101 14 [1,2,0,8,11,10,13,6,0,7,5,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step352447 : Forces 13 101 14 [1,2,0,8,11,10,0,6,13,7,5,4] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step261310 : Forces 13 101 13 [1,2,0,8,11,10,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step352444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352445⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352446⟩, True.intro⟩, step352447⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173236 : Forces 13 101 12 [1,2,0,8,11,10,0,6,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step261310
  decide +kernel

theorem step352448 : Forces 13 101 14 [1,2,0,8,0,10,11,6,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step352449 : Forces 13 101 14 [1,2,13,8,0,10,11,6,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step352450 : Forces 13 101 14 [1,2,0,8,13,10,11,6,0,7,5,4] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step352451 : Forces 13 101 14 [1,2,0,8,0,10,11,6,13,7,5,4] [] Required := by
  refine priced 10002 [(556,p 0x22394824418820c2),(555,p 0x1e394824418820c2),(556,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step261311 : Forces 13 101 13 [1,2,0,8,0,10,11,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step352448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352449⟩, True.intro⟩, step352450⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352451⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173237 : Forces 13 101 12 [1,2,0,8,0,10,11,6,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step261311
  decide +kernel

theorem step173238 : Forces 13 101 12 [1,2,0,8,0,10,0,6,11,7,5,4] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step106848 : Forces 13 101 11 [1,2,0,8,0,10,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step173234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173235⟩, True.intro⟩, step173236⟩, True.intro⟩, step173237⟩, True.intro⟩, step173238⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106849 : Forces 13 101 11 [1,2,0,8,0,0,10,6,0,7,5,4] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step106850 : Forces 13 101 11 [1,2,0,8,0,0,0,6,10,7,5,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step55058 : Forces 13 101 10 [1,2,0,8,0,0,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step106845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106846⟩, True.intro⟩, step106847⟩, step106848⟩, step106849⟩, True.intro⟩, step106850⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24666 : Forces 13 101 9 [1,2,0,8,0,0,0,6,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step55058
  decide +kernel

theorem step106851 : Forces 13 101 11 [1,2,0,0,8,0,0,6,0,7,5,4] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step106852 : Forces 13 101 11 [1,2,10,0,8,0,0,6,0,7,5,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step173239 : Forces 13 101 12 [1,2,0,10,8,0,0,6,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step173240 : Forces 13 101 12 [1,2,11,10,8,0,0,6,0,7,5,4] [] Required := by
  refine priced 9999 [(588,p 0xc9894154483143988),(588,p 0xb9494114473143188),(589,p 0xa4a489e318a)] ?_
  decide +kernel

theorem step352452 : Forces 13 101 14 [1,2,0,10,8,11,0,6,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step352453 : Forces 13 101 14 [1,2,13,10,8,11,0,6,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step352454 : Forces 13 101 14 [1,2,0,10,8,11,13,6,0,7,5,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step352455 : Forces 13 101 14 [1,2,0,10,8,11,0,6,13,7,5,4] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step261312 : Forces 13 101 13 [1,2,0,10,8,11,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step352452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352453⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352454⟩, True.intro⟩, step352455⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173241 : Forces 13 101 12 [1,2,0,10,8,11,0,6,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step261312
  decide +kernel

theorem step352456 : Forces 13 101 14 [1,2,0,10,8,0,11,6,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step352457 : Forces 13 101 14 [1,2,13,10,8,0,11,6,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step405558 : Forces 13 101 15 [1,2,0,10,8,13,11,6,0,7,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405559 : Forces 13 101 15 [1,2,14,10,8,13,11,6,0,7,5,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step405560 : Forces 13 101 15 [1,2,0,10,8,13,11,6,14,7,5,4] [] Required := by
  refine collision 5 8 8 12 30 ?_
  decide +kernel

theorem step352458 : Forces 13 101 14 [1,2,0,10,8,13,11,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step405558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405559⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405560⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352459 : Forces 13 101 14 [1,2,0,10,8,0,11,6,13,7,5,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step261313 : Forces 13 101 13 [1,2,0,10,8,0,11,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step352456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352457⟩, True.intro⟩, True.intro⟩, step352458⟩, True.intro⟩, True.intro⟩, step352459⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173242 : Forces 13 101 12 [1,2,0,10,8,0,11,6,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step261313
  decide +kernel

theorem step173243 : Forces 13 101 12 [1,2,0,10,8,0,0,6,11,7,5,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step106853 : Forces 13 101 11 [1,2,0,10,8,0,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step173239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173240⟩, True.intro⟩, True.intro⟩, step173241⟩, step173242⟩, True.intro⟩, step173243⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173244 : Forces 13 101 12 [1,2,0,0,8,10,0,6,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step173245 : Forces 13 101 12 [1,2,11,0,8,10,0,6,0,7,5,4] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step352460 : Forces 13 101 14 [1,2,0,11,8,10,0,6,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step352461 : Forces 13 101 14 [1,2,13,11,8,10,0,6,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step352462 : Forces 13 101 14 [1,2,0,11,8,10,13,6,0,7,5,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step352463 : Forces 13 101 14 [1,2,0,11,8,10,0,6,13,7,5,4] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step261314 : Forces 13 101 13 [1,2,0,11,8,10,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step352460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352461⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352462⟩, True.intro⟩, step352463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173246 : Forces 13 101 12 [1,2,0,11,8,10,0,6,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step261314
  decide +kernel

theorem step352464 : Forces 13 101 14 [1,2,0,0,8,10,11,6,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step352465 : Forces 13 101 14 [1,2,13,0,8,10,11,6,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step352466 : Forces 13 101 14 [1,2,0,13,8,10,11,6,0,7,5,4] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step352467 : Forces 13 101 14 [1,2,0,0,8,10,11,6,13,7,5,4] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step261315 : Forces 13 101 13 [1,2,0,0,8,10,11,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step352464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352465⟩, step352466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352467⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173247 : Forces 13 101 12 [1,2,0,0,8,10,11,6,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step261315
  decide +kernel

theorem step173248 : Forces 13 101 12 [1,2,0,0,8,10,0,6,11,7,5,4] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step106854 : Forces 13 101 11 [1,2,0,0,8,10,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step173244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173245⟩, step173246⟩, True.intro⟩, True.intro⟩, step173247⟩, True.intro⟩, step173248⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106855 : Forces 13 101 11 [1,2,0,0,8,0,10,6,0,7,5,4] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step106856 : Forces 13 101 11 [1,2,0,0,8,0,0,6,10,7,5,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step55059 : Forces 13 101 10 [1,2,0,0,8,0,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step106851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106852⟩, step106853⟩, True.intro⟩, step106854⟩, step106855⟩, True.intro⟩, step106856⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24667 : Forces 13 101 9 [1,2,0,0,8,0,0,6,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step55059
  decide +kernel

theorem step106857 : Forces 13 101 11 [1,2,0,0,0,8,0,6,0,7,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step106858 : Forces 13 101 11 [1,2,10,0,0,8,0,6,0,7,5,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step173249 : Forces 13 101 12 [1,2,0,10,0,8,0,6,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step173250 : Forces 13 101 12 [1,2,11,10,0,8,0,6,0,7,5,4] [] Required := by
  refine priced 10000 [(769,p 0xc9694111ce61a3148),(2308,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step352468 : Forces 13 101 14 [1,2,0,10,11,8,0,6,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step352469 : Forces 13 101 14 [1,2,13,10,11,8,0,6,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step352470 : Forces 13 101 14 [1,2,0,10,11,8,13,6,0,7,5,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step352471 : Forces 13 101 14 [1,2,0,10,11,8,0,6,13,7,5,4] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step261316 : Forces 13 101 13 [1,2,0,10,11,8,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step352468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352469⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352470⟩, True.intro⟩, step352471⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173251 : Forces 13 101 12 [1,2,0,10,11,8,0,6,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step261316
  decide +kernel

theorem step352472 : Forces 13 101 14 [1,2,0,10,0,8,11,6,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step352473 : Forces 13 101 14 [1,2,13,10,0,8,11,6,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step405561 : Forces 13 101 15 [1,2,0,10,13,8,11,6,0,7,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405562 : Forces 13 101 15 [1,2,14,10,13,8,11,6,0,7,5,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step405563 : Forces 13 101 15 [1,2,0,10,13,8,11,6,14,7,5,4] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step352474 : Forces 13 101 14 [1,2,0,10,13,8,11,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step405561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405562⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405563⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352475 : Forces 13 101 14 [1,2,0,10,0,8,11,6,13,7,5,4] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step261317 : Forces 13 101 13 [1,2,0,10,0,8,11,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step352472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352473⟩, True.intro⟩, step352474⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352475⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173252 : Forces 13 101 12 [1,2,0,10,0,8,11,6,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step261317
  decide +kernel

theorem step173253 : Forces 13 101 12 [1,2,0,10,0,8,0,6,11,7,5,4] [] Required := by
  refine priced 10 [(1,p 0x1120e61e314824418820c2),(1,p 0x1120e61e314824318818c2)] ?_
  decide +kernel

theorem step106859 : Forces 13 101 11 [1,2,0,10,0,8,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step173249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173250⟩, True.intro⟩, step173251⟩, True.intro⟩, step173252⟩, True.intro⟩, step173253⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173254 : Forces 13 101 12 [1,2,0,0,10,8,0,6,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step173255 : Forces 13 101 12 [1,2,11,0,10,8,0,6,0,7,5,4] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step352476 : Forces 13 101 14 [1,2,0,11,10,8,0,6,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step352477 : Forces 13 101 14 [1,2,13,11,10,8,0,6,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step352478 : Forces 13 101 14 [1,2,0,11,10,8,13,6,0,7,5,4] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step352479 : Forces 13 101 14 [1,2,0,11,10,8,0,6,13,7,5,4] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step261318 : Forces 13 101 13 [1,2,0,11,10,8,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step352476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352477⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352478⟩, True.intro⟩, step352479⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173256 : Forces 13 101 12 [1,2,0,11,10,8,0,6,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step261318
  decide +kernel

theorem step352480 : Forces 13 101 14 [1,2,0,0,10,8,11,6,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step352481 : Forces 13 101 14 [1,2,13,0,10,8,11,6,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step405564 : Forces 13 101 15 [1,2,0,13,10,8,11,6,0,7,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405565 : Forces 13 101 15 [1,2,14,13,10,8,11,6,0,7,5,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step405566 : Forces 13 101 15 [1,2,0,13,10,8,11,6,14,7,5,4] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step352482 : Forces 13 101 14 [1,2,0,13,10,8,11,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step405564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405565⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405566⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352483 : Forces 13 101 14 [1,2,0,0,10,8,11,6,13,7,5,4] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step261319 : Forces 13 101 13 [1,2,0,0,10,8,11,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step352480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352481⟩, step352482⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352483⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173257 : Forces 13 101 12 [1,2,0,0,10,8,11,6,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step261319
  decide +kernel

theorem step173258 : Forces 13 101 12 [1,2,0,0,10,8,0,6,11,7,5,4] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step106860 : Forces 13 101 11 [1,2,0,0,10,8,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step173254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173255⟩, step173256⟩, True.intro⟩, True.intro⟩, step173257⟩, True.intro⟩, step173258⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106861 : Forces 13 101 11 [1,2,0,0,0,8,10,6,0,7,5,4] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step106862 : Forces 13 101 11 [1,2,0,0,0,8,0,6,10,7,5,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step55060 : Forces 13 101 10 [1,2,0,0,0,8,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step106857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106858⟩, step106859⟩, step106860⟩, True.intro⟩, step106861⟩, True.intro⟩, step106862⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24668 : Forces 13 101 9 [1,2,0,0,0,8,0,6,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step55060
  decide +kernel

theorem step106863 : Forces 13 101 11 [1,2,0,0,0,0,8,6,0,7,5,4] [10] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step106864 : Forces 13 101 11 [1,2,10,0,0,0,8,6,0,7,5,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step173259 : Forces 13 101 12 [1,2,0,10,0,0,8,6,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step173260 : Forces 13 101 12 [1,2,11,10,0,0,8,6,0,7,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step352484 : Forces 13 101 14 [1,2,0,10,11,0,8,6,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step352485 : Forces 13 101 14 [1,2,13,10,11,0,8,6,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step352486 : Forces 13 101 14 [1,2,0,10,11,13,8,6,0,7,5,4] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step352487 : Forces 13 101 14 [1,2,0,10,11,0,8,6,13,7,5,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step261320 : Forces 13 101 13 [1,2,0,10,11,0,8,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step352484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352485⟩, True.intro⟩, True.intro⟩, step352486⟩, True.intro⟩, True.intro⟩, step352487⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173261 : Forces 13 101 12 [1,2,0,10,11,0,8,6,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step261320
  decide +kernel

theorem step352488 : Forces 13 101 14 [1,2,0,10,0,11,8,6,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step352489 : Forces 13 101 14 [1,2,13,10,0,11,8,6,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step432804 : Forces 13 101 16 [1,2,0,10,13,11,8,6,0,7,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432805 : Forces 13 101 16 [1,2,15,10,13,11,8,6,0,7,5,4] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step449305 : Forces 13 101 18 [1,2,0,10,13,11,8,6,15,7,5,4] [17] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step449306 : Forces 13 101 18 [1,2,17,10,13,11,8,6,15,7,5,4] [] Required := by
  refine collision 2 4 8 11 27 ?_
  decide +kernel

theorem step444655 : Forces 13 101 17 [1,2,0,10,13,11,8,6,15,7,5,4] [] Required := by
  refine splitGap ?_ step449305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449306⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432806 : Forces 13 101 16 [1,2,0,10,13,11,8,6,15,7,5,4] [] Required := by
  refine advance 9 12 ?_ step444655
  decide +kernel

theorem step405567 : Forces 13 101 15 [1,2,0,10,13,11,8,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step432804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432805⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432806⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352490 : Forces 13 101 14 [1,2,0,10,13,11,8,6,0,7,5,4] [] Required := by
  refine advance 6 8 ?_ step405567
  decide +kernel

theorem step352491 : Forces 13 101 14 [1,2,0,10,0,11,8,6,13,7,5,4] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step261321 : Forces 13 101 13 [1,2,0,10,0,11,8,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step352488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352489⟩, True.intro⟩, step352490⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352491⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173262 : Forces 13 101 12 [1,2,0,10,0,11,8,6,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step261321
  decide +kernel

theorem step173263 : Forces 13 101 12 [1,2,0,10,0,0,8,6,11,7,5,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step106865 : Forces 13 101 11 [1,2,0,10,0,0,8,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step173259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173260⟩, True.intro⟩, step173261⟩, step173262⟩, True.intro⟩, True.intro⟩, step173263⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173264 : Forces 13 101 12 [1,2,0,0,10,0,8,6,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step173265 : Forces 13 101 12 [1,2,11,0,10,0,8,6,0,7,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step352492 : Forces 13 101 14 [1,2,0,11,10,0,8,6,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step352493 : Forces 13 101 14 [1,2,13,11,10,0,8,6,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step352494 : Forces 13 101 14 [1,2,0,11,10,13,8,6,0,7,5,4] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step352495 : Forces 13 101 14 [1,2,0,11,10,0,8,6,13,7,5,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step261322 : Forces 13 101 13 [1,2,0,11,10,0,8,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step352492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352493⟩, True.intro⟩, True.intro⟩, step352494⟩, True.intro⟩, True.intro⟩, step352495⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173266 : Forces 13 101 12 [1,2,0,11,10,0,8,6,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step261322
  decide +kernel

theorem step352496 : Forces 13 101 14 [1,2,0,0,10,11,8,6,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step352497 : Forces 13 101 14 [1,2,13,0,10,11,8,6,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step432807 : Forces 13 101 16 [1,2,0,13,10,11,8,6,0,7,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432808 : Forces 13 101 16 [1,2,15,13,10,11,8,6,0,7,5,4] [] Required := by
  refine priced 2 [(2,p 0x4a52)] ?_
  decide +kernel

theorem step432809 : Forces 13 101 16 [1,2,0,13,10,11,8,6,15,7,5,4] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step405568 : Forces 13 101 15 [1,2,0,13,10,11,8,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step432807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432808⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432809⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352498 : Forces 13 101 14 [1,2,0,13,10,11,8,6,0,7,5,4] [] Required := by
  refine advance 6 8 ?_ step405568
  decide +kernel

theorem step352499 : Forces 13 101 14 [1,2,0,0,10,11,8,6,13,7,5,4] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step261323 : Forces 13 101 13 [1,2,0,0,10,11,8,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step352496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352497⟩, step352498⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352499⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173267 : Forces 13 101 12 [1,2,0,0,10,11,8,6,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step261323
  decide +kernel

theorem step173268 : Forces 13 101 12 [1,2,0,0,10,0,8,6,11,7,5,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step106866 : Forces 13 101 11 [1,2,0,0,10,0,8,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step173264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173265⟩, step173266⟩, True.intro⟩, step173267⟩, True.intro⟩, True.intro⟩, step173268⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173269 : Forces 13 101 12 [1,2,0,0,0,10,8,6,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step173270 : Forces 13 101 12 [1,2,11,0,0,10,8,6,0,7,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step352500 : Forces 13 101 14 [1,2,0,11,0,10,8,6,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step352501 : Forces 13 101 14 [1,2,13,11,0,10,8,6,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step352502 : Forces 13 101 14 [1,2,0,11,13,10,8,6,0,7,5,4] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step352503 : Forces 13 101 14 [1,2,0,11,0,10,8,6,13,7,5,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step261324 : Forces 13 101 13 [1,2,0,11,0,10,8,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step352500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352501⟩, True.intro⟩, step352502⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352503⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173271 : Forces 13 101 12 [1,2,0,11,0,10,8,6,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step261324
  decide +kernel

theorem step352504 : Forces 13 101 14 [1,2,0,0,11,10,8,6,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step352505 : Forces 13 101 14 [1,2,13,0,11,10,8,6,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step352506 : Forces 13 101 14 [1,2,0,13,11,10,8,6,0,7,5,4] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step352507 : Forces 13 101 14 [1,2,0,0,11,10,8,6,13,7,5,4] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step261325 : Forces 13 101 13 [1,2,0,0,11,10,8,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step352504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352505⟩, step352506⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352507⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173272 : Forces 13 101 12 [1,2,0,0,11,10,8,6,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step261325
  decide +kernel

theorem step173273 : Forces 13 101 12 [1,2,0,0,0,10,8,6,11,7,5,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step106867 : Forces 13 101 11 [1,2,0,0,0,10,8,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step173269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173270⟩, step173271⟩, step173272⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173273⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106868 : Forces 13 101 11 [1,2,0,0,0,0,8,6,10,7,5,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step55061 : Forces 13 101 10 [1,2,0,0,0,0,8,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step106863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106864⟩, step106865⟩, step106866⟩, step106867⟩, True.intro⟩, True.intro⟩, step106868⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24669 : Forces 13 101 9 [1,2,0,0,0,0,8,6,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step55061
  decide +kernel

theorem step24670 : Forces 13 101 9 [1,2,0,0,0,0,0,6,8,7,5,4] [] Required := by
  refine priced 18 [(1,p 0x4d344f2c518828c2),(1,p 0x4d13cd24418820c2),(1,p 0x44f34b1c318818c2)] ?_
  decide +kernel

theorem step11076 : Forces 13 101 8 [1,2,0,0,0,0,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step24664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24665⟩, step24666⟩, step24667⟩, step24668⟩, step24669⟩, True.intro⟩, step24670⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11077 : Forces 13 101 8 [1,2,0,0,0,0,0,0,6,0,5,4] [7] Required := by
  refine priced 18 [(1,p 0xc98a4994d344f2c518828c2),(1,p 0xc98a4934d13cd24418820c2),(1,p 0x18a51344f34b1c318818c2)] ?_
  decide +kernel

theorem step11078 : Forces 13 101 8 [1,2,7,0,0,0,0,0,6,0,5,4] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

end Pure13L101
