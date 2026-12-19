import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45361 : Forces 13 101 9 [2,1,0,0,0,0,0,7,0,5,6,4] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step45362 : Forces 13 101 9 [2,1,8,0,0,0,0,7,0,5,6,4] [] Required := by
  refine collision 0 3 9 11 11 ?_
  decide +kernel

theorem step93593 : Forces 13 101 10 [2,1,0,8,0,0,0,7,0,5,6,4] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step93594 : Forces 13 101 10 [2,1,9,8,0,0,0,7,0,5,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step93595 : Forces 13 101 10 [2,1,0,8,9,0,0,7,0,5,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98941344731431882c518828c2),(3,p 0x1e318c)] ?_
  decide +kernel

theorem step93596 : Forces 13 101 10 [2,1,0,8,0,9,0,7,0,5,6,4] [] Required := by
  refine priced 10002 [(1667,p 0xc94941120e61a314824418820c2),(3333,p 0x739c294a)] ?_
  decide +kernel

theorem step333486 : Forces 13 101 13 [2,1,0,8,0,0,9,7,0,5,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step333487 : Forces 13 101 13 [2,1,12,8,0,0,9,7,0,5,6,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step396237 : Forces 13 101 14 [2,1,0,8,12,0,9,7,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step396238 : Forces 13 101 14 [2,1,13,8,12,0,9,7,0,5,6,4] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step429188 : Forces 13 101 15 [2,1,0,8,12,13,9,7,0,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429189 : Forces 13 101 15 [2,1,14,8,12,13,9,7,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429190 : Forces 13 101 15 [2,1,0,8,12,13,9,7,14,5,6,4] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step396239 : Forces 13 101 14 [2,1,0,8,12,13,9,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step429188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429189⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429190⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396240 : Forces 13 101 14 [2,1,0,8,12,0,9,7,13,5,6,4] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step333488 : Forces 13 101 13 [2,1,0,8,12,0,9,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step396237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396238⟩, True.intro⟩, True.intro⟩, step396239⟩, True.intro⟩, True.intro⟩, step396240⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396241 : Forces 13 101 14 [2,1,0,8,0,12,9,7,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step396242 : Forces 13 101 14 [2,1,13,8,0,12,9,7,0,5,6,4] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step396243 : Forces 13 101 14 [2,1,0,8,13,12,9,7,0,5,6,4] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step396244 : Forces 13 101 14 [2,1,0,8,0,12,9,7,13,5,6,4] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step333489 : Forces 13 101 13 [2,1,0,8,0,12,9,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step396241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396242⟩, True.intro⟩, step396243⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396244⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333490 : Forces 13 101 13 [2,1,0,8,0,0,9,7,12,5,6,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step238172 : Forces 13 101 12 [2,1,0,8,0,0,9,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step333486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333487⟩, True.intro⟩, step333488⟩, step333489⟩, True.intro⟩, True.intro⟩, step333490⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156566 : Forces 13 101 11 [2,1,0,8,0,0,9,7,0,5,6,4] [] Required := by
  refine advance 9 11 ?_ step238172
  decide +kernel

theorem step93597 : Forces 13 101 10 [2,1,0,8,0,0,9,7,0,5,6,4] [] Required := by
  refine advance 10 12 ?_ step156566
  decide +kernel

theorem step93598 : Forces 13 101 10 [2,1,0,8,0,0,0,7,9,5,6,4] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step45363 : Forces 13 101 9 [2,1,0,8,0,0,0,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step93593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93594⟩, True.intro⟩, step93595⟩, step93596⟩, step93597⟩, True.intro⟩, step93598⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93599 : Forces 13 101 10 [2,1,0,0,8,0,0,7,0,5,6,4] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step93600 : Forces 13 101 10 [2,1,9,0,8,0,0,7,0,5,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step93601 : Forces 13 101 10 [2,1,0,9,8,0,0,7,0,5,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98941344831431882c518828c2),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step333491 : Forces 13 101 13 [2,1,0,0,8,9,0,7,0,5,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step333492 : Forces 13 101 13 [2,1,12,0,8,9,0,7,0,5,6,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step396245 : Forces 13 101 14 [2,1,0,12,8,9,0,7,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step396246 : Forces 13 101 14 [2,1,13,12,8,9,0,7,0,5,6,4] [] Required := by
  refine priced 8 [(1,p 0x32625044839841ca),(2,p 0x39ce)] ?_
  decide +kernel

theorem step396247 : Forces 13 101 14 [2,1,0,12,8,9,13,7,0,5,6,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step396248 : Forces 13 101 14 [2,1,0,12,8,9,0,7,13,5,6,4] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step333493 : Forces 13 101 13 [2,1,0,12,8,9,0,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step396245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396246⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396247⟩, True.intro⟩, step396248⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333494 : Forces 13 101 13 [2,1,0,0,8,9,12,7,0,5,6,4] [] Required := by
  refine priced 3 [(1,p 0xa92940b1c318818c2)] ?_
  decide +kernel

theorem step333495 : Forces 13 101 13 [2,1,0,0,8,9,0,7,12,5,6,4] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step238173 : Forces 13 101 12 [2,1,0,0,8,9,0,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step333491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333492⟩, step333493⟩, True.intro⟩, True.intro⟩, step333494⟩, True.intro⟩, step333495⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156567 : Forces 13 101 11 [2,1,0,0,8,9,0,7,0,5,6,4] [] Required := by
  refine advance 9 11 ?_ step238173
  decide +kernel

theorem step93602 : Forces 13 101 10 [2,1,0,0,8,9,0,7,0,5,6,4] [] Required := by
  refine advance 10 12 ?_ step156567
  decide +kernel

theorem step333496 : Forces 13 101 13 [2,1,0,0,8,0,9,7,0,5,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step333497 : Forces 13 101 13 [2,1,12,0,8,0,9,7,0,5,6,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step396249 : Forces 13 101 14 [2,1,0,12,8,0,9,7,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step396250 : Forces 13 101 14 [2,1,13,12,8,0,9,7,0,5,6,4] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step429191 : Forces 13 101 15 [2,1,0,12,8,13,9,7,0,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429192 : Forces 13 101 15 [2,1,14,12,8,13,9,7,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429193 : Forces 13 101 15 [2,1,0,12,8,13,9,7,14,5,6,4] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step396251 : Forces 13 101 14 [2,1,0,12,8,13,9,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step429191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429193⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396252 : Forces 13 101 14 [2,1,0,12,8,0,9,7,13,5,6,4] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step333498 : Forces 13 101 13 [2,1,0,12,8,0,9,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step396249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396250⟩, True.intro⟩, True.intro⟩, step396251⟩, True.intro⟩, True.intro⟩, step396252⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333499 : Forces 13 101 13 [2,1,0,0,8,12,9,7,0,5,6,4] [] Required := by
  refine priced 3 [(1,p 0xa92940b1c318818c2)] ?_
  decide +kernel

theorem step333500 : Forces 13 101 13 [2,1,0,0,8,0,9,7,12,5,6,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step238174 : Forces 13 101 12 [2,1,0,0,8,0,9,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step333496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333497⟩, step333498⟩, True.intro⟩, step333499⟩, True.intro⟩, True.intro⟩, step333500⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156568 : Forces 13 101 11 [2,1,0,0,8,0,9,7,0,5,6,4] [] Required := by
  refine advance 9 11 ?_ step238174
  decide +kernel

theorem step93603 : Forces 13 101 10 [2,1,0,0,8,0,9,7,0,5,6,4] [] Required := by
  refine advance 10 12 ?_ step156568
  decide +kernel

theorem step93604 : Forces 13 101 10 [2,1,0,0,8,0,0,7,9,5,6,4] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step45364 : Forces 13 101 9 [2,1,0,0,8,0,0,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step93599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93600⟩, step93601⟩, True.intro⟩, step93602⟩, step93603⟩, True.intro⟩, step93604⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93605 : Forces 13 101 10 [2,1,0,0,0,8,0,7,0,5,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step93606 : Forces 13 101 10 [2,1,9,0,0,8,0,7,0,5,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step333501 : Forces 13 101 13 [2,1,0,9,0,8,0,7,0,5,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step333502 : Forces 13 101 13 [2,1,12,9,0,8,0,7,0,5,6,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step396253 : Forces 13 101 14 [2,1,0,9,12,8,0,7,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step396254 : Forces 13 101 14 [2,1,13,9,12,8,0,7,0,5,6,4] [] Required := by
  refine priced 8 [(1,p 0x32625044839841ca),(2,p 0x39ce)] ?_
  decide +kernel

theorem step396255 : Forces 13 101 14 [2,1,0,9,12,8,13,7,0,5,6,4] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step396256 : Forces 13 101 14 [2,1,0,9,12,8,0,7,13,5,6,4] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step333503 : Forces 13 101 13 [2,1,0,9,12,8,0,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step396253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396254⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396255⟩, True.intro⟩, step396256⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396257 : Forces 13 101 14 [2,1,0,9,0,8,12,7,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step396258 : Forces 13 101 14 [2,1,13,9,0,8,12,7,0,5,6,4] [] Required := by
  refine priced 5 [(1,p 0x1925281a3148)] ?_
  decide +kernel

theorem step429194 : Forces 13 101 15 [2,1,0,9,13,8,12,7,0,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429195 : Forces 13 101 15 [2,1,14,9,13,8,12,7,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429196 : Forces 13 101 15 [2,1,0,9,13,8,12,7,14,5,6,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step396259 : Forces 13 101 14 [2,1,0,9,13,8,12,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step429194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429196⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396260 : Forces 13 101 14 [2,1,0,9,0,8,12,7,13,5,6,4] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step333504 : Forces 13 101 13 [2,1,0,9,0,8,12,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step396257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396258⟩, True.intro⟩, step396259⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396260⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333505 : Forces 13 101 13 [2,1,0,9,0,8,0,7,12,5,6,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step238175 : Forces 13 101 12 [2,1,0,9,0,8,0,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step333501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333502⟩, True.intro⟩, step333503⟩, True.intro⟩, step333504⟩, True.intro⟩, step333505⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156569 : Forces 13 101 11 [2,1,0,9,0,8,0,7,0,5,6,4] [] Required := by
  refine advance 9 11 ?_ step238175
  decide +kernel

theorem step93607 : Forces 13 101 10 [2,1,0,9,0,8,0,7,0,5,6,4] [] Required := by
  refine advance 10 12 ?_ step156569
  decide +kernel

theorem step333506 : Forces 13 101 13 [2,1,0,0,9,8,0,7,0,5,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step333507 : Forces 13 101 13 [2,1,12,0,9,8,0,7,0,5,6,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step396261 : Forces 13 101 14 [2,1,0,12,9,8,0,7,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step396262 : Forces 13 101 14 [2,1,13,12,9,8,0,7,0,5,6,4] [] Required := by
  refine priced 8 [(1,p 0x32625044839841ca),(2,p 0x39ce)] ?_
  decide +kernel

theorem step396263 : Forces 13 101 14 [2,1,0,12,9,8,13,7,0,5,6,4] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step396264 : Forces 13 101 14 [2,1,0,12,9,8,0,7,13,5,6,4] [] Required := by
  refine priced 3 [(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step333508 : Forces 13 101 13 [2,1,0,12,9,8,0,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step396261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396262⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396263⟩, True.intro⟩, step396264⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333509 : Forces 13 101 13 [2,1,0,0,9,8,12,7,0,5,6,4] [] Required := by
  refine priced 3 [(1,p 0xa92940b1c318818c2)] ?_
  decide +kernel

theorem step333510 : Forces 13 101 13 [2,1,0,0,9,8,0,7,12,5,6,4] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step238176 : Forces 13 101 12 [2,1,0,0,9,8,0,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step333506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333507⟩, step333508⟩, True.intro⟩, True.intro⟩, step333509⟩, True.intro⟩, step333510⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156570 : Forces 13 101 11 [2,1,0,0,9,8,0,7,0,5,6,4] [] Required := by
  refine advance 9 11 ?_ step238176
  decide +kernel

theorem step93608 : Forces 13 101 10 [2,1,0,0,9,8,0,7,0,5,6,4] [] Required := by
  refine advance 10 12 ?_ step156570
  decide +kernel

theorem step93609 : Forces 13 101 10 [2,1,0,0,0,8,9,7,0,5,6,4] [] Required := by
  refine priced 9999 [(769,p 0x64b4a04a4e3cd24418820c2),(769,p 0x2a4a5034b1c318818c2),(1539,p 0x25291648e18c4),(2308,p 0x162108)] ?_
  decide +kernel

theorem step93610 : Forces 13 101 10 [2,1,0,0,0,8,0,7,9,5,6,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step45365 : Forces 13 101 9 [2,1,0,0,0,8,0,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step93605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93606⟩, step93607⟩, step93608⟩, True.intro⟩, step93609⟩, True.intro⟩, step93610⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45366 : Forces 13 101 9 [2,1,0,0,0,0,8,7,0,5,6,4] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step45367 : Forces 13 101 9 [2,1,0,0,0,0,0,7,8,5,6,4] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step20030 : Forces 13 101 8 [2,1,0,0,0,0,0,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step45361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45362⟩, step45363⟩, step45364⟩, step45365⟩, step45366⟩, True.intro⟩, step45367⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20031 : Forces 13 101 8 [2,1,0,0,0,0,0,0,7,5,6,4] [] Required := by
  refine priced 9999 [(588,p 0x1955144f2c518820c2),(588,p 0x154513cd24418820c2),(589,p 0x1144f34b1c318818c2)] ?_
  decide +kernel

theorem step9038 : Forces 13 101 7 [2,1,0,0,0,0,0,0,0,0,5,4] [6] Required := by
  refine priced 18 [(1,p 0x196594d344f2c518828c2),(1,p 0x196534d13cd24418820c2),(1,p 0x194d344f34b1c318818c2)] ?_
  decide +kernel

theorem step9039 : Forces 13 101 7 [2,1,6,0,0,0,0,0,0,0,5,4] [] Required := by
  refine collision 0 3 10 12 9 ?_
  decide +kernel

theorem step20032 : Forces 13 101 8 [2,1,0,6,0,0,0,0,0,0,5,4] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca69a239482c518828c2),(1,p 0xcb29a689e314824418820c2),(1,p 0xca69a279a29481c318818c2)] ?_
  decide +kernel

theorem step20033 : Forces 13 101 8 [2,1,7,6,0,0,0,0,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x6596534d11ca40a51852882942),(1,p 0xcb29a689e3148),(1,p 0xca69a279a2948)] ?_
  decide +kernel

theorem step20034 : Forces 13 101 8 [2,1,0,6,7,0,0,0,0,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x6595d344831439882c518828c2),(1,p 0xaa689e318c)] ?_
  decide +kernel

end Pure13L101
