import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step132106 : Forces 13 101 11 [1,3,0,0,0,8,0,6,0,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step132107 : Forces 13 101 11 [1,3,10,0,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step208218 : Forces 13 101 12 [1,3,0,10,0,8,0,6,0,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step208219 : Forces 13 101 12 [1,3,11,10,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step300398 : Forces 13 101 13 [1,3,0,10,11,8,0,6,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step300399 : Forces 13 101 13 [1,3,12,10,11,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step375546 : Forces 13 101 14 [1,3,0,10,11,8,12,6,0,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step375547 : Forces 13 101 14 [1,3,13,10,11,8,12,6,0,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step375548 : Forces 13 101 14 [1,3,0,10,11,8,12,6,13,9,5,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step300400 : Forces 13 101 13 [1,3,0,10,11,8,12,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step375546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375547⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375548⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300401 : Forces 13 101 13 [1,3,0,10,11,8,0,6,12,9,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step208220 : Forces 13 101 12 [1,3,0,10,11,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step300398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300399⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300400⟩, True.intro⟩, step300401⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300402 : Forces 13 101 13 [1,3,0,10,0,8,11,6,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step300403 : Forces 13 101 13 [1,3,12,10,0,8,11,6,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step375549 : Forces 13 101 14 [1,3,0,10,12,8,11,6,0,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step375550 : Forces 13 101 14 [1,3,13,10,12,8,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step375551 : Forces 13 101 14 [1,3,0,10,12,8,11,6,13,9,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step300404 : Forces 13 101 13 [1,3,0,10,12,8,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step375549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375551⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375552 : Forces 13 101 14 [1,3,0,10,0,8,11,6,12,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step375553 : Forces 13 101 14 [1,3,13,10,0,8,11,6,12,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step375554 : Forces 13 101 14 [1,3,0,10,13,8,11,6,12,9,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step300405 : Forces 13 101 13 [1,3,0,10,0,8,11,6,12,9,5,2] [] Required := by
  refine splitGap ?_ step375552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375553⟩, True.intro⟩, step375554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208221 : Forces 13 101 12 [1,3,0,10,0,8,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step300402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300403⟩, True.intro⟩, step300404⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300405⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300406 : Forces 13 101 13 [1,3,0,10,0,8,0,6,11,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step300407 : Forces 13 101 13 [1,3,12,10,0,8,0,6,11,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step300408 : Forces 13 101 13 [1,3,0,10,12,8,0,6,11,9,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step300409 : Forces 13 101 13 [1,3,0,10,0,8,12,6,11,9,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step208222 : Forces 13 101 12 [1,3,0,10,0,8,0,6,11,9,5,2] [] Required := by
  refine splitGap ?_ step300406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300407⟩, True.intro⟩, step300408⟩, True.intro⟩, step300409⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132108 : Forces 13 101 11 [1,3,0,10,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step208218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208219⟩, True.intro⟩, step208220⟩, True.intro⟩, step208221⟩, True.intro⟩, step208222⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208223 : Forces 13 101 12 [1,3,0,0,10,8,0,6,0,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step208224 : Forces 13 101 12 [1,3,11,0,10,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step300410 : Forces 13 101 13 [1,3,0,11,10,8,0,6,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step300411 : Forces 13 101 13 [1,3,12,11,10,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step300412 : Forces 13 101 13 [1,3,0,11,10,8,12,6,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step300413 : Forces 13 101 13 [1,3,0,11,10,8,0,6,12,9,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step208225 : Forces 13 101 12 [1,3,0,11,10,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step300410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300411⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300412⟩, True.intro⟩, step300413⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300414 : Forces 13 101 13 [1,3,0,0,10,8,11,6,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step300415 : Forces 13 101 13 [1,3,12,0,10,8,11,6,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step375555 : Forces 13 101 14 [1,3,0,12,10,8,11,6,0,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step375556 : Forces 13 101 14 [1,3,13,12,10,8,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step375557 : Forces 13 101 14 [1,3,0,12,10,8,11,6,13,9,5,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step300416 : Forces 13 101 13 [1,3,0,12,10,8,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step375555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375556⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375557⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300417 : Forces 13 101 13 [1,3,0,0,10,8,11,6,12,9,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step208226 : Forces 13 101 12 [1,3,0,0,10,8,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step300414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300415⟩, step300416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300417⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300418 : Forces 13 101 13 [1,3,0,0,10,8,0,6,11,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step300419 : Forces 13 101 13 [1,3,12,0,10,8,0,6,11,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step375558 : Forces 13 101 14 [1,3,0,12,10,8,0,6,11,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step375559 : Forces 13 101 14 [1,3,13,12,10,8,0,6,11,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step375560 : Forces 13 101 14 [1,3,0,12,10,8,13,6,11,9,5,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step300420 : Forces 13 101 13 [1,3,0,12,10,8,0,6,11,9,5,2] [] Required := by
  refine splitGap ?_ step375558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375559⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375560⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300421 : Forces 13 101 13 [1,3,0,0,10,8,12,6,11,9,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step208227 : Forces 13 101 12 [1,3,0,0,10,8,0,6,11,9,5,2] [] Required := by
  refine splitGap ?_ step300418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300419⟩, step300420⟩, True.intro⟩, True.intro⟩, step300421⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132109 : Forces 13 101 11 [1,3,0,0,10,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step208223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208224⟩, step208225⟩, True.intro⟩, True.intro⟩, step208226⟩, True.intro⟩, step208227⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132110 : Forces 13 101 11 [1,3,0,0,0,8,10,6,0,9,5,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step132111 : Forces 13 101 11 [1,3,0,0,0,8,0,6,10,9,5,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step72648 : Forces 13 101 10 [1,3,0,0,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step132106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132107⟩, step132108⟩, step132109⟩, True.intro⟩, step132110⟩, True.intro⟩, step132111⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72649 : Forces 13 101 10 [1,3,0,0,0,0,8,6,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step72650 : Forces 13 101 10 [1,3,9,0,0,0,8,6,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5494a46962108)] ?_
  decide +kernel

theorem step132112 : Forces 13 101 11 [1,3,0,9,0,0,8,6,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step132113 : Forces 13 101 11 [1,3,10,9,0,0,8,6,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step208228 : Forces 13 101 12 [1,3,0,9,10,0,8,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step208229 : Forces 13 101 12 [1,3,11,9,10,0,8,6,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step208230 : Forces 13 101 12 [1,3,0,9,10,11,8,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step300422 : Forces 13 101 13 [1,3,0,9,10,0,8,6,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step300423 : Forces 13 101 13 [1,3,12,9,10,0,8,6,11,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step375561 : Forces 13 101 14 [1,3,0,9,10,12,8,6,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375562 : Forces 13 101 14 [1,3,13,9,10,12,8,6,11,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step375563 : Forces 13 101 14 [1,3,0,9,10,12,8,6,11,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step300424 : Forces 13 101 13 [1,3,0,9,10,12,8,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step375561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375562⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300425 : Forces 13 101 13 [1,3,0,9,10,0,8,6,11,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step208231 : Forces 13 101 12 [1,3,0,9,10,0,8,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step300422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300423⟩, True.intro⟩, True.intro⟩, step300424⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300426 : Forces 13 101 13 [1,3,0,9,10,0,8,6,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step300427 : Forces 13 101 13 [1,3,12,9,10,0,8,6,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step375564 : Forces 13 101 14 [1,3,0,9,10,12,8,6,0,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step375565 : Forces 13 101 14 [1,3,13,9,10,12,8,6,0,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step375566 : Forces 13 101 14 [1,3,0,9,10,12,8,6,13,11,5,2] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step300428 : Forces 13 101 13 [1,3,0,9,10,12,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step375564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375565⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375566⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300429 : Forces 13 101 13 [1,3,0,9,10,0,8,6,12,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step208232 : Forces 13 101 12 [1,3,0,9,10,0,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step300426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300427⟩, True.intro⟩, True.intro⟩, step300428⟩, True.intro⟩, True.intro⟩, step300429⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132114 : Forces 13 101 11 [1,3,0,9,10,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step208228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208229⟩, True.intro⟩, True.intro⟩, step208230⟩, True.intro⟩, True.intro⟩, step208231⟩, step208232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208233 : Forces 13 101 12 [1,3,0,9,0,10,8,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step208234 : Forces 13 101 12 [1,3,11,9,0,10,8,6,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step300430 : Forces 13 101 13 [1,3,0,9,11,10,8,6,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step300431 : Forces 13 101 13 [1,3,12,9,11,10,8,6,0,0,5,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step300432 : Forces 13 101 13 [1,3,0,9,11,10,8,6,12,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step375567 : Forces 13 101 14 [1,3,0,9,11,10,8,6,0,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step375568 : Forces 13 101 14 [1,3,13,9,11,10,8,6,0,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step375569 : Forces 13 101 14 [1,3,0,9,11,10,8,6,13,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step300433 : Forces 13 101 13 [1,3,0,9,11,10,8,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step375567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375568⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375569⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208235 : Forces 13 101 12 [1,3,0,9,11,10,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step300430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300431⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300432⟩, step300433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300434 : Forces 13 101 13 [1,3,0,9,0,10,8,6,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step300435 : Forces 13 101 13 [1,3,12,9,0,10,8,6,11,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step375570 : Forces 13 101 14 [1,3,0,9,12,10,8,6,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375571 : Forces 13 101 14 [1,3,13,9,12,10,8,6,11,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step375572 : Forces 13 101 14 [1,3,0,9,12,10,8,6,11,13,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step300436 : Forces 13 101 13 [1,3,0,9,12,10,8,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step375570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375571⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300437 : Forces 13 101 13 [1,3,0,9,0,10,8,6,11,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step208236 : Forces 13 101 12 [1,3,0,9,0,10,8,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step300434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300435⟩, True.intro⟩, step300436⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208237 : Forces 13 101 12 [1,3,0,9,0,10,8,6,0,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step132115 : Forces 13 101 11 [1,3,0,9,0,10,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step208233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208234⟩, True.intro⟩, step208235⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208236⟩, step208237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208238 : Forces 13 101 12 [1,3,0,9,0,0,8,6,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step208239 : Forces 13 101 12 [1,3,11,9,0,0,8,6,10,0,5,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step300438 : Forces 13 101 13 [1,3,0,9,11,0,8,6,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step300439 : Forces 13 101 13 [1,3,12,9,11,0,8,6,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step300440 : Forces 13 101 13 [1,3,0,9,11,12,8,6,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step375573 : Forces 13 101 14 [1,3,0,9,11,0,8,6,10,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step375574 : Forces 13 101 14 [1,3,13,9,11,0,8,6,10,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step375575 : Forces 13 101 14 [1,3,0,9,11,13,8,6,10,12,5,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step300441 : Forces 13 101 13 [1,3,0,9,11,0,8,6,10,12,5,2] [] Required := by
  refine splitGap ?_ step375573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375574⟩, True.intro⟩, True.intro⟩, step375575⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208240 : Forces 13 101 12 [1,3,0,9,11,0,8,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step300438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300439⟩, True.intro⟩, True.intro⟩, step300440⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300442 : Forces 13 101 13 [1,3,0,9,0,11,8,6,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step300443 : Forces 13 101 13 [1,3,12,9,0,11,8,6,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step375576 : Forces 13 101 14 [1,3,0,9,12,11,8,6,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375577 : Forces 13 101 14 [1,3,13,9,12,11,8,6,10,0,5,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step375578 : Forces 13 101 14 [1,3,0,9,12,11,8,6,10,13,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step300444 : Forces 13 101 13 [1,3,0,9,12,11,8,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step375576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375577⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300445 : Forces 13 101 13 [1,3,0,9,0,11,8,6,10,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step208241 : Forces 13 101 12 [1,3,0,9,0,11,8,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step300442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300443⟩, True.intro⟩, step300444⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208242 : Forces 13 101 12 [1,3,0,9,0,0,8,6,10,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step132116 : Forces 13 101 11 [1,3,0,9,0,0,8,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step208238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208239⟩, True.intro⟩, step208240⟩, step208241⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208243 : Forces 13 101 12 [1,3,0,9,0,0,8,6,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step208244 : Forces 13 101 12 [1,3,11,9,0,0,8,6,0,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step300446 : Forces 13 101 13 [1,3,0,9,11,0,8,6,0,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step300447 : Forces 13 101 13 [1,3,12,9,11,0,8,6,0,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step300448 : Forces 13 101 13 [1,3,0,9,11,12,8,6,0,10,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step375579 : Forces 13 101 14 [1,3,0,9,11,0,8,6,12,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step375580 : Forces 13 101 14 [1,3,13,9,11,0,8,6,12,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step375581 : Forces 13 101 14 [1,3,0,9,11,13,8,6,12,10,5,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step300449 : Forces 13 101 13 [1,3,0,9,11,0,8,6,12,10,5,2] [] Required := by
  refine splitGap ?_ step375579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375580⟩, True.intro⟩, True.intro⟩, step375581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208245 : Forces 13 101 12 [1,3,0,9,11,0,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step300446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300447⟩, True.intro⟩, True.intro⟩, step300448⟩, True.intro⟩, True.intro⟩, step300449⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300450 : Forces 13 101 13 [1,3,0,9,0,11,8,6,0,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step300451 : Forces 13 101 13 [1,3,12,9,0,11,8,6,0,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step375582 : Forces 13 101 14 [1,3,0,9,12,11,8,6,0,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step375583 : Forces 13 101 14 [1,3,13,9,12,11,8,6,0,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step375584 : Forces 13 101 14 [1,3,0,9,12,11,8,6,13,10,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step300452 : Forces 13 101 13 [1,3,0,9,12,11,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step375582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375583⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375584⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375585 : Forces 13 101 14 [1,3,0,9,0,11,8,6,12,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step375586 : Forces 13 101 14 [1,3,13,9,0,11,8,6,12,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step375587 : Forces 13 101 14 [1,3,0,9,13,11,8,6,12,10,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step300453 : Forces 13 101 13 [1,3,0,9,0,11,8,6,12,10,5,2] [] Required := by
  refine splitGap ?_ step375585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375586⟩, True.intro⟩, step375587⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208246 : Forces 13 101 12 [1,3,0,9,0,11,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step300450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300451⟩, True.intro⟩, step300452⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300453⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208247 : Forces 13 101 12 [1,3,0,9,0,0,8,6,11,10,5,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step132117 : Forces 13 101 11 [1,3,0,9,0,0,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step208243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208244⟩, True.intro⟩, step208245⟩, step208246⟩, True.intro⟩, True.intro⟩, step208247⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72651 : Forces 13 101 10 [1,3,0,9,0,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step132112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132113⟩, True.intro⟩, step132114⟩, step132115⟩, True.intro⟩, True.intro⟩, step132116⟩, step132117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132118 : Forces 13 101 11 [1,3,0,0,9,0,8,6,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step132119 : Forces 13 101 11 [1,3,10,0,9,0,8,6,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step208248 : Forces 13 101 12 [1,3,0,10,9,0,8,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step208249 : Forces 13 101 12 [1,3,11,10,9,0,8,6,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step208250 : Forces 13 101 12 [1,3,0,10,9,11,8,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step300454 : Forces 13 101 13 [1,3,0,10,9,0,8,6,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step300455 : Forces 13 101 13 [1,3,12,10,9,0,8,6,11,0,5,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step375588 : Forces 13 101 14 [1,3,0,10,9,12,8,6,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375589 : Forces 13 101 14 [1,3,13,10,9,12,8,6,11,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step375590 : Forces 13 101 14 [1,3,0,10,9,12,8,6,11,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step300456 : Forces 13 101 13 [1,3,0,10,9,12,8,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step375588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300457 : Forces 13 101 13 [1,3,0,10,9,0,8,6,11,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step208251 : Forces 13 101 12 [1,3,0,10,9,0,8,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step300454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300455⟩, True.intro⟩, True.intro⟩, step300456⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300458 : Forces 13 101 13 [1,3,0,10,9,0,8,6,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step300459 : Forces 13 101 13 [1,3,12,10,9,0,8,6,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step375591 : Forces 13 101 14 [1,3,0,10,9,12,8,6,0,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step375592 : Forces 13 101 14 [1,3,13,10,9,12,8,6,0,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step375593 : Forces 13 101 14 [1,3,0,10,9,12,8,6,13,11,5,2] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step300460 : Forces 13 101 13 [1,3,0,10,9,12,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step375591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375592⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300461 : Forces 13 101 13 [1,3,0,10,9,0,8,6,12,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step208252 : Forces 13 101 12 [1,3,0,10,9,0,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step300458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300459⟩, True.intro⟩, True.intro⟩, step300460⟩, True.intro⟩, True.intro⟩, step300461⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132120 : Forces 13 101 11 [1,3,0,10,9,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step208248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208249⟩, True.intro⟩, True.intro⟩, step208250⟩, True.intro⟩, True.intro⟩, step208251⟩, step208252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208253 : Forces 13 101 12 [1,3,0,0,9,10,8,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step208254 : Forces 13 101 12 [1,3,11,0,9,10,8,6,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step300462 : Forces 13 101 13 [1,3,0,11,9,10,8,6,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step300463 : Forces 13 101 13 [1,3,12,11,9,10,8,6,0,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step300464 : Forces 13 101 13 [1,3,0,11,9,10,8,6,12,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step300465 : Forces 13 101 13 [1,3,0,11,9,10,8,6,0,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step208255 : Forces 13 101 12 [1,3,0,11,9,10,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step300462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300463⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300464⟩, step300465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300466 : Forces 13 101 13 [1,3,0,0,9,10,8,6,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step375594 : Forces 13 101 14 [1,3,12,0,9,10,8,6,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step375595 : Forces 13 101 14 [1,3,12,13,9,10,8,6,11,0,5,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step375596 : Forces 13 101 14 [1,3,12,0,9,10,8,6,11,13,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step300467 : Forces 13 101 13 [1,3,12,0,9,10,8,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step375594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step375595⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375597 : Forces 13 101 14 [1,3,0,12,9,10,8,6,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375598 : Forces 13 101 14 [1,3,13,12,9,10,8,6,11,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step375599 : Forces 13 101 14 [1,3,0,12,9,10,8,6,11,13,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step300468 : Forces 13 101 13 [1,3,0,12,9,10,8,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step375597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375598⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300469 : Forces 13 101 13 [1,3,0,0,9,10,8,6,11,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step208256 : Forces 13 101 12 [1,3,0,0,9,10,8,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step300466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300467⟩, step300468⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208257 : Forces 13 101 12 [1,3,0,0,9,10,8,6,0,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step132121 : Forces 13 101 11 [1,3,0,0,9,10,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step208253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208254⟩, step208255⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208256⟩, step208257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208258 : Forces 13 101 12 [1,3,0,0,9,0,8,6,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step208259 : Forces 13 101 12 [1,3,11,0,9,0,8,6,10,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step300470 : Forces 13 101 13 [1,3,0,11,9,0,8,6,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step300471 : Forces 13 101 13 [1,3,12,11,9,0,8,6,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step300472 : Forces 13 101 13 [1,3,0,11,9,12,8,6,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step375600 : Forces 13 101 14 [1,3,0,11,9,0,8,6,10,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step375601 : Forces 13 101 14 [1,3,13,11,9,0,8,6,10,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step375602 : Forces 13 101 14 [1,3,0,11,9,13,8,6,10,12,5,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step300473 : Forces 13 101 13 [1,3,0,11,9,0,8,6,10,12,5,2] [] Required := by
  refine splitGap ?_ step375600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375601⟩, True.intro⟩, True.intro⟩, step375602⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208260 : Forces 13 101 12 [1,3,0,11,9,0,8,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step300470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300471⟩, True.intro⟩, True.intro⟩, step300472⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300474 : Forces 13 101 13 [1,3,0,0,9,11,8,6,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step300475 : Forces 13 101 13 [1,3,12,0,9,11,8,6,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step375603 : Forces 13 101 14 [1,3,0,12,9,11,8,6,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375604 : Forces 13 101 14 [1,3,13,12,9,11,8,6,10,0,5,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step375605 : Forces 13 101 14 [1,3,0,12,9,11,8,6,10,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step300476 : Forces 13 101 13 [1,3,0,12,9,11,8,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step375603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375604⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300477 : Forces 13 101 13 [1,3,0,0,9,11,8,6,10,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step208261 : Forces 13 101 12 [1,3,0,0,9,11,8,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step300474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300475⟩, step300476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208262 : Forces 13 101 12 [1,3,0,0,9,0,8,6,10,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step132122 : Forces 13 101 11 [1,3,0,0,9,0,8,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step208258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208259⟩, step208260⟩, True.intro⟩, step208261⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208263 : Forces 13 101 12 [1,3,0,0,9,0,8,6,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step208264 : Forces 13 101 12 [1,3,11,0,9,0,8,6,0,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step300478 : Forces 13 101 13 [1,3,0,11,9,0,8,6,0,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step300479 : Forces 13 101 13 [1,3,12,11,9,0,8,6,0,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step300480 : Forces 13 101 13 [1,3,0,11,9,12,8,6,0,10,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step375606 : Forces 13 101 14 [1,3,0,11,9,0,8,6,12,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step375607 : Forces 13 101 14 [1,3,13,11,9,0,8,6,12,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step375608 : Forces 13 101 14 [1,3,0,11,9,13,8,6,12,10,5,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step300481 : Forces 13 101 13 [1,3,0,11,9,0,8,6,12,10,5,2] [] Required := by
  refine splitGap ?_ step375606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375607⟩, True.intro⟩, True.intro⟩, step375608⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208265 : Forces 13 101 12 [1,3,0,11,9,0,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step300478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300479⟩, True.intro⟩, True.intro⟩, step300480⟩, True.intro⟩, True.intro⟩, step300481⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300482 : Forces 13 101 13 [1,3,0,0,9,11,8,6,0,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step300483 : Forces 13 101 13 [1,3,12,0,9,11,8,6,0,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step375609 : Forces 13 101 14 [1,3,0,12,9,11,8,6,0,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step375610 : Forces 13 101 14 [1,3,13,12,9,11,8,6,0,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step375611 : Forces 13 101 14 [1,3,0,12,9,11,8,6,13,10,5,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step300484 : Forces 13 101 13 [1,3,0,12,9,11,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step375609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375611⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300485 : Forces 13 101 13 [1,3,0,0,9,11,8,6,12,10,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step208266 : Forces 13 101 12 [1,3,0,0,9,11,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step300482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300483⟩, step300484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300485⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208267 : Forces 13 101 12 [1,3,0,0,9,0,8,6,11,10,5,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step132123 : Forces 13 101 11 [1,3,0,0,9,0,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step208263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208264⟩, step208265⟩, True.intro⟩, step208266⟩, True.intro⟩, True.intro⟩, step208267⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72652 : Forces 13 101 10 [1,3,0,0,9,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step132118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132119⟩, step132120⟩, True.intro⟩, step132121⟩, True.intro⟩, True.intro⟩, step132122⟩, step132123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132124 : Forces 13 101 11 [1,3,0,0,0,9,8,6,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step132125 : Forces 13 101 11 [1,3,10,0,0,9,8,6,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step208268 : Forces 13 101 12 [1,3,0,10,0,9,8,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step208269 : Forces 13 101 12 [1,3,11,10,0,9,8,6,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step300486 : Forces 13 101 13 [1,3,0,10,11,9,8,6,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step375612 : Forces 13 101 14 [1,3,12,10,11,9,8,6,0,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c),(1,p 0x196494a04a4e),(1,p 0xca64a50)] ?_
  decide +kernel

theorem step375613 : Forces 13 101 14 [1,3,12,10,11,9,8,6,13,0,5,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step375614 : Forces 13 101 14 [1,3,12,10,11,9,8,6,0,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step300487 : Forces 13 101 13 [1,3,12,10,11,9,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step375612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375613⟩, step375614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375615 : Forces 13 101 14 [1,3,0,10,11,9,8,6,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375616 : Forces 13 101 14 [1,3,13,10,11,9,8,6,12,0,5,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step375617 : Forces 13 101 14 [1,3,0,10,11,9,8,6,12,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step300488 : Forces 13 101 13 [1,3,0,10,11,9,8,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step375615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300489 : Forces 13 101 13 [1,3,0,10,11,9,8,6,0,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step208270 : Forces 13 101 12 [1,3,0,10,11,9,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step300486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300487⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300488⟩, step300489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208271 : Forces 13 101 12 [1,3,0,10,0,9,8,6,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step300490 : Forces 13 101 13 [1,3,0,10,0,9,8,6,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step300491 : Forces 13 101 13 [1,3,12,10,0,9,8,6,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step375618 : Forces 13 101 14 [1,3,0,10,12,9,8,6,0,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step375619 : Forces 13 101 14 [1,3,13,10,12,9,8,6,0,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step375620 : Forces 13 101 14 [1,3,0,10,12,9,8,6,13,11,5,2] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step300492 : Forces 13 101 13 [1,3,0,10,12,9,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step375618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375619⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375620⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300493 : Forces 13 101 13 [1,3,0,10,0,9,8,6,12,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step208272 : Forces 13 101 12 [1,3,0,10,0,9,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step300490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300491⟩, True.intro⟩, step300492⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300493⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132126 : Forces 13 101 11 [1,3,0,10,0,9,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step208268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208269⟩, True.intro⟩, step208270⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208271⟩, step208272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208273 : Forces 13 101 12 [1,3,0,0,10,9,8,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step208274 : Forces 13 101 12 [1,3,11,0,10,9,8,6,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step300494 : Forces 13 101 13 [1,3,0,11,10,9,8,6,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step300495 : Forces 13 101 13 [1,3,12,11,10,9,8,6,0,0,5,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step375621 : Forces 13 101 14 [1,3,0,11,10,9,8,6,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375622 : Forces 13 101 14 [1,3,13,11,10,9,8,6,12,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step375623 : Forces 13 101 14 [1,3,0,11,10,9,8,6,12,13,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step300496 : Forces 13 101 13 [1,3,0,11,10,9,8,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step375621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375622⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300497 : Forces 13 101 13 [1,3,0,11,10,9,8,6,0,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step208275 : Forces 13 101 12 [1,3,0,11,10,9,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step300494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300495⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300496⟩, step300497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208276 : Forces 13 101 12 [1,3,0,0,10,9,8,6,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step300498 : Forces 13 101 13 [1,3,0,0,10,9,8,6,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step300499 : Forces 13 101 13 [1,3,12,0,10,9,8,6,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step375624 : Forces 13 101 14 [1,3,0,12,10,9,8,6,0,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step375625 : Forces 13 101 14 [1,3,13,12,10,9,8,6,0,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step375626 : Forces 13 101 14 [1,3,0,12,10,9,8,6,13,11,5,2] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step300500 : Forces 13 101 13 [1,3,0,12,10,9,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step375624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375625⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375626⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300501 : Forces 13 101 13 [1,3,0,0,10,9,8,6,12,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step208277 : Forces 13 101 12 [1,3,0,0,10,9,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step300498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300499⟩, step300500⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300501⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132127 : Forces 13 101 11 [1,3,0,0,10,9,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step208273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208274⟩, step208275⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208276⟩, step208277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208278 : Forces 13 101 12 [1,3,0,0,0,9,8,6,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step208279 : Forces 13 101 12 [1,3,11,0,0,9,8,6,10,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step300502 : Forces 13 101 13 [1,3,0,11,0,9,8,6,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step300503 : Forces 13 101 13 [1,3,12,11,0,9,8,6,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step300504 : Forces 13 101 13 [1,3,0,11,12,9,8,6,10,0,5,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step300505 : Forces 13 101 13 [1,3,0,11,0,9,8,6,10,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step208280 : Forces 13 101 12 [1,3,0,11,0,9,8,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step300502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300503⟩, True.intro⟩, step300504⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300506 : Forces 13 101 13 [1,3,0,0,11,9,8,6,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step300507 : Forces 13 101 13 [1,3,12,0,11,9,8,6,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step300508 : Forces 13 101 13 [1,3,0,12,11,9,8,6,10,0,5,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step300509 : Forces 13 101 13 [1,3,0,0,11,9,8,6,10,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step208281 : Forces 13 101 12 [1,3,0,0,11,9,8,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step300506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300507⟩, step300508⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208282 : Forces 13 101 12 [1,3,0,0,0,9,8,6,10,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step132128 : Forces 13 101 11 [1,3,0,0,0,9,8,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step208278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208279⟩, step208280⟩, step208281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132129 : Forces 13 101 11 [1,3,0,0,0,9,8,6,0,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step72653 : Forces 13 101 10 [1,3,0,0,0,9,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step132124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132125⟩, step132126⟩, step132127⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132128⟩, step132129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132130 : Forces 13 101 11 [1,3,0,0,0,0,8,6,9,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step132131 : Forces 13 101 11 [1,3,10,0,0,0,8,6,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step208283 : Forces 13 101 12 [1,3,0,10,0,0,8,6,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step208284 : Forces 13 101 12 [1,3,11,10,0,0,8,6,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step300510 : Forces 13 101 13 [1,3,0,10,11,0,8,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step300511 : Forces 13 101 13 [1,3,12,10,11,0,8,6,9,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step300512 : Forces 13 101 13 [1,3,0,10,11,12,8,6,9,0,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step300513 : Forces 13 101 13 [1,3,0,10,11,0,8,6,9,12,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step208285 : Forces 13 101 12 [1,3,0,10,11,0,8,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step300510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300511⟩, True.intro⟩, True.intro⟩, step300512⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300514 : Forces 13 101 13 [1,3,0,10,0,11,8,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step300515 : Forces 13 101 13 [1,3,12,10,0,11,8,6,9,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step300516 : Forces 13 101 13 [1,3,0,10,12,11,8,6,9,0,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step300517 : Forces 13 101 13 [1,3,0,10,0,11,8,6,9,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step208286 : Forces 13 101 12 [1,3,0,10,0,11,8,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step300514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300515⟩, True.intro⟩, step300516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208287 : Forces 13 101 12 [1,3,0,10,0,0,8,6,9,11,5,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step132132 : Forces 13 101 11 [1,3,0,10,0,0,8,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step208283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208284⟩, True.intro⟩, step208285⟩, step208286⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208288 : Forces 13 101 12 [1,3,0,0,10,0,8,6,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step208289 : Forces 13 101 12 [1,3,11,0,10,0,8,6,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step300518 : Forces 13 101 13 [1,3,0,11,10,0,8,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step300519 : Forces 13 101 13 [1,3,12,11,10,0,8,6,9,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step375627 : Forces 13 101 14 [1,3,0,11,10,12,8,6,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step450633 : Forces 13 101 19 [1,3,13,11,10,12,8,6,9,0,5,2] [18] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step450634 : Forces 13 101 19 [1,3,13,11,10,12,8,6,9,18,5,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step449761 : Forces 13 101 18 [1,3,13,11,10,12,8,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step450633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step446298 : Forces 13 101 17 [1,3,13,11,10,12,8,6,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step449761
  decide +kernel

theorem step437821 : Forces 13 101 16 [1,3,13,11,10,12,8,6,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step446298
  decide +kernel

theorem step417157 : Forces 13 101 15 [1,3,13,11,10,12,8,6,9,0,5,2] [] Required := by
  refine advance 7 9 ?_ step437821
  decide +kernel

theorem step375628 : Forces 13 101 14 [1,3,13,11,10,12,8,6,9,0,5,2] [] Required := by
  refine advance 6 8 ?_ step417157
  decide +kernel

theorem step375629 : Forces 13 101 14 [1,3,0,11,10,12,8,6,9,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step300520 : Forces 13 101 13 [1,3,0,11,10,12,8,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step375627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375628⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300521 : Forces 13 101 13 [1,3,0,11,10,0,8,6,9,12,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step208290 : Forces 13 101 12 [1,3,0,11,10,0,8,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step300518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300519⟩, True.intro⟩, True.intro⟩, step300520⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300522 : Forces 13 101 13 [1,3,0,0,10,11,8,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step300523 : Forces 13 101 13 [1,3,12,0,10,11,8,6,9,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step375630 : Forces 13 101 14 [1,3,0,12,10,11,8,6,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375631 : Forces 13 101 14 [1,3,13,12,10,11,8,6,9,0,5,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step375632 : Forces 13 101 14 [1,3,0,12,10,11,8,6,9,13,5,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step300524 : Forces 13 101 13 [1,3,0,12,10,11,8,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step375630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375631⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300525 : Forces 13 101 13 [1,3,0,0,10,11,8,6,9,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step208291 : Forces 13 101 12 [1,3,0,0,10,11,8,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step300522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300523⟩, step300524⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208292 : Forces 13 101 12 [1,3,0,0,10,0,8,6,9,11,5,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step132133 : Forces 13 101 11 [1,3,0,0,10,0,8,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step208288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208289⟩, step208290⟩, True.intro⟩, step208291⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208293 : Forces 13 101 12 [1,3,0,0,0,10,8,6,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step208294 : Forces 13 101 12 [1,3,11,0,0,10,8,6,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step300526 : Forces 13 101 13 [1,3,0,11,0,10,8,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step300527 : Forces 13 101 13 [1,3,12,11,0,10,8,6,9,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step300528 : Forces 13 101 13 [1,3,0,11,12,10,8,6,9,0,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step300529 : Forces 13 101 13 [1,3,0,11,0,10,8,6,9,12,5,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step208295 : Forces 13 101 12 [1,3,0,11,0,10,8,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step300526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300527⟩, True.intro⟩, step300528⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300530 : Forces 13 101 13 [1,3,0,0,11,10,8,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step300531 : Forces 13 101 13 [1,3,12,0,11,10,8,6,9,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step300532 : Forces 13 101 13 [1,3,0,12,11,10,8,6,9,0,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step300533 : Forces 13 101 13 [1,3,0,0,11,10,8,6,9,12,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step208296 : Forces 13 101 12 [1,3,0,0,11,10,8,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step300530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300531⟩, step300532⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208297 : Forces 13 101 12 [1,3,0,0,0,10,8,6,9,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step132134 : Forces 13 101 11 [1,3,0,0,0,10,8,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step208293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208294⟩, step208295⟩, step208296⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132135 : Forces 13 101 11 [1,3,0,0,0,0,8,6,9,10,5,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step72654 : Forces 13 101 10 [1,3,0,0,0,0,8,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step132130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132131⟩, step132132⟩, step132133⟩, step132134⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72655 : Forces 13 101 10 [1,3,0,0,0,0,8,6,0,9,5,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step33669 : Forces 13 101 9 [1,3,0,0,0,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step72649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72650⟩, step72651⟩, step72652⟩, step72653⟩, True.intro⟩, True.intro⟩, step72654⟩, step72655⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
