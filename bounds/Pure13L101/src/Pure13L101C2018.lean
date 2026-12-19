import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step97018 : Forces 13 101 10 [3,1,0,0,0,0,6,0,0,8,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step97019 : Forces 13 101 10 [3,1,9,0,0,0,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step162498 : Forces 13 101 11 [3,1,0,9,0,0,6,0,0,8,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step162499 : Forces 13 101 11 [3,1,10,9,0,0,6,0,0,8,5,2] [] Required := by
  refine priced 3 [(1,p 0x134c841c79a2948)] ?_
  decide +kernel

theorem step248496 : Forces 13 101 12 [3,1,0,9,10,0,6,0,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step248497 : Forces 13 101 12 [3,1,11,9,10,0,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step345397 : Forces 13 101 13 [3,1,0,9,10,11,6,0,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step345398 : Forces 13 101 13 [3,1,12,9,10,11,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431277 : Forces 13 101 15 [3,1,0,9,10,11,6,12,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431278 : Forces 13 101 15 [3,1,14,9,10,11,6,12,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431279 : Forces 13 101 15 [3,1,0,9,10,11,6,12,14,8,5,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step402157 : Forces 13 101 14 [3,1,0,9,10,11,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step431277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431279⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345399 : Forces 13 101 13 [3,1,0,9,10,11,6,12,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step402157
  decide +kernel

theorem step345400 : Forces 13 101 13 [3,1,0,9,10,11,6,0,12,8,5,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step248498 : Forces 13 101 12 [3,1,0,9,10,11,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step345397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345399⟩, step345400⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345401 : Forces 13 101 13 [3,1,0,9,10,0,6,11,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step345402 : Forces 13 101 13 [3,1,12,9,10,0,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431280 : Forces 13 101 15 [3,1,0,9,10,12,6,11,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431281 : Forces 13 101 15 [3,1,14,9,10,12,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431282 : Forces 13 101 15 [3,1,0,9,10,12,6,11,14,8,5,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step402158 : Forces 13 101 14 [3,1,0,9,10,12,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step431280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431282⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345403 : Forces 13 101 13 [3,1,0,9,10,12,6,11,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step402158
  decide +kernel

theorem step431283 : Forces 13 101 15 [3,1,0,9,10,0,6,11,12,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step431284 : Forces 13 101 15 [3,1,14,9,10,0,6,11,12,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431285 : Forces 13 101 15 [3,1,0,9,10,14,6,11,12,8,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step402159 : Forces 13 101 14 [3,1,0,9,10,0,6,11,12,8,5,2] [] Required := by
  refine splitGap ?_ step431283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431284⟩, True.intro⟩, True.intro⟩, step431285⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345404 : Forces 13 101 13 [3,1,0,9,10,0,6,11,12,8,5,2] [] Required := by
  refine advance 9 11 ?_ step402159
  decide +kernel

theorem step248499 : Forces 13 101 12 [3,1,0,9,10,0,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step345401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345402⟩, True.intro⟩, True.intro⟩, step345403⟩, True.intro⟩, True.intro⟩, step345404⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248500 : Forces 13 101 12 [3,1,0,9,10,0,6,0,11,8,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step162500 : Forces 13 101 11 [3,1,0,9,10,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step248496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248497⟩, True.intro⟩, True.intro⟩, step248498⟩, True.intro⟩, step248499⟩, step248500⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248501 : Forces 13 101 12 [3,1,0,9,0,10,6,0,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step248502 : Forces 13 101 12 [3,1,11,9,0,10,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step345405 : Forces 13 101 13 [3,1,0,9,11,10,6,0,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step345406 : Forces 13 101 13 [3,1,12,9,11,10,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431286 : Forces 13 101 15 [3,1,0,9,11,10,6,12,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431287 : Forces 13 101 15 [3,1,14,9,11,10,6,12,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431288 : Forces 13 101 15 [3,1,0,9,11,10,6,12,14,8,5,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step402160 : Forces 13 101 14 [3,1,0,9,11,10,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step431286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431287⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431288⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345407 : Forces 13 101 13 [3,1,0,9,11,10,6,12,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step402160
  decide +kernel

theorem step345408 : Forces 13 101 13 [3,1,0,9,11,10,6,0,12,8,5,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step248503 : Forces 13 101 12 [3,1,0,9,11,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step345405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345407⟩, step345408⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345409 : Forces 13 101 13 [3,1,0,9,0,10,6,11,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step345410 : Forces 13 101 13 [3,1,12,9,0,10,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431289 : Forces 13 101 15 [3,1,0,9,12,10,6,11,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431290 : Forces 13 101 15 [3,1,14,9,12,10,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431291 : Forces 13 101 15 [3,1,0,9,12,10,6,11,14,8,5,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step402161 : Forces 13 101 14 [3,1,0,9,12,10,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step431289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431290⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431291⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345411 : Forces 13 101 13 [3,1,0,9,12,10,6,11,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step402161
  decide +kernel

theorem step345412 : Forces 13 101 13 [3,1,0,9,0,10,6,11,12,8,5,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step248504 : Forces 13 101 12 [3,1,0,9,0,10,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step345409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345410⟩, True.intro⟩, step345411⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345412⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345413 : Forces 13 101 13 [3,1,0,9,0,10,6,0,11,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step345414 : Forces 13 101 13 [3,1,12,9,0,10,6,0,11,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431292 : Forces 13 101 15 [3,1,0,9,12,10,6,0,11,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step431293 : Forces 13 101 15 [3,1,14,9,12,10,6,0,11,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431294 : Forces 13 101 15 [3,1,0,9,12,10,6,14,11,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step402162 : Forces 13 101 14 [3,1,0,9,12,10,6,0,11,8,5,2] [] Required := by
  refine splitGap ?_ step431292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431293⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431294⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345415 : Forces 13 101 13 [3,1,0,9,12,10,6,0,11,8,5,2] [] Required := by
  refine advance 9 11 ?_ step402162
  decide +kernel

theorem step431295 : Forces 13 101 15 [3,1,0,9,0,10,6,12,11,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step431296 : Forces 13 101 15 [3,1,14,9,0,10,6,12,11,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431297 : Forces 13 101 15 [3,1,0,9,14,10,6,12,11,8,5,2] [] Required := by
  refine collision 4 6 8 11 24 ?_
  decide +kernel

theorem step402163 : Forces 13 101 14 [3,1,0,9,0,10,6,12,11,8,5,2] [] Required := by
  refine splitGap ?_ step431295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431296⟩, True.intro⟩, step431297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345416 : Forces 13 101 13 [3,1,0,9,0,10,6,12,11,8,5,2] [] Required := by
  refine advance 9 11 ?_ step402163
  decide +kernel

theorem step248505 : Forces 13 101 12 [3,1,0,9,0,10,6,0,11,8,5,2] [] Required := by
  refine splitGap ?_ step345413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345414⟩, True.intro⟩, step345415⟩, True.intro⟩, True.intro⟩, step345416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162501 : Forces 13 101 11 [3,1,0,9,0,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step248501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248502⟩, True.intro⟩, step248503⟩, True.intro⟩, True.intro⟩, step248504⟩, step248505⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248506 : Forces 13 101 12 [3,1,0,9,0,0,6,10,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step248507 : Forces 13 101 12 [3,1,11,9,0,0,6,10,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step345417 : Forces 13 101 13 [3,1,0,9,11,0,6,10,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step345418 : Forces 13 101 13 [3,1,12,9,11,0,6,10,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431298 : Forces 13 101 15 [3,1,0,9,11,12,6,10,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431299 : Forces 13 101 15 [3,1,14,9,11,12,6,10,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431300 : Forces 13 101 15 [3,1,0,9,11,12,6,10,14,8,5,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step402164 : Forces 13 101 14 [3,1,0,9,11,12,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step431298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431299⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431300⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345419 : Forces 13 101 13 [3,1,0,9,11,12,6,10,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step402164
  decide +kernel

theorem step345420 : Forces 13 101 13 [3,1,0,9,11,0,6,10,12,8,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step248508 : Forces 13 101 12 [3,1,0,9,11,0,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step345417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345418⟩, True.intro⟩, True.intro⟩, step345419⟩, True.intro⟩, True.intro⟩, step345420⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345421 : Forces 13 101 13 [3,1,0,9,0,11,6,10,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step345422 : Forces 13 101 13 [3,1,12,9,0,11,6,10,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431301 : Forces 13 101 15 [3,1,0,9,12,11,6,10,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431302 : Forces 13 101 15 [3,1,14,9,12,11,6,10,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431303 : Forces 13 101 15 [3,1,0,9,12,11,6,10,14,8,5,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step402165 : Forces 13 101 14 [3,1,0,9,12,11,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step431301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431302⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431303⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345423 : Forces 13 101 13 [3,1,0,9,12,11,6,10,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step402165
  decide +kernel

theorem step345424 : Forces 13 101 13 [3,1,0,9,0,11,6,10,12,8,5,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step248509 : Forces 13 101 12 [3,1,0,9,0,11,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step345421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345422⟩, True.intro⟩, step345423⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345424⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248510 : Forces 13 101 12 [3,1,0,9,0,0,6,10,11,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x9a239482c518828c2),(417,p 0x89e294824418820c2)] ?_
  decide +kernel

theorem step162502 : Forces 13 101 11 [3,1,0,9,0,0,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step248506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248507⟩, True.intro⟩, step248508⟩, step248509⟩, True.intro⟩, True.intro⟩, step248510⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248511 : Forces 13 101 12 [3,1,0,9,0,0,6,0,10,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step248512 : Forces 13 101 12 [3,1,11,9,0,0,6,0,10,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step345425 : Forces 13 101 13 [3,1,0,9,11,0,6,0,10,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step345426 : Forces 13 101 13 [3,1,12,9,11,0,6,0,10,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step345427 : Forces 13 101 13 [3,1,0,9,11,12,6,0,10,8,5,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step345428 : Forces 13 101 13 [3,1,0,9,11,0,6,12,10,8,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step248513 : Forces 13 101 12 [3,1,0,9,11,0,6,0,10,8,5,2] [] Required := by
  refine splitGap ?_ step345425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345426⟩, True.intro⟩, True.intro⟩, step345427⟩, True.intro⟩, step345428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345429 : Forces 13 101 13 [3,1,0,9,0,11,6,0,10,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step345430 : Forces 13 101 13 [3,1,12,9,0,11,6,0,10,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step345431 : Forces 13 101 13 [3,1,0,9,12,11,6,0,10,8,5,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step345432 : Forces 13 101 13 [3,1,0,9,0,11,6,12,10,8,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step248514 : Forces 13 101 12 [3,1,0,9,0,11,6,0,10,8,5,2] [] Required := by
  refine splitGap ?_ step345429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345430⟩, True.intro⟩, step345431⟩, True.intro⟩, True.intro⟩, step345432⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248515 : Forces 13 101 12 [3,1,0,9,0,0,6,11,10,8,5,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step162503 : Forces 13 101 11 [3,1,0,9,0,0,6,0,10,8,5,2] [] Required := by
  refine splitGap ?_ step248511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248512⟩, True.intro⟩, step248513⟩, step248514⟩, True.intro⟩, step248515⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97020 : Forces 13 101 10 [3,1,0,9,0,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step162498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162499⟩, True.intro⟩, step162500⟩, step162501⟩, True.intro⟩, step162502⟩, step162503⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162504 : Forces 13 101 11 [3,1,0,0,9,0,6,0,0,8,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step162505 : Forces 13 101 11 [3,1,10,0,9,0,6,0,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0xca6420e3c731458841842082102),(1,p 0xaa2420e3c63142908),(2,p 0x2689083863182108)] ?_
  decide +kernel

theorem step248516 : Forces 13 101 12 [3,1,0,10,9,0,6,0,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step248517 : Forces 13 101 12 [3,1,11,10,9,0,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step345433 : Forces 13 101 13 [3,1,0,10,9,11,6,0,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step345434 : Forces 13 101 13 [3,1,12,10,9,11,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431304 : Forces 13 101 15 [3,1,0,10,9,11,6,12,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431305 : Forces 13 101 15 [3,1,14,10,9,11,6,12,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431306 : Forces 13 101 15 [3,1,0,10,9,11,6,12,14,8,5,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step402166 : Forces 13 101 14 [3,1,0,10,9,11,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step431304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431306⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345435 : Forces 13 101 13 [3,1,0,10,9,11,6,12,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step402166
  decide +kernel

theorem step345436 : Forces 13 101 13 [3,1,0,10,9,11,6,0,12,8,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step248518 : Forces 13 101 12 [3,1,0,10,9,11,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step345433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345434⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345435⟩, step345436⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345437 : Forces 13 101 13 [3,1,0,10,9,0,6,11,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step345438 : Forces 13 101 13 [3,1,12,10,9,0,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431307 : Forces 13 101 15 [3,1,0,10,9,12,6,11,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431308 : Forces 13 101 15 [3,1,14,10,9,12,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431309 : Forces 13 101 15 [3,1,0,10,9,12,6,11,14,8,5,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step402167 : Forces 13 101 14 [3,1,0,10,9,12,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step431307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431308⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431309⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345439 : Forces 13 101 13 [3,1,0,10,9,12,6,11,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step402167
  decide +kernel

theorem step431310 : Forces 13 101 15 [3,1,0,10,9,0,6,11,12,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step431311 : Forces 13 101 15 [3,1,14,10,9,0,6,11,12,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431312 : Forces 13 101 15 [3,1,0,10,9,14,6,11,12,8,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step402168 : Forces 13 101 14 [3,1,0,10,9,0,6,11,12,8,5,2] [] Required := by
  refine splitGap ?_ step431310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431311⟩, True.intro⟩, True.intro⟩, step431312⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345440 : Forces 13 101 13 [3,1,0,10,9,0,6,11,12,8,5,2] [] Required := by
  refine advance 9 11 ?_ step402168
  decide +kernel

theorem step248519 : Forces 13 101 12 [3,1,0,10,9,0,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step345437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345438⟩, True.intro⟩, True.intro⟩, step345439⟩, True.intro⟩, True.intro⟩, step345440⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248520 : Forces 13 101 12 [3,1,0,10,9,0,6,0,11,8,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step162506 : Forces 13 101 11 [3,1,0,10,9,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step248516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248517⟩, True.intro⟩, True.intro⟩, step248518⟩, True.intro⟩, step248519⟩, step248520⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248521 : Forces 13 101 12 [3,1,0,0,9,10,6,0,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e250610828f2c518828c2),(1,p 0x653250710830d24418820c2),(1,p 0x26990838b1c318818c2)] ?_
  decide +kernel

theorem step248522 : Forces 13 101 12 [3,1,11,0,9,10,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step345441 : Forces 13 101 13 [3,1,0,11,9,10,6,0,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step345442 : Forces 13 101 13 [3,1,12,11,9,10,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431313 : Forces 13 101 15 [3,1,0,11,9,10,6,12,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431314 : Forces 13 101 15 [3,1,14,11,9,10,6,12,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step450487 : Forces 13 101 18 [3,1,0,11,9,10,6,12,14,8,5,2] [17] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step450488 : Forces 13 101 18 [3,1,17,11,9,10,6,12,14,8,5,2] [] Required := by
  refine collision 1 4 8 12 29 ?_
  decide +kernel

theorem step449104 : Forces 13 101 17 [3,1,0,11,9,10,6,12,14,8,5,2] [] Required := by
  refine splitGap ?_ step450487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step444112 : Forces 13 101 16 [3,1,0,11,9,10,6,12,14,8,5,2] [] Required := by
  refine advance 5 7 ?_ step449104
  decide +kernel

theorem step431315 : Forces 13 101 15 [3,1,0,11,9,10,6,12,14,8,5,2] [] Required := by
  refine advance 9 12 ?_ step444112
  decide +kernel

theorem step402169 : Forces 13 101 14 [3,1,0,11,9,10,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step431313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431314⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431315⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345443 : Forces 13 101 13 [3,1,0,11,9,10,6,12,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step402169
  decide +kernel

theorem step345444 : Forces 13 101 13 [3,1,0,11,9,10,6,0,12,8,5,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step248523 : Forces 13 101 12 [3,1,0,11,9,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step345441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345442⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345443⟩, step345444⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345445 : Forces 13 101 13 [3,1,0,0,9,10,6,11,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step345446 : Forces 13 101 13 [3,1,12,0,9,10,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431316 : Forces 13 101 15 [3,1,0,12,9,10,6,11,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431317 : Forces 13 101 15 [3,1,14,12,9,10,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431318 : Forces 13 101 15 [3,1,0,12,9,10,6,11,14,8,5,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step402170 : Forces 13 101 14 [3,1,0,12,9,10,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step431316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431317⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345447 : Forces 13 101 13 [3,1,0,12,9,10,6,11,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step402170
  decide +kernel

theorem step345448 : Forces 13 101 13 [3,1,0,0,9,10,6,11,12,8,5,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step248524 : Forces 13 101 12 [3,1,0,0,9,10,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step345445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345446⟩, step345447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345448⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248525 : Forces 13 101 12 [3,1,0,0,9,10,6,0,11,8,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step162507 : Forces 13 101 11 [3,1,0,0,9,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step248521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248522⟩, step248523⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248524⟩, step248525⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248526 : Forces 13 101 12 [3,1,0,0,9,0,6,10,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step248527 : Forces 13 101 12 [3,1,11,0,9,0,6,10,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step345449 : Forces 13 101 13 [3,1,0,11,9,0,6,10,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step345450 : Forces 13 101 13 [3,1,12,11,9,0,6,10,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431319 : Forces 13 101 15 [3,1,0,11,9,12,6,10,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431320 : Forces 13 101 15 [3,1,14,11,9,12,6,10,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431321 : Forces 13 101 15 [3,1,0,11,9,12,6,10,14,8,5,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step402171 : Forces 13 101 14 [3,1,0,11,9,12,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step431319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431321⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345451 : Forces 13 101 13 [3,1,0,11,9,12,6,10,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step402171
  decide +kernel

theorem step345452 : Forces 13 101 13 [3,1,0,11,9,0,6,10,12,8,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step248528 : Forces 13 101 12 [3,1,0,11,9,0,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step345449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345450⟩, True.intro⟩, True.intro⟩, step345451⟩, True.intro⟩, True.intro⟩, step345452⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345453 : Forces 13 101 13 [3,1,0,0,9,11,6,10,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step345454 : Forces 13 101 13 [3,1,12,0,9,11,6,10,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431322 : Forces 13 101 15 [3,1,0,12,9,11,6,10,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431323 : Forces 13 101 15 [3,1,14,12,9,11,6,10,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431324 : Forces 13 101 15 [3,1,0,12,9,11,6,10,14,8,5,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step402172 : Forces 13 101 14 [3,1,0,12,9,11,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step431322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431323⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431324⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345455 : Forces 13 101 13 [3,1,0,12,9,11,6,10,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step402172
  decide +kernel

theorem step345456 : Forces 13 101 13 [3,1,0,0,9,11,6,10,12,8,5,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step248529 : Forces 13 101 12 [3,1,0,0,9,11,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step345453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345454⟩, step345455⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345456⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248530 : Forces 13 101 12 [3,1,0,0,9,0,6,10,11,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step162508 : Forces 13 101 11 [3,1,0,0,9,0,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step248526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248527⟩, step248528⟩, True.intro⟩, step248529⟩, True.intro⟩, True.intro⟩, step248530⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248531 : Forces 13 101 12 [3,1,0,0,9,0,6,0,10,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step248532 : Forces 13 101 12 [3,1,11,0,9,0,6,0,10,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step345457 : Forces 13 101 13 [3,1,0,11,9,0,6,0,10,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step345458 : Forces 13 101 13 [3,1,12,11,9,0,6,0,10,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step345459 : Forces 13 101 13 [3,1,0,11,9,12,6,0,10,8,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step345460 : Forces 13 101 13 [3,1,0,11,9,0,6,12,10,8,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step248533 : Forces 13 101 12 [3,1,0,11,9,0,6,0,10,8,5,2] [] Required := by
  refine splitGap ?_ step345457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345458⟩, True.intro⟩, True.intro⟩, step345459⟩, True.intro⟩, step345460⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248534 : Forces 13 101 12 [3,1,0,0,9,11,6,0,10,8,5,2] [] Required := by
  refine priced 3 [(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step248535 : Forces 13 101 12 [3,1,0,0,9,0,6,11,10,8,5,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step162509 : Forces 13 101 11 [3,1,0,0,9,0,6,0,10,8,5,2] [] Required := by
  refine splitGap ?_ step248531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248532⟩, step248533⟩, True.intro⟩, step248534⟩, True.intro⟩, step248535⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97021 : Forces 13 101 10 [3,1,0,0,9,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step162504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162505⟩, step162506⟩, True.intro⟩, step162507⟩, True.intro⟩, step162508⟩, step162509⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97022 : Forces 13 101 10 [3,1,0,0,0,9,6,0,0,8,5,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step97023 : Forces 13 101 10 [3,1,0,0,0,0,6,9,0,8,5,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step97024 : Forces 13 101 10 [3,1,0,0,0,0,6,0,9,8,5,2] [] Required := by
  refine priced 3 [(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step47222 : Forces 13 101 9 [3,1,0,0,0,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step97018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97019⟩, step97020⟩, step97021⟩, step97022⟩, True.intro⟩, step97023⟩, step97024⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47223 : Forces 13 101 9 [3,1,0,0,0,0,0,6,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0xcb262504d344f2c518828c2),(1,p 0xcb24a504d13cd24418820c2),(1,p 0xca64a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step47224 : Forces 13 101 9 [3,1,8,0,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(1818,p 0x65525282279a58841842082102),(909,p 0x65325282269a2108),(2728,p 0x94a479a294a)] ?_
  decide +kernel

end Pure13L101
