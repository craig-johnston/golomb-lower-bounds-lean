import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45368 : Forces 13 101 9 [2,1,0,6,0,7,0,0,0,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step45369 : Forces 13 101 9 [2,1,8,6,0,7,0,0,0,0,5,4] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step156571 : Forces 13 101 11 [2,1,0,6,8,7,0,0,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step156572 : Forces 13 101 11 [2,1,10,6,8,7,0,0,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c8),(1,p 0x196534c839839ca),(1,p 0xca69a239cc)] ?_
  decide +kernel

theorem step238177 : Forces 13 101 12 [2,1,0,6,8,7,10,0,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step238178 : Forces 13 101 12 [2,1,11,6,8,7,10,0,0,0,5,4] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step238179 : Forces 13 101 12 [2,1,0,6,8,7,10,11,0,0,5,4] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step333511 : Forces 13 101 13 [2,1,0,6,8,7,10,0,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333512 : Forces 13 101 13 [2,1,12,6,8,7,10,0,11,0,5,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step333513 : Forces 13 101 13 [2,1,0,6,8,7,10,12,11,0,5,4] [] Required := by
  refine priced 9997 [(833,p 0x64c524629034618830c2),(2500,p 0x5294)] ?_
  decide +kernel

theorem step333514 : Forces 13 101 13 [2,1,0,6,8,7,10,0,11,12,5,4] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step238180 : Forces 13 101 12 [2,1,0,6,8,7,10,0,11,0,5,4] [] Required := by
  refine splitGap ?_ step333511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333512⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333513⟩, True.intro⟩, step333514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333515 : Forces 13 101 13 [2,1,0,6,8,7,10,0,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step333516 : Forces 13 101 13 [2,1,12,6,8,7,10,0,0,11,5,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step396265 : Forces 13 101 14 [2,1,0,6,8,7,10,12,0,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step396266 : Forces 13 101 14 [2,1,13,6,8,7,10,12,0,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step396267 : Forces 13 101 14 [2,1,0,6,8,7,10,12,13,11,5,4] [] Required := by
  refine collision 5 8 8 11 29 ?_
  decide +kernel

theorem step333517 : Forces 13 101 13 [2,1,0,6,8,7,10,12,0,11,5,4] [] Required := by
  refine splitGap ?_ step396265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396266⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396267⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396268 : Forces 13 101 14 [2,1,0,6,8,7,10,0,12,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step396269 : Forces 13 101 14 [2,1,13,6,8,7,10,0,12,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step396270 : Forces 13 101 14 [2,1,0,6,8,7,10,13,12,11,5,4] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step333518 : Forces 13 101 13 [2,1,0,6,8,7,10,0,12,11,5,4] [] Required := by
  refine splitGap ?_ step396268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396269⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396270⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238181 : Forces 13 101 12 [2,1,0,6,8,7,10,0,0,11,5,4] [] Required := by
  refine splitGap ?_ step333515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333517⟩, step333518⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156573 : Forces 13 101 11 [2,1,0,6,8,7,10,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step238177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238178⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238179⟩, step238180⟩, step238181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156574 : Forces 13 101 11 [2,1,0,6,8,7,0,10,0,0,5,4] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730839441c834618830c2),(834,p 0x5494a439ce)] ?_
  decide +kernel

theorem step238182 : Forces 13 101 12 [2,1,0,6,8,7,0,0,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step238183 : Forces 13 101 12 [2,1,11,6,8,7,0,0,10,0,5,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step333519 : Forces 13 101 13 [2,1,0,6,8,7,11,0,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333520 : Forces 13 101 13 [2,1,12,6,8,7,11,0,10,0,5,4] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step333521 : Forces 13 101 13 [2,1,0,6,8,7,11,12,10,0,5,4] [] Required := by
  refine priced 9997 [(833,p 0x64c524629034618830c2),(2500,p 0x5294)] ?_
  decide +kernel

theorem step333522 : Forces 13 101 13 [2,1,0,6,8,7,11,0,10,12,5,4] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step238184 : Forces 13 101 12 [2,1,0,6,8,7,11,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step333519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333521⟩, True.intro⟩, step333522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238185 : Forces 13 101 12 [2,1,0,6,8,7,0,11,10,0,5,4] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step238186 : Forces 13 101 12 [2,1,0,6,8,7,0,0,10,11,5,4] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step156575 : Forces 13 101 11 [2,1,0,6,8,7,0,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step238182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238183⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238184⟩, step238185⟩, True.intro⟩, step238186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156576 : Forces 13 101 11 [2,1,0,6,8,7,0,0,0,10,5,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step93611 : Forces 13 101 10 [2,1,0,6,8,7,0,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step156571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156572⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156573⟩, step156574⟩, step156575⟩, step156576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45370 : Forces 13 101 9 [2,1,0,6,8,7,0,0,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93611
  decide +kernel

theorem step156577 : Forces 13 101 11 [2,1,0,6,0,7,8,0,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step156578 : Forces 13 101 11 [2,1,10,6,0,7,8,0,0,0,5,4] [] Required := by
  refine priced 10 [(1,p 0x6594c941c420c3c52902946),(1,p 0x6554c941c420c3c52902946)] ?_
  decide +kernel

theorem step238187 : Forces 13 101 12 [2,1,0,6,10,7,8,0,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step238188 : Forces 13 101 12 [2,1,11,6,10,7,8,0,0,0,5,4] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step333523 : Forces 13 101 13 [2,1,0,6,10,7,8,11,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step333524 : Forces 13 101 13 [2,1,12,6,10,7,8,11,0,0,5,4] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step333525 : Forces 13 101 13 [2,1,0,6,10,7,8,11,12,0,5,4] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step333526 : Forces 13 101 13 [2,1,0,6,10,7,8,11,0,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step238189 : Forces 13 101 12 [2,1,0,6,10,7,8,11,0,0,5,4] [] Required := by
  refine splitGap ?_ step333523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333524⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333525⟩, step333526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333527 : Forces 13 101 13 [2,1,0,6,10,7,8,0,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333528 : Forces 13 101 13 [2,1,12,6,10,7,8,0,11,0,5,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step333529 : Forces 13 101 13 [2,1,0,6,10,7,8,12,11,0,5,4] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step333530 : Forces 13 101 13 [2,1,0,6,10,7,8,0,11,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step238190 : Forces 13 101 12 [2,1,0,6,10,7,8,0,11,0,5,4] [] Required := by
  refine splitGap ?_ step333527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333528⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333529⟩, True.intro⟩, step333530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238191 : Forces 13 101 12 [2,1,0,6,10,7,8,0,0,11,5,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step156579 : Forces 13 101 11 [2,1,0,6,10,7,8,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step238187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238188⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238189⟩, step238190⟩, step238191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238192 : Forces 13 101 12 [2,1,0,6,0,7,8,10,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step238193 : Forces 13 101 12 [2,1,11,6,0,7,8,10,0,0,5,4] [] Required := by
  refine collision 1 4 6 8 18 ?_
  decide +kernel

theorem step238194 : Forces 13 101 12 [2,1,0,6,11,7,8,10,0,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step333531 : Forces 13 101 13 [2,1,0,6,0,7,8,10,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step333532 : Forces 13 101 13 [2,1,12,6,0,7,8,10,11,0,5,4] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step333533 : Forces 13 101 13 [2,1,0,6,12,7,8,10,11,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step333534 : Forces 13 101 13 [2,1,0,6,0,7,8,10,11,12,5,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step238195 : Forces 13 101 12 [2,1,0,6,0,7,8,10,11,0,5,4] [] Required := by
  refine splitGap ?_ step333531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333532⟩, True.intro⟩, step333533⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333535 : Forces 13 101 13 [2,1,0,6,0,7,8,10,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step333536 : Forces 13 101 13 [2,1,12,6,0,7,8,10,0,11,5,4] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step333537 : Forces 13 101 13 [2,1,0,6,12,7,8,10,0,11,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step396271 : Forces 13 101 14 [2,1,0,6,0,7,8,10,12,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step396272 : Forces 13 101 14 [2,1,13,6,0,7,8,10,12,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step396273 : Forces 13 101 14 [2,1,0,6,13,7,8,10,12,11,5,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step333538 : Forces 13 101 13 [2,1,0,6,0,7,8,10,12,11,5,4] [] Required := by
  refine splitGap ?_ step396271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396272⟩, True.intro⟩, step396273⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238196 : Forces 13 101 12 [2,1,0,6,0,7,8,10,0,11,5,4] [] Required := by
  refine splitGap ?_ step333535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333536⟩, True.intro⟩, step333537⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333538⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156580 : Forces 13 101 11 [2,1,0,6,0,7,8,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step238192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238193⟩, True.intro⟩, step238194⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238195⟩, step238196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238197 : Forces 13 101 12 [2,1,0,6,0,7,8,0,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step238198 : Forces 13 101 12 [2,1,11,6,0,7,8,0,10,0,5,4] [] Required := by
  refine priced 8 [(1,p 0x193149264a0e21061e3148),(1,p 0x16a51321071a2948)] ?_
  decide +kernel

theorem step333539 : Forces 13 101 13 [2,1,0,6,11,7,8,0,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333540 : Forces 13 101 13 [2,1,12,6,11,7,8,0,10,0,5,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step396274 : Forces 13 101 14 [2,1,0,6,11,7,8,12,10,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396275 : Forces 13 101 14 [2,1,13,6,11,7,8,12,10,0,5,4] [] Required := by
  refine collision 0 4 7 9 22 ?_
  decide +kernel

theorem step396276 : Forces 13 101 14 [2,1,0,6,11,7,8,12,10,13,5,4] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step333541 : Forces 13 101 13 [2,1,0,6,11,7,8,12,10,0,5,4] [] Required := by
  refine splitGap ?_ step396274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396275⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333542 : Forces 13 101 13 [2,1,0,6,11,7,8,0,10,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step238199 : Forces 13 101 12 [2,1,0,6,11,7,8,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step333539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333540⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333541⟩, True.intro⟩, step333542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333543 : Forces 13 101 13 [2,1,0,6,0,7,8,11,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step333544 : Forces 13 101 13 [2,1,12,6,0,7,8,11,10,0,5,4] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step333545 : Forces 13 101 13 [2,1,0,6,12,7,8,11,10,0,5,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step333546 : Forces 13 101 13 [2,1,0,6,0,7,8,11,10,12,5,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step238200 : Forces 13 101 12 [2,1,0,6,0,7,8,11,10,0,5,4] [] Required := by
  refine splitGap ?_ step333543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333544⟩, True.intro⟩, step333545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333547 : Forces 13 101 13 [2,1,0,6,0,7,8,0,10,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step333548 : Forces 13 101 13 [2,1,12,6,0,7,8,0,10,11,5,4] [] Required := by
  refine collision 0 4 8 10 21 ?_
  decide +kernel

theorem step396277 : Forces 13 101 14 [2,1,0,6,12,7,8,0,10,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step396278 : Forces 13 101 14 [2,1,13,6,12,7,8,0,10,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step396279 : Forces 13 101 14 [2,1,0,6,12,7,8,13,10,11,5,4] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step333549 : Forces 13 101 13 [2,1,0,6,12,7,8,0,10,11,5,4] [] Required := by
  refine splitGap ?_ step396277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396279⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333550 : Forces 13 101 13 [2,1,0,6,0,7,8,12,10,11,5,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step238201 : Forces 13 101 12 [2,1,0,6,0,7,8,0,10,11,5,4] [] Required := by
  refine splitGap ?_ step333547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333548⟩, True.intro⟩, step333549⟩, True.intro⟩, True.intro⟩, step333550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156581 : Forces 13 101 11 [2,1,0,6,0,7,8,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step238197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238198⟩, True.intro⟩, step238199⟩, True.intro⟩, True.intro⟩, step238200⟩, True.intro⟩, step238201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156582 : Forces 13 101 11 [2,1,0,6,0,7,8,0,0,10,5,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step93612 : Forces 13 101 10 [2,1,0,6,0,7,8,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step156577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156578⟩, True.intro⟩, step156579⟩, True.intro⟩, True.intro⟩, step156580⟩, step156581⟩, step156582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45371 : Forces 13 101 9 [2,1,0,6,0,7,8,0,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93612
  decide +kernel

theorem step156583 : Forces 13 101 11 [2,1,0,6,0,7,0,8,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step156584 : Forces 13 101 11 [2,1,10,6,0,7,0,8,0,0,5,4] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step238202 : Forces 13 101 12 [2,1,0,6,10,7,0,8,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step238203 : Forces 13 101 12 [2,1,11,6,10,7,0,8,0,0,5,4] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step333551 : Forces 13 101 13 [2,1,0,6,10,7,11,8,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step333552 : Forces 13 101 13 [2,1,12,6,10,7,11,8,0,0,5,4] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step396280 : Forces 13 101 14 [2,1,0,6,10,7,11,8,12,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396281 : Forces 13 101 14 [2,1,13,6,10,7,11,8,12,0,5,4] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step396282 : Forces 13 101 14 [2,1,0,6,10,7,11,8,12,13,5,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step333553 : Forces 13 101 13 [2,1,0,6,10,7,11,8,12,0,5,4] [] Required := by
  refine splitGap ?_ step396280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333554 : Forces 13 101 13 [2,1,0,6,10,7,11,8,0,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step238204 : Forces 13 101 12 [2,1,0,6,10,7,11,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step333551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333552⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333553⟩, step333554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333555 : Forces 13 101 13 [2,1,0,6,10,7,0,8,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step333556 : Forces 13 101 13 [2,1,12,6,10,7,0,8,11,0,5,4] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step333557 : Forces 13 101 13 [2,1,0,6,10,7,12,8,11,0,5,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step333558 : Forces 13 101 13 [2,1,0,6,10,7,0,8,11,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step238205 : Forces 13 101 12 [2,1,0,6,10,7,0,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step333555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333556⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333557⟩, True.intro⟩, True.intro⟩, step333558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238206 : Forces 13 101 12 [2,1,0,6,10,7,0,8,0,11,5,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step156585 : Forces 13 101 11 [2,1,0,6,10,7,0,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step238202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238203⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238204⟩, True.intro⟩, step238205⟩, step238206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238207 : Forces 13 101 12 [2,1,0,6,0,7,10,8,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step238208 : Forces 13 101 12 [2,1,11,6,0,7,10,8,0,0,5,4] [] Required := by
  refine collision 1 4 6 8 18 ?_
  decide +kernel

theorem step238209 : Forces 13 101 12 [2,1,0,6,11,7,10,8,0,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step333559 : Forces 13 101 13 [2,1,0,6,0,7,10,8,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step333560 : Forces 13 101 13 [2,1,12,6,0,7,10,8,11,0,5,4] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step333561 : Forces 13 101 13 [2,1,0,6,12,7,10,8,11,0,5,4] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step333562 : Forces 13 101 13 [2,1,0,6,0,7,10,8,11,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step238210 : Forces 13 101 12 [2,1,0,6,0,7,10,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step333559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333560⟩, True.intro⟩, step333561⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333563 : Forces 13 101 13 [2,1,0,6,0,7,10,8,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step333564 : Forces 13 101 13 [2,1,12,6,0,7,10,8,0,11,5,4] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step333565 : Forces 13 101 13 [2,1,0,6,12,7,10,8,0,11,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step333566 : Forces 13 101 13 [2,1,0,6,0,7,10,8,12,11,5,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step238211 : Forces 13 101 12 [2,1,0,6,0,7,10,8,0,11,5,4] [] Required := by
  refine splitGap ?_ step333563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333564⟩, True.intro⟩, step333565⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333566⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156586 : Forces 13 101 11 [2,1,0,6,0,7,10,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step238207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238208⟩, True.intro⟩, step238209⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238210⟩, step238211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238212 : Forces 13 101 12 [2,1,0,6,0,7,0,8,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step238213 : Forces 13 101 12 [2,1,11,6,0,7,0,8,10,0,5,4] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step238214 : Forces 13 101 12 [2,1,0,6,11,7,0,8,10,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step238215 : Forces 13 101 12 [2,1,0,6,0,7,11,8,10,0,5,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step333567 : Forces 13 101 13 [2,1,0,6,0,7,0,8,10,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step333568 : Forces 13 101 13 [2,1,12,6,0,7,0,8,10,11,5,4] [] Required := by
  refine collision 0 4 8 10 21 ?_
  decide +kernel

theorem step333569 : Forces 13 101 13 [2,1,0,6,12,7,0,8,10,11,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step333570 : Forces 13 101 13 [2,1,0,6,0,7,12,8,10,11,5,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step238216 : Forces 13 101 12 [2,1,0,6,0,7,0,8,10,11,5,4] [] Required := by
  refine splitGap ?_ step333567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333568⟩, True.intro⟩, step333569⟩, True.intro⟩, step333570⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156587 : Forces 13 101 11 [2,1,0,6,0,7,0,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step238212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238213⟩, True.intro⟩, step238214⟩, True.intro⟩, step238215⟩, True.intro⟩, True.intro⟩, step238216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238217 : Forces 13 101 12 [2,1,0,6,0,7,0,8,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step238218 : Forces 13 101 12 [2,1,11,6,0,7,0,8,0,10,5,4] [] Required := by
  refine priced 5 [(1,p 0xc92941120e61a3148),(1,p 0x739c294a)] ?_
  decide +kernel

theorem step333571 : Forces 13 101 13 [2,1,0,6,11,7,0,8,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step333572 : Forces 13 101 13 [2,1,12,6,11,7,0,8,0,10,5,4] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step333573 : Forces 13 101 13 [2,1,0,6,11,7,12,8,0,10,5,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step396283 : Forces 13 101 14 [2,1,0,6,11,7,0,8,12,10,5,4] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step396284 : Forces 13 101 14 [2,1,13,6,11,7,0,8,12,10,5,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step396285 : Forces 13 101 14 [2,1,0,6,11,7,13,8,12,10,5,4] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step333574 : Forces 13 101 13 [2,1,0,6,11,7,0,8,12,10,5,4] [] Required := by
  refine splitGap ?_ step396283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396284⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396285⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238219 : Forces 13 101 12 [2,1,0,6,11,7,0,8,0,10,5,4] [] Required := by
  refine splitGap ?_ step333571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333572⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333573⟩, True.intro⟩, step333574⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238220 : Forces 13 101 12 [2,1,0,6,0,7,11,8,0,10,5,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step238221 : Forces 13 101 12 [2,1,0,6,0,7,0,8,11,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step156588 : Forces 13 101 11 [2,1,0,6,0,7,0,8,0,10,5,4] [] Required := by
  refine splitGap ?_ step238217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238218⟩, True.intro⟩, step238219⟩, True.intro⟩, step238220⟩, True.intro⟩, step238221⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93613 : Forces 13 101 10 [2,1,0,6,0,7,0,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step156583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156584⟩, True.intro⟩, step156585⟩, True.intro⟩, step156586⟩, True.intro⟩, step156587⟩, step156588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45372 : Forces 13 101 9 [2,1,0,6,0,7,0,8,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93613
  decide +kernel

theorem step156589 : Forces 13 101 11 [2,1,0,6,0,7,0,0,8,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step156590 : Forces 13 101 11 [2,1,10,6,0,7,0,0,8,0,5,4] [] Required := by
  refine priced 3 [(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step238222 : Forces 13 101 12 [2,1,0,6,10,7,0,0,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step238223 : Forces 13 101 12 [2,1,11,6,10,7,0,0,8,0,5,4] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step333575 : Forces 13 101 13 [2,1,0,6,10,7,11,0,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333576 : Forces 13 101 13 [2,1,12,6,10,7,11,0,8,0,5,4] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step333577 : Forces 13 101 13 [2,1,0,6,10,7,11,12,8,0,5,4] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step333578 : Forces 13 101 13 [2,1,0,6,10,7,11,0,8,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step238224 : Forces 13 101 12 [2,1,0,6,10,7,11,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step333575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333576⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333577⟩, True.intro⟩, step333578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333579 : Forces 13 101 13 [2,1,0,6,10,7,0,11,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step333580 : Forces 13 101 13 [2,1,12,6,10,7,0,11,8,0,5,4] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step333581 : Forces 13 101 13 [2,1,0,6,10,7,12,11,8,0,5,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step333582 : Forces 13 101 13 [2,1,0,6,10,7,0,11,8,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step238225 : Forces 13 101 12 [2,1,0,6,10,7,0,11,8,0,5,4] [] Required := by
  refine splitGap ?_ step333579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333580⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333581⟩, True.intro⟩, True.intro⟩, step333582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238226 : Forces 13 101 12 [2,1,0,6,10,7,0,0,8,11,5,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step156591 : Forces 13 101 11 [2,1,0,6,10,7,0,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step238222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238223⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238224⟩, step238225⟩, True.intro⟩, step238226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238227 : Forces 13 101 12 [2,1,0,6,0,7,10,0,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step238228 : Forces 13 101 12 [2,1,11,6,0,7,10,0,8,0,5,4] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step238229 : Forces 13 101 12 [2,1,0,6,11,7,10,0,8,0,5,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step333583 : Forces 13 101 13 [2,1,0,6,0,7,10,11,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step333584 : Forces 13 101 13 [2,1,12,6,0,7,10,11,8,0,5,4] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step333585 : Forces 13 101 13 [2,1,0,6,12,7,10,11,8,0,5,4] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step333586 : Forces 13 101 13 [2,1,0,6,0,7,10,11,8,12,5,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step238230 : Forces 13 101 12 [2,1,0,6,0,7,10,11,8,0,5,4] [] Required := by
  refine splitGap ?_ step333583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333584⟩, True.intro⟩, step333585⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333587 : Forces 13 101 13 [2,1,0,6,0,7,10,0,8,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step333588 : Forces 13 101 13 [2,1,12,6,0,7,10,0,8,11,5,4] [] Required := by
  refine collision 1 4 8 10 19 ?_
  decide +kernel

theorem step333589 : Forces 13 101 13 [2,1,0,6,12,7,10,0,8,11,5,4] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step333590 : Forces 13 101 13 [2,1,0,6,0,7,10,12,8,11,5,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step238231 : Forces 13 101 12 [2,1,0,6,0,7,10,0,8,11,5,4] [] Required := by
  refine splitGap ?_ step333587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333588⟩, True.intro⟩, step333589⟩, True.intro⟩, True.intro⟩, step333590⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156592 : Forces 13 101 11 [2,1,0,6,0,7,10,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step238227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238228⟩, True.intro⟩, step238229⟩, True.intro⟩, True.intro⟩, step238230⟩, True.intro⟩, step238231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238232 : Forces 13 101 12 [2,1,0,6,0,7,0,10,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step238233 : Forces 13 101 12 [2,1,11,6,0,7,0,10,8,0,5,4] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step238234 : Forces 13 101 12 [2,1,0,6,11,7,0,10,8,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step238235 : Forces 13 101 12 [2,1,0,6,0,7,11,10,8,0,5,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step238236 : Forces 13 101 12 [2,1,0,6,0,7,0,10,8,11,5,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step156593 : Forces 13 101 11 [2,1,0,6,0,7,0,10,8,0,5,4] [] Required := by
  refine splitGap ?_ step238232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238233⟩, True.intro⟩, step238234⟩, True.intro⟩, step238235⟩, True.intro⟩, True.intro⟩, step238236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238237 : Forces 13 101 12 [2,1,0,6,0,7,0,0,8,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step238238 : Forces 13 101 12 [2,1,11,6,0,7,0,0,8,10,5,4] [] Required := by
  refine collision 1 4 8 10 18 ?_
  decide +kernel

theorem step238239 : Forces 13 101 12 [2,1,0,6,11,7,0,0,8,10,5,4] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step238240 : Forces 13 101 12 [2,1,0,6,0,7,11,0,8,10,5,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step238241 : Forces 13 101 12 [2,1,0,6,0,7,0,11,8,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step156594 : Forces 13 101 11 [2,1,0,6,0,7,0,0,8,10,5,4] [] Required := by
  refine splitGap ?_ step238237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238238⟩, True.intro⟩, step238239⟩, True.intro⟩, step238240⟩, step238241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93614 : Forces 13 101 10 [2,1,0,6,0,7,0,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step156589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156590⟩, True.intro⟩, step156591⟩, True.intro⟩, step156592⟩, step156593⟩, True.intro⟩, step156594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45373 : Forces 13 101 9 [2,1,0,6,0,7,0,0,8,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93614
  decide +kernel

theorem step156595 : Forces 13 101 11 [2,1,0,6,0,7,0,0,0,8,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step156596 : Forces 13 101 11 [2,1,10,6,0,7,0,0,0,8,5,4] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step156597 : Forces 13 101 11 [2,1,0,6,10,7,0,0,0,8,5,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step156598 : Forces 13 101 11 [2,1,0,6,0,7,10,0,0,8,5,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step238242 : Forces 13 101 12 [2,1,0,6,0,7,0,10,0,8,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step238243 : Forces 13 101 12 [2,1,11,6,0,7,0,10,0,8,5,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step238244 : Forces 13 101 12 [2,1,0,6,11,7,0,10,0,8,5,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step333591 : Forces 13 101 13 [2,1,0,6,0,7,11,10,0,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step333592 : Forces 13 101 13 [2,1,12,6,0,7,11,10,0,8,5,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step333593 : Forces 13 101 13 [2,1,0,6,12,7,11,10,0,8,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step333594 : Forces 13 101 13 [2,1,0,6,0,7,11,10,12,8,5,4] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step238245 : Forces 13 101 12 [2,1,0,6,0,7,11,10,0,8,5,4] [] Required := by
  refine splitGap ?_ step333591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333592⟩, True.intro⟩, step333593⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333594⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238246 : Forces 13 101 12 [2,1,0,6,0,7,0,10,11,8,5,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step156599 : Forces 13 101 11 [2,1,0,6,0,7,0,10,0,8,5,4] [] Required := by
  refine splitGap ?_ step238242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238243⟩, True.intro⟩, step238244⟩, True.intro⟩, step238245⟩, True.intro⟩, step238246⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156600 : Forces 13 101 11 [2,1,0,6,0,7,0,0,10,8,5,4] [] Required := by
  refine priced 10002 [(1667,p 0x55120e61e314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step93615 : Forces 13 101 10 [2,1,0,6,0,7,0,0,0,8,5,4] [] Required := by
  refine splitGap ?_ step156595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156596⟩, True.intro⟩, step156597⟩, True.intro⟩, step156598⟩, step156599⟩, step156600⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45374 : Forces 13 101 9 [2,1,0,6,0,7,0,0,0,8,5,4] [] Required := by
  refine advance 10 12 ?_ step93615
  decide +kernel

theorem step20035 : Forces 13 101 8 [2,1,0,6,0,7,0,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step45368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45369⟩, True.intro⟩, step45370⟩, True.intro⟩, step45371⟩, step45372⟩, step45373⟩, step45374⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
