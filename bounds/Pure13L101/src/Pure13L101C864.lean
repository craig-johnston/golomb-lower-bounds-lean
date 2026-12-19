import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step69366 : Forces 13 101 10 [1,3,0,7,0,5,0,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step69367 : Forces 13 101 10 [1,3,9,7,0,5,0,0,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step126302 : Forces 13 101 11 [1,3,0,7,9,5,0,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step126303 : Forces 13 101 11 [1,3,10,7,9,5,0,0,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step200230 : Forces 13 101 12 [1,3,0,7,9,5,10,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step200231 : Forces 13 101 12 [1,3,11,7,9,5,10,0,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step200232 : Forces 13 101 12 [1,3,0,7,9,5,10,11,0,0,6,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step290402 : Forces 13 101 13 [1,3,0,7,9,5,10,0,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step290403 : Forces 13 101 13 [1,3,12,7,9,5,10,0,11,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step369619 : Forces 13 101 14 [1,3,0,7,9,5,10,12,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step369620 : Forces 13 101 14 [1,3,13,7,9,5,10,12,11,0,6,2] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step369621 : Forces 13 101 14 [1,3,0,7,9,5,10,12,11,13,6,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step290404 : Forces 13 101 13 [1,3,0,7,9,5,10,12,11,0,6,2] [] Required := by
  refine splitGap ?_ step369619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369620⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290405 : Forces 13 101 13 [1,3,0,7,9,5,10,0,11,12,6,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step200233 : Forces 13 101 12 [1,3,0,7,9,5,10,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step290402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290403⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290404⟩, True.intro⟩, step290405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290406 : Forces 13 101 13 [1,3,0,7,9,5,10,0,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step290407 : Forces 13 101 13 [1,3,12,7,9,5,10,0,0,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step369622 : Forces 13 101 14 [1,3,0,7,9,5,10,12,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step369623 : Forces 13 101 14 [1,3,13,7,9,5,10,12,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step369624 : Forces 13 101 14 [1,3,0,7,9,5,10,12,13,11,6,2] [] Required := by
  refine collision 4 7 8 10 24 ?_
  decide +kernel

theorem step290408 : Forces 13 101 13 [1,3,0,7,9,5,10,12,0,11,6,2] [] Required := by
  refine splitGap ?_ step369622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369623⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290409 : Forces 13 101 13 [1,3,0,7,9,5,10,0,12,11,6,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step200234 : Forces 13 101 12 [1,3,0,7,9,5,10,0,0,11,6,2] [] Required := by
  refine splitGap ?_ step290406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290407⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290408⟩, step290409⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126304 : Forces 13 101 11 [1,3,0,7,9,5,10,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step200230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200231⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200232⟩, step200233⟩, step200234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200235 : Forces 13 101 12 [1,3,0,7,9,5,0,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step200236 : Forces 13 101 12 [1,3,11,7,9,5,0,10,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step200237 : Forces 13 101 12 [1,3,0,7,9,5,11,10,0,0,6,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step200238 : Forces 13 101 12 [1,3,0,7,9,5,0,10,11,0,6,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step290410 : Forces 13 101 13 [1,3,0,7,9,5,0,10,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step290411 : Forces 13 101 13 [1,3,12,7,9,5,0,10,0,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step290412 : Forces 13 101 13 [1,3,0,7,9,5,12,10,0,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step369625 : Forces 13 101 14 [1,3,0,7,9,5,0,10,12,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step369626 : Forces 13 101 14 [1,3,13,7,9,5,0,10,12,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step369627 : Forces 13 101 14 [1,3,0,7,9,5,13,10,12,11,6,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step290413 : Forces 13 101 13 [1,3,0,7,9,5,0,10,12,11,6,2] [] Required := by
  refine splitGap ?_ step369625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369626⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369627⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200239 : Forces 13 101 12 [1,3,0,7,9,5,0,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step290410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290411⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290412⟩, True.intro⟩, step290413⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126305 : Forces 13 101 11 [1,3,0,7,9,5,0,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step200235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200236⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200237⟩, True.intro⟩, step200238⟩, step200239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200240 : Forces 13 101 12 [1,3,0,7,9,5,0,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step200241 : Forces 13 101 12 [1,3,11,7,9,5,0,0,10,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step200242 : Forces 13 101 12 [1,3,0,7,9,5,11,0,10,0,6,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step200243 : Forces 13 101 12 [1,3,0,7,9,5,0,11,10,0,6,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step200244 : Forces 13 101 12 [1,3,0,7,9,5,0,0,10,11,6,2] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step126306 : Forces 13 101 11 [1,3,0,7,9,5,0,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step200240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200241⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200242⟩, step200243⟩, True.intro⟩, step200244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126307 : Forces 13 101 11 [1,3,0,7,9,5,0,0,0,10,6,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step69368 : Forces 13 101 10 [1,3,0,7,9,5,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step126302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126303⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126304⟩, step126305⟩, step126306⟩, step126307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126308 : Forces 13 101 11 [1,3,0,7,0,5,9,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step126309 : Forces 13 101 11 [1,3,10,7,0,5,9,0,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step200245 : Forces 13 101 12 [1,3,0,7,10,5,9,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step200246 : Forces 13 101 12 [1,3,11,7,10,5,9,0,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step290414 : Forces 13 101 13 [1,3,0,7,10,5,9,11,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step290415 : Forces 13 101 13 [1,3,12,7,10,5,9,11,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step369628 : Forces 13 101 14 [1,3,0,7,10,5,9,11,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step369629 : Forces 13 101 14 [1,3,13,7,10,5,9,11,12,0,6,2] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step369630 : Forces 13 101 14 [1,3,0,7,10,5,9,11,12,13,6,2] [] Required := by
  refine collision 3 7 8 11 31 ?_
  decide +kernel

theorem step290416 : Forces 13 101 13 [1,3,0,7,10,5,9,11,12,0,6,2] [] Required := by
  refine splitGap ?_ step369628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369629⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290417 : Forces 13 101 13 [1,3,0,7,10,5,9,11,0,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step200247 : Forces 13 101 12 [1,3,0,7,10,5,9,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step290414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290415⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290416⟩, step290417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290418 : Forces 13 101 13 [1,3,0,7,10,5,9,0,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step290419 : Forces 13 101 13 [1,3,12,7,10,5,9,0,11,0,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step369631 : Forces 13 101 14 [1,3,0,7,10,5,9,12,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step369632 : Forces 13 101 14 [1,3,13,7,10,5,9,12,11,0,6,2] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step369633 : Forces 13 101 14 [1,3,0,7,10,5,9,12,11,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step290420 : Forces 13 101 13 [1,3,0,7,10,5,9,12,11,0,6,2] [] Required := by
  refine splitGap ?_ step369631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369632⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290421 : Forces 13 101 13 [1,3,0,7,10,5,9,0,11,12,6,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step200248 : Forces 13 101 12 [1,3,0,7,10,5,9,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step290418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290419⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290420⟩, True.intro⟩, step290421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200249 : Forces 13 101 12 [1,3,0,7,10,5,9,0,0,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step126310 : Forces 13 101 11 [1,3,0,7,10,5,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step200245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200246⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200247⟩, step200248⟩, step200249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200250 : Forces 13 101 12 [1,3,0,7,0,5,9,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step200251 : Forces 13 101 12 [1,3,11,7,0,5,9,10,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step290422 : Forces 13 101 13 [1,3,0,7,11,5,9,10,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step290423 : Forces 13 101 13 [1,3,12,7,11,5,9,10,0,0,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step369634 : Forces 13 101 14 [1,3,0,7,11,5,9,10,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step369635 : Forces 13 101 14 [1,3,13,7,11,5,9,10,12,0,6,2] [] Required := by
  refine collision 2 5 6 9 31 ?_
  decide +kernel

theorem step369636 : Forces 13 101 14 [1,3,0,7,11,5,9,10,12,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step290424 : Forces 13 101 13 [1,3,0,7,11,5,9,10,12,0,6,2] [] Required := by
  refine splitGap ?_ step369634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369635⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290425 : Forces 13 101 13 [1,3,0,7,11,5,9,10,0,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step200252 : Forces 13 101 12 [1,3,0,7,11,5,9,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step290422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290423⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290424⟩, step290425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290426 : Forces 13 101 13 [1,3,0,7,0,5,9,10,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step290427 : Forces 13 101 13 [1,3,12,7,0,5,9,10,11,0,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step290428 : Forces 13 101 13 [1,3,0,7,12,5,9,10,11,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step369637 : Forces 13 101 14 [1,3,0,7,0,5,9,10,11,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step369638 : Forces 13 101 14 [1,3,13,7,0,5,9,10,11,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step369639 : Forces 13 101 14 [1,3,0,7,13,5,9,10,11,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step290429 : Forces 13 101 13 [1,3,0,7,0,5,9,10,11,12,6,2] [] Required := by
  refine splitGap ?_ step369637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369638⟩, True.intro⟩, step369639⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200253 : Forces 13 101 12 [1,3,0,7,0,5,9,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step290426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290427⟩, True.intro⟩, step290428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200254 : Forces 13 101 12 [1,3,0,7,0,5,9,10,0,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step126311 : Forces 13 101 11 [1,3,0,7,0,5,9,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step200250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200251⟩, True.intro⟩, step200252⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200253⟩, step200254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200255 : Forces 13 101 12 [1,3,0,7,0,5,9,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step200256 : Forces 13 101 12 [1,3,11,7,0,5,9,0,10,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step290430 : Forces 13 101 13 [1,3,0,7,11,5,9,0,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step290431 : Forces 13 101 13 [1,3,12,7,11,5,9,0,10,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step369640 : Forces 13 101 14 [1,3,0,7,11,5,9,12,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step369641 : Forces 13 101 14 [1,3,13,7,11,5,9,12,10,0,6,2] [] Required := by
  refine collision 2 5 6 9 31 ?_
  decide +kernel

theorem step369642 : Forces 13 101 14 [1,3,0,7,11,5,9,12,10,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step290432 : Forces 13 101 13 [1,3,0,7,11,5,9,12,10,0,6,2] [] Required := by
  refine splitGap ?_ step369640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290433 : Forces 13 101 13 [1,3,0,7,11,5,9,0,10,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step200257 : Forces 13 101 12 [1,3,0,7,11,5,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step290430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290431⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290432⟩, True.intro⟩, step290433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290434 : Forces 13 101 13 [1,3,0,7,0,5,9,11,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step369643 : Forces 13 101 14 [1,3,12,7,0,5,9,11,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step369644 : Forces 13 101 14 [1,3,12,7,13,5,9,11,10,0,6,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step369645 : Forces 13 101 14 [1,3,12,7,0,5,9,11,10,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step290435 : Forces 13 101 13 [1,3,12,7,0,5,9,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step369643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369644⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369646 : Forces 13 101 14 [1,3,0,7,12,5,9,11,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step369647 : Forces 13 101 14 [1,3,13,7,12,5,9,11,10,0,6,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step369648 : Forces 13 101 14 [1,3,0,7,12,5,9,11,10,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step290436 : Forces 13 101 13 [1,3,0,7,12,5,9,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step369646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369647⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290437 : Forces 13 101 13 [1,3,0,7,0,5,9,11,10,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step200258 : Forces 13 101 12 [1,3,0,7,0,5,9,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step290434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290435⟩, True.intro⟩, step290436⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290438 : Forces 13 101 13 [1,3,0,7,0,5,9,0,10,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step290439 : Forces 13 101 13 [1,3,12,7,0,5,9,0,10,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step290440 : Forces 13 101 13 [1,3,0,7,12,5,9,0,10,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step290441 : Forces 13 101 13 [1,3,0,7,0,5,9,12,10,11,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step200259 : Forces 13 101 12 [1,3,0,7,0,5,9,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step290438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290439⟩, True.intro⟩, step290440⟩, True.intro⟩, True.intro⟩, step290441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126312 : Forces 13 101 11 [1,3,0,7,0,5,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step200255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200256⟩, True.intro⟩, step200257⟩, True.intro⟩, True.intro⟩, step200258⟩, True.intro⟩, step200259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200260 : Forces 13 101 12 [1,3,0,7,0,5,9,0,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step200261 : Forces 13 101 12 [1,3,11,7,0,5,9,0,0,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step200262 : Forces 13 101 12 [1,3,0,7,11,5,9,0,0,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step290442 : Forces 13 101 13 [1,3,0,7,0,5,9,11,0,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step290443 : Forces 13 101 13 [1,3,12,7,0,5,9,11,0,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step369649 : Forces 13 101 14 [1,3,0,7,12,5,9,11,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step369650 : Forces 13 101 14 [1,3,13,7,12,5,9,11,0,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step369651 : Forces 13 101 14 [1,3,0,7,12,5,9,11,13,10,6,2] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step290444 : Forces 13 101 13 [1,3,0,7,12,5,9,11,0,10,6,2] [] Required := by
  refine splitGap ?_ step369649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369651⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369652 : Forces 13 101 14 [1,3,0,7,0,5,9,11,12,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step369653 : Forces 13 101 14 [1,3,13,7,0,5,9,11,12,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step369654 : Forces 13 101 14 [1,3,0,7,13,5,9,11,12,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step290445 : Forces 13 101 13 [1,3,0,7,0,5,9,11,12,10,6,2] [] Required := by
  refine splitGap ?_ step369652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369653⟩, True.intro⟩, step369654⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200263 : Forces 13 101 12 [1,3,0,7,0,5,9,11,0,10,6,2] [] Required := by
  refine splitGap ?_ step290442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290443⟩, True.intro⟩, step290444⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290445⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290446 : Forces 13 101 13 [1,3,0,7,0,5,9,0,11,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step290447 : Forces 13 101 13 [1,3,12,7,0,5,9,0,11,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step369655 : Forces 13 101 14 [1,3,0,7,12,5,9,0,11,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step369656 : Forces 13 101 14 [1,3,13,7,12,5,9,0,11,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step369657 : Forces 13 101 14 [1,3,0,7,12,5,9,13,11,10,6,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step290448 : Forces 13 101 13 [1,3,0,7,12,5,9,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step369655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369656⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369657⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290449 : Forces 13 101 13 [1,3,0,7,0,5,9,12,11,10,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step200264 : Forces 13 101 12 [1,3,0,7,0,5,9,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step290446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290447⟩, True.intro⟩, step290448⟩, True.intro⟩, True.intro⟩, step290449⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126313 : Forces 13 101 11 [1,3,0,7,0,5,9,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step200260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200261⟩, True.intro⟩, step200262⟩, True.intro⟩, True.intro⟩, step200263⟩, step200264⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69369 : Forces 13 101 10 [1,3,0,7,0,5,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step126308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126309⟩, True.intro⟩, step126310⟩, True.intro⟩, True.intro⟩, step126311⟩, step126312⟩, step126313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126314 : Forces 13 101 11 [1,3,0,7,0,5,0,9,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step126315 : Forces 13 101 11 [1,3,10,7,0,5,0,9,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step200265 : Forces 13 101 12 [1,3,0,7,10,5,0,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step200266 : Forces 13 101 12 [1,3,11,7,10,5,0,9,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step290450 : Forces 13 101 13 [1,3,0,7,10,5,11,9,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step290451 : Forces 13 101 13 [1,3,12,7,10,5,11,9,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step369658 : Forces 13 101 14 [1,3,0,7,10,5,11,9,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step369659 : Forces 13 101 14 [1,3,13,7,10,5,11,9,12,0,6,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step369660 : Forces 13 101 14 [1,3,0,7,10,5,11,9,12,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step290452 : Forces 13 101 13 [1,3,0,7,10,5,11,9,12,0,6,2] [] Required := by
  refine splitGap ?_ step369658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369659⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290453 : Forces 13 101 13 [1,3,0,7,10,5,11,9,0,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step200267 : Forces 13 101 12 [1,3,0,7,10,5,11,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step290450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290451⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290452⟩, step290453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290454 : Forces 13 101 13 [1,3,0,7,10,5,0,9,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step290455 : Forces 13 101 13 [1,3,12,7,10,5,0,9,11,0,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step290456 : Forces 13 101 13 [1,3,0,7,10,5,12,9,11,0,6,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step290457 : Forces 13 101 13 [1,3,0,7,10,5,0,9,11,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step200268 : Forces 13 101 12 [1,3,0,7,10,5,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step290454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290455⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290456⟩, True.intro⟩, True.intro⟩, step290457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200269 : Forces 13 101 12 [1,3,0,7,10,5,0,9,0,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step126316 : Forces 13 101 11 [1,3,0,7,10,5,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step200265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200266⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200267⟩, True.intro⟩, step200268⟩, step200269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200270 : Forces 13 101 12 [1,3,0,7,0,5,10,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step200271 : Forces 13 101 12 [1,3,11,7,0,5,10,9,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step290458 : Forces 13 101 13 [1,3,0,7,11,5,10,9,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step290459 : Forces 13 101 13 [1,3,12,7,11,5,10,9,0,0,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step369661 : Forces 13 101 14 [1,3,0,7,11,5,10,9,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step369662 : Forces 13 101 14 [1,3,13,7,11,5,10,9,12,0,6,2] [] Required := by
  refine collision 2 5 6 9 31 ?_
  decide +kernel

theorem step369663 : Forces 13 101 14 [1,3,0,7,11,5,10,9,12,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step290460 : Forces 13 101 13 [1,3,0,7,11,5,10,9,12,0,6,2] [] Required := by
  refine splitGap ?_ step369661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369662⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290461 : Forces 13 101 13 [1,3,0,7,11,5,10,9,0,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step200272 : Forces 13 101 12 [1,3,0,7,11,5,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step290458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290460⟩, step290461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290462 : Forces 13 101 13 [1,3,0,7,0,5,10,9,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step290463 : Forces 13 101 13 [1,3,12,7,0,5,10,9,11,0,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step290464 : Forces 13 101 13 [1,3,0,7,12,5,10,9,11,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step290465 : Forces 13 101 13 [1,3,0,7,0,5,10,9,11,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step200273 : Forces 13 101 12 [1,3,0,7,0,5,10,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step290462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290463⟩, True.intro⟩, step290464⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200274 : Forces 13 101 12 [1,3,0,7,0,5,10,9,0,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step126317 : Forces 13 101 11 [1,3,0,7,0,5,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step200270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200271⟩, True.intro⟩, step200272⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200273⟩, step200274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200275 : Forces 13 101 12 [1,3,0,7,0,5,0,9,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step290466 : Forces 13 101 13 [1,3,11,7,0,5,0,9,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step290467 : Forces 13 101 13 [1,3,11,7,12,5,0,9,10,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step290468 : Forces 13 101 13 [1,3,11,7,0,5,12,9,10,0,6,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step290469 : Forces 13 101 13 [1,3,11,7,0,5,0,9,10,12,6,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step200276 : Forces 13 101 12 [1,3,11,7,0,5,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step290466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290467⟩, True.intro⟩, step290468⟩, True.intro⟩, True.intro⟩, step290469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290470 : Forces 13 101 13 [1,3,0,7,11,5,0,9,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step290471 : Forces 13 101 13 [1,3,12,7,11,5,0,9,10,0,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step369664 : Forces 13 101 14 [1,3,0,7,11,5,12,9,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step369665 : Forces 13 101 14 [1,3,13,7,11,5,12,9,10,0,6,2] [] Required := by
  refine collision 2 5 6 9 31 ?_
  decide +kernel

theorem step369666 : Forces 13 101 14 [1,3,0,7,11,5,12,9,10,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step290472 : Forces 13 101 13 [1,3,0,7,11,5,12,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step369664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369665⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290473 : Forces 13 101 13 [1,3,0,7,11,5,0,9,10,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step200277 : Forces 13 101 12 [1,3,0,7,11,5,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step290470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290471⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290472⟩, True.intro⟩, True.intro⟩, step290473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290474 : Forces 13 101 13 [1,3,0,7,0,5,11,9,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step290475 : Forces 13 101 13 [1,3,12,7,0,5,11,9,10,0,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step290476 : Forces 13 101 13 [1,3,0,7,12,5,11,9,10,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step290477 : Forces 13 101 13 [1,3,0,7,0,5,11,9,10,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step200278 : Forces 13 101 12 [1,3,0,7,0,5,11,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step290474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290475⟩, True.intro⟩, step290476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200279 : Forces 13 101 12 [1,3,0,7,0,5,0,9,10,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step126318 : Forces 13 101 11 [1,3,0,7,0,5,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step200275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200276⟩, True.intro⟩, step200277⟩, True.intro⟩, step200278⟩, True.intro⟩, True.intro⟩, step200279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200280 : Forces 13 101 12 [1,3,0,7,0,5,0,9,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step200281 : Forces 13 101 12 [1,3,11,7,0,5,0,9,0,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step200282 : Forces 13 101 12 [1,3,0,7,11,5,0,9,0,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step200283 : Forces 13 101 12 [1,3,0,7,0,5,11,9,0,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step290478 : Forces 13 101 13 [1,3,0,7,0,5,0,9,11,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step290479 : Forces 13 101 13 [1,3,12,7,0,5,0,9,11,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step369667 : Forces 13 101 14 [1,3,0,7,12,5,0,9,11,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step369668 : Forces 13 101 14 [1,3,13,7,12,5,0,9,11,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step369669 : Forces 13 101 14 [1,3,0,7,12,5,13,9,11,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step290480 : Forces 13 101 13 [1,3,0,7,12,5,0,9,11,10,6,2] [] Required := by
  refine splitGap ?_ step369667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369668⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369669⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290481 : Forces 13 101 13 [1,3,0,7,0,5,12,9,11,10,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step200284 : Forces 13 101 12 [1,3,0,7,0,5,0,9,11,10,6,2] [] Required := by
  refine splitGap ?_ step290478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290479⟩, True.intro⟩, step290480⟩, True.intro⟩, step290481⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126319 : Forces 13 101 11 [1,3,0,7,0,5,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step200280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200281⟩, True.intro⟩, step200282⟩, True.intro⟩, step200283⟩, True.intro⟩, step200284⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69370 : Forces 13 101 10 [1,3,0,7,0,5,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step126314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126315⟩, True.intro⟩, step126316⟩, True.intro⟩, step126317⟩, True.intro⟩, step126318⟩, step126319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126320 : Forces 13 101 11 [1,3,0,7,0,5,0,0,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step126321 : Forces 13 101 11 [1,3,10,7,0,5,0,0,9,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x3252924d120e61a3148)] ?_
  decide +kernel

theorem step200285 : Forces 13 101 12 [1,3,0,7,10,5,0,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step200286 : Forces 13 101 12 [1,3,11,7,10,5,0,0,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step290482 : Forces 13 101 13 [1,3,0,7,10,5,11,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step290483 : Forces 13 101 13 [1,3,12,7,10,5,11,0,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step369670 : Forces 13 101 14 [1,3,0,7,10,5,11,12,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step369671 : Forces 13 101 14 [1,3,13,7,10,5,11,12,9,0,6,2] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step369672 : Forces 13 101 14 [1,3,0,7,10,5,11,12,9,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step290484 : Forces 13 101 13 [1,3,0,7,10,5,11,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step369670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369671⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369673 : Forces 13 101 14 [1,3,0,7,10,5,11,0,9,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step369674 : Forces 13 101 14 [1,3,13,7,10,5,11,0,9,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step369675 : Forces 13 101 14 [1,3,0,7,10,5,11,13,9,12,6,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step290485 : Forces 13 101 13 [1,3,0,7,10,5,11,0,9,12,6,2] [] Required := by
  refine splitGap ?_ step369673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369674⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369675⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200287 : Forces 13 101 12 [1,3,0,7,10,5,11,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step290482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290483⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290484⟩, True.intro⟩, step290485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290486 : Forces 13 101 13 [1,3,0,7,10,5,0,11,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step290487 : Forces 13 101 13 [1,3,12,7,10,5,0,11,9,0,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step290488 : Forces 13 101 13 [1,3,0,7,10,5,12,11,9,0,6,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step290489 : Forces 13 101 13 [1,3,0,7,10,5,0,11,9,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step200288 : Forces 13 101 12 [1,3,0,7,10,5,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step290486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290487⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290488⟩, True.intro⟩, True.intro⟩, step290489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200289 : Forces 13 101 12 [1,3,0,7,10,5,0,0,9,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step126322 : Forces 13 101 11 [1,3,0,7,10,5,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step200285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200286⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200287⟩, step200288⟩, True.intro⟩, step200289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200290 : Forces 13 101 12 [1,3,0,7,0,5,10,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step200291 : Forces 13 101 12 [1,3,11,7,0,5,10,0,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step290490 : Forces 13 101 13 [1,3,0,7,11,5,10,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step290491 : Forces 13 101 13 [1,3,12,7,11,5,10,0,9,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step369676 : Forces 13 101 14 [1,3,0,7,11,5,10,12,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step369677 : Forces 13 101 14 [1,3,13,7,11,5,10,12,9,0,6,2] [] Required := by
  refine collision 2 5 6 9 31 ?_
  decide +kernel

theorem step369678 : Forces 13 101 14 [1,3,0,7,11,5,10,12,9,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step290492 : Forces 13 101 13 [1,3,0,7,11,5,10,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step369676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369677⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290493 : Forces 13 101 13 [1,3,0,7,11,5,10,0,9,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step200292 : Forces 13 101 12 [1,3,0,7,11,5,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step290490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290492⟩, True.intro⟩, step290493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290494 : Forces 13 101 13 [1,3,0,7,0,5,10,11,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step290495 : Forces 13 101 13 [1,3,12,7,0,5,10,11,9,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step369679 : Forces 13 101 14 [1,3,0,7,12,5,10,11,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step369680 : Forces 13 101 14 [1,3,13,7,12,5,10,11,9,0,6,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step369681 : Forces 13 101 14 [1,3,0,7,12,5,10,11,9,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step290496 : Forces 13 101 13 [1,3,0,7,12,5,10,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step369679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369680⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290497 : Forces 13 101 13 [1,3,0,7,0,5,10,11,9,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step200293 : Forces 13 101 12 [1,3,0,7,0,5,10,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step290494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290495⟩, True.intro⟩, step290496⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290498 : Forces 13 101 13 [1,3,0,7,0,5,10,0,9,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step290499 : Forces 13 101 13 [1,3,12,7,0,5,10,0,9,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step290500 : Forces 13 101 13 [1,3,0,7,12,5,10,0,9,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step369682 : Forces 13 101 14 [1,3,0,7,0,5,10,12,9,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step369683 : Forces 13 101 14 [1,3,13,7,0,5,10,12,9,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step369684 : Forces 13 101 14 [1,3,0,7,13,5,10,12,9,11,6,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step290501 : Forces 13 101 13 [1,3,0,7,0,5,10,12,9,11,6,2] [] Required := by
  refine splitGap ?_ step369682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369683⟩, True.intro⟩, step369684⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200294 : Forces 13 101 12 [1,3,0,7,0,5,10,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step290498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290499⟩, True.intro⟩, step290500⟩, True.intro⟩, True.intro⟩, step290501⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126323 : Forces 13 101 11 [1,3,0,7,0,5,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step200290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200291⟩, True.intro⟩, step200292⟩, True.intro⟩, True.intro⟩, step200293⟩, True.intro⟩, step200294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200295 : Forces 13 101 12 [1,3,0,7,0,5,0,10,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step290502 : Forces 13 101 13 [1,3,11,7,0,5,0,10,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step290503 : Forces 13 101 13 [1,3,11,7,12,5,0,10,9,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step290504 : Forces 13 101 13 [1,3,11,7,0,5,12,10,9,0,6,2] [] Required := by
  refine collision 0 4 6 8 22 ?_
  decide +kernel

theorem step290505 : Forces 13 101 13 [1,3,11,7,0,5,0,10,9,12,6,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step200296 : Forces 13 101 12 [1,3,11,7,0,5,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step290502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290503⟩, True.intro⟩, step290504⟩, True.intro⟩, True.intro⟩, step290505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290506 : Forces 13 101 13 [1,3,0,7,11,5,0,10,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step290507 : Forces 13 101 13 [1,3,12,7,11,5,0,10,9,0,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step369685 : Forces 13 101 14 [1,3,0,7,11,5,12,10,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step369686 : Forces 13 101 14 [1,3,13,7,11,5,12,10,9,0,6,2] [] Required := by
  refine collision 2 5 6 9 31 ?_
  decide +kernel

theorem step369687 : Forces 13 101 14 [1,3,0,7,11,5,12,10,9,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step290508 : Forces 13 101 13 [1,3,0,7,11,5,12,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step369685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369686⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290509 : Forces 13 101 13 [1,3,0,7,11,5,0,10,9,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step200297 : Forces 13 101 12 [1,3,0,7,11,5,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step290506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290507⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290508⟩, True.intro⟩, True.intro⟩, step290509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290510 : Forces 13 101 13 [1,3,0,7,0,5,11,10,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step290511 : Forces 13 101 13 [1,3,12,7,0,5,11,10,9,0,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step290512 : Forces 13 101 13 [1,3,0,7,12,5,11,10,9,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step290513 : Forces 13 101 13 [1,3,0,7,0,5,11,10,9,12,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step200298 : Forces 13 101 12 [1,3,0,7,0,5,11,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step290510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290511⟩, True.intro⟩, step290512⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200299 : Forces 13 101 12 [1,3,0,7,0,5,0,10,9,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step126324 : Forces 13 101 11 [1,3,0,7,0,5,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step200295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200296⟩, True.intro⟩, step200297⟩, True.intro⟩, step200298⟩, True.intro⟩, True.intro⟩, step200299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200300 : Forces 13 101 12 [1,3,0,7,0,5,0,0,9,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step200301 : Forces 13 101 12 [1,3,11,7,0,5,0,0,9,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step200302 : Forces 13 101 12 [1,3,0,7,11,5,0,0,9,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step200303 : Forces 13 101 12 [1,3,0,7,0,5,11,0,9,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step290514 : Forces 13 101 13 [1,3,0,7,0,5,0,11,9,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step290515 : Forces 13 101 13 [1,3,12,7,0,5,0,11,9,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step290516 : Forces 13 101 13 [1,3,0,7,12,5,0,11,9,10,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step369688 : Forces 13 101 14 [1,3,0,7,0,5,12,11,9,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step369689 : Forces 13 101 14 [1,3,13,7,0,5,12,11,9,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step369690 : Forces 13 101 14 [1,3,0,7,13,5,12,11,9,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step290517 : Forces 13 101 13 [1,3,0,7,0,5,12,11,9,10,6,2] [] Required := by
  refine splitGap ?_ step369688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369689⟩, True.intro⟩, step369690⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200304 : Forces 13 101 12 [1,3,0,7,0,5,0,11,9,10,6,2] [] Required := by
  refine splitGap ?_ step290514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290515⟩, True.intro⟩, step290516⟩, True.intro⟩, step290517⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126325 : Forces 13 101 11 [1,3,0,7,0,5,0,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step200300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200301⟩, True.intro⟩, step200302⟩, True.intro⟩, step200303⟩, step200304⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69371 : Forces 13 101 10 [1,3,0,7,0,5,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step126320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126321⟩, True.intro⟩, step126322⟩, True.intro⟩, step126323⟩, step126324⟩, True.intro⟩, step126325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126326 : Forces 13 101 11 [1,3,0,7,0,5,0,0,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step126327 : Forces 13 101 11 [1,3,10,7,0,5,0,0,0,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step126328 : Forces 13 101 11 [1,3,0,7,10,5,0,0,0,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step126329 : Forces 13 101 11 [1,3,0,7,0,5,10,0,0,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step200305 : Forces 13 101 12 [1,3,0,7,0,5,0,10,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step200306 : Forces 13 101 12 [1,3,11,7,0,5,0,10,0,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step290518 : Forces 13 101 13 [1,3,0,7,11,5,0,10,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step290519 : Forces 13 101 13 [1,3,12,7,11,5,0,10,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step290520 : Forces 13 101 13 [1,3,0,7,11,5,12,10,0,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step369691 : Forces 13 101 14 [1,3,0,7,11,5,0,10,12,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step369692 : Forces 13 101 14 [1,3,13,7,11,5,0,10,12,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step369693 : Forces 13 101 14 [1,3,0,7,11,5,13,10,12,9,6,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step290521 : Forces 13 101 13 [1,3,0,7,11,5,0,10,12,9,6,2] [] Required := by
  refine splitGap ?_ step369691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369692⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369693⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200307 : Forces 13 101 12 [1,3,0,7,11,5,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step290518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290519⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290520⟩, True.intro⟩, step290521⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290522 : Forces 13 101 13 [1,3,0,7,0,5,11,10,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step290523 : Forces 13 101 13 [1,3,12,7,0,5,11,10,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step290524 : Forces 13 101 13 [1,3,0,7,12,5,11,10,0,9,6,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step290525 : Forces 13 101 13 [1,3,0,7,0,5,11,10,12,9,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step200308 : Forces 13 101 12 [1,3,0,7,0,5,11,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step290522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290523⟩, True.intro⟩, step290524⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290525⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290526 : Forces 13 101 13 [1,3,0,7,0,5,0,10,11,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step290527 : Forces 13 101 13 [1,3,12,7,0,5,0,10,11,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step290528 : Forces 13 101 13 [1,3,0,7,12,5,0,10,11,9,6,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step290529 : Forces 13 101 13 [1,3,0,7,0,5,12,10,11,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step200309 : Forces 13 101 12 [1,3,0,7,0,5,0,10,11,9,6,2] [] Required := by
  refine splitGap ?_ step290526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290527⟩, True.intro⟩, step290528⟩, True.intro⟩, step290529⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126330 : Forces 13 101 11 [1,3,0,7,0,5,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step200305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200306⟩, True.intro⟩, step200307⟩, True.intro⟩, step200308⟩, True.intro⟩, step200309⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200310 : Forces 13 101 12 [1,3,0,7,0,5,0,0,10,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step200311 : Forces 13 101 12 [1,3,11,7,0,5,0,0,10,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step290530 : Forces 13 101 13 [1,3,0,7,11,5,0,0,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step290531 : Forces 13 101 13 [1,3,12,7,11,5,0,0,10,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step290532 : Forces 13 101 13 [1,3,0,7,11,5,12,0,10,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step369694 : Forces 13 101 14 [1,3,0,7,11,5,0,12,10,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step369695 : Forces 13 101 14 [1,3,13,7,11,5,0,12,10,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step369696 : Forces 13 101 14 [1,3,0,7,11,5,13,12,10,9,6,2] [] Required := by
  refine collision 6 8 8 11 25 ?_
  decide +kernel

theorem step290533 : Forces 13 101 13 [1,3,0,7,11,5,0,12,10,9,6,2] [] Required := by
  refine splitGap ?_ step369694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369695⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369696⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200312 : Forces 13 101 12 [1,3,0,7,11,5,0,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step290530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290531⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290532⟩, step290533⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290534 : Forces 13 101 13 [1,3,0,7,0,5,11,0,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step290535 : Forces 13 101 13 [1,3,12,7,0,5,11,0,10,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step290536 : Forces 13 101 13 [1,3,0,7,12,5,11,0,10,9,6,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step369697 : Forces 13 101 14 [1,3,0,7,0,5,11,12,10,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step369698 : Forces 13 101 14 [1,3,13,7,0,5,11,12,10,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step369699 : Forces 13 101 14 [1,3,0,7,13,5,11,12,10,9,6,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step290537 : Forces 13 101 13 [1,3,0,7,0,5,11,12,10,9,6,2] [] Required := by
  refine splitGap ?_ step369697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369698⟩, True.intro⟩, step369699⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200313 : Forces 13 101 12 [1,3,0,7,0,5,11,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step290534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290535⟩, True.intro⟩, step290536⟩, True.intro⟩, True.intro⟩, step290537⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290538 : Forces 13 101 13 [1,3,0,7,0,5,0,11,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step290539 : Forces 13 101 13 [1,3,12,7,0,5,0,11,10,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step290540 : Forces 13 101 13 [1,3,0,7,12,5,0,11,10,9,6,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step290541 : Forces 13 101 13 [1,3,0,7,0,5,12,11,10,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step200314 : Forces 13 101 12 [1,3,0,7,0,5,0,11,10,9,6,2] [] Required := by
  refine splitGap ?_ step290538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290539⟩, True.intro⟩, step290540⟩, True.intro⟩, step290541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126331 : Forces 13 101 11 [1,3,0,7,0,5,0,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step200310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200311⟩, True.intro⟩, step200312⟩, True.intro⟩, step200313⟩, step200314⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69372 : Forces 13 101 10 [1,3,0,7,0,5,0,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step126326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126327⟩, True.intro⟩, step126328⟩, True.intro⟩, step126329⟩, step126330⟩, step126331⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32470 : Forces 13 101 9 [1,3,0,7,0,5,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step69366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69367⟩, True.intro⟩, step69368⟩, True.intro⟩, step69369⟩, step69370⟩, step69371⟩, step69372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14501 : Forces 13 101 8 [1,3,0,7,0,5,0,0,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step32470
  decide +kernel

end Pure13L101
