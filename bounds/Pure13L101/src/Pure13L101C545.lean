import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step62768 : Forces 13 101 10 [1,3,0,8,6,0,0,0,0,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x6596534c831439882c518828c2),(1,p 0x6594d3447314318824418820c2),(1,p 0x329a689e318a1c318818c2)] ?_
  decide +kernel

theorem step62769 : Forces 13 101 10 [1,3,9,8,6,0,0,0,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x6596534c83143988),(1,p 0x6594d34473143188),(1,p 0x329a689e318a)] ?_
  decide +kernel

theorem step115990 : Forces 13 101 11 [1,3,0,8,6,9,0,0,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step115991 : Forces 13 101 11 [1,3,10,8,6,9,0,0,0,0,2,5] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step184468 : Forces 13 101 12 [1,3,0,8,6,9,10,0,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step184469 : Forces 13 101 12 [1,3,11,8,6,9,10,0,0,0,2,5] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step272254 : Forces 13 101 13 [1,3,0,8,6,9,10,11,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step272255 : Forces 13 101 13 [1,3,12,8,6,9,10,11,0,0,2,5] [] Required := by
  refine collision 0 5 5 8 30 ?_
  decide +kernel

theorem step272256 : Forces 13 101 13 [1,3,0,8,6,9,10,11,12,0,2,5] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step272257 : Forces 13 101 13 [1,3,0,8,6,9,10,11,0,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step184470 : Forces 13 101 12 [1,3,0,8,6,9,10,11,0,0,2,5] [] Required := by
  refine splitGap ?_ step272254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272255⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272256⟩, step272257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272258 : Forces 13 101 13 [1,3,0,8,6,9,10,0,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step272259 : Forces 13 101 13 [1,3,12,8,6,9,10,0,11,0,2,5] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step272260 : Forces 13 101 13 [1,3,0,8,6,9,10,12,11,0,2,5] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step272261 : Forces 13 101 13 [1,3,0,8,6,9,10,0,11,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step184471 : Forces 13 101 12 [1,3,0,8,6,9,10,0,11,0,2,5] [] Required := by
  refine splitGap ?_ step272258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272259⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272260⟩, True.intro⟩, step272261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184472 : Forces 13 101 12 [1,3,0,8,6,9,10,0,0,11,2,5] [] Required := by
  refine priced 10000 [(1111,p 0x194c841c420c2c518828c2),(4445,p 0x264210)] ?_
  decide +kernel

theorem step115992 : Forces 13 101 11 [1,3,0,8,6,9,10,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step184468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184470⟩, step184471⟩, step184472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184473 : Forces 13 101 12 [1,3,0,8,6,9,0,10,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step184474 : Forces 13 101 12 [1,3,11,8,6,9,0,10,0,0,2,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step272262 : Forces 13 101 13 [1,3,0,8,6,9,11,10,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step272263 : Forces 13 101 13 [1,3,12,8,6,9,11,10,0,0,2,5] [] Required := by
  refine collision 0 5 5 8 30 ?_
  decide +kernel

theorem step359759 : Forces 13 101 14 [1,3,0,8,6,9,11,10,12,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359760 : Forces 13 101 14 [1,3,13,8,6,9,11,10,12,0,2,5] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step359761 : Forces 13 101 14 [1,3,0,8,6,9,11,10,12,13,2,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step272264 : Forces 13 101 13 [1,3,0,8,6,9,11,10,12,0,2,5] [] Required := by
  refine splitGap ?_ step359759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359760⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272265 : Forces 13 101 13 [1,3,0,8,6,9,11,10,0,12,2,5] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step184475 : Forces 13 101 12 [1,3,0,8,6,9,11,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step272262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272263⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272264⟩, step272265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272266 : Forces 13 101 13 [1,3,0,8,6,9,0,10,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step272267 : Forces 13 101 13 [1,3,12,8,6,9,0,10,11,0,2,5] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step272268 : Forces 13 101 13 [1,3,0,8,6,9,12,10,11,0,2,5] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step272269 : Forces 13 101 13 [1,3,0,8,6,9,0,10,11,12,2,5] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step184476 : Forces 13 101 12 [1,3,0,8,6,9,0,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step272266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272267⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272268⟩, True.intro⟩, True.intro⟩, step272269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184477 : Forces 13 101 12 [1,3,0,8,6,9,0,10,0,11,2,5] [] Required := by
  refine priced 10 [(1,p 0x64b4a0990730839439c834518828c2),(2,p 0x94a439ce)] ?_
  decide +kernel

theorem step115993 : Forces 13 101 11 [1,3,0,8,6,9,0,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step184473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184474⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184475⟩, True.intro⟩, step184476⟩, step184477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184478 : Forces 13 101 12 [1,3,0,8,6,9,0,0,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step184479 : Forces 13 101 12 [1,3,11,8,6,9,0,0,10,0,2,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step272270 : Forces 13 101 13 [1,3,0,8,6,9,11,0,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step272271 : Forces 13 101 13 [1,3,12,8,6,9,11,0,10,0,2,5] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step272272 : Forces 13 101 13 [1,3,0,8,6,9,11,12,10,0,2,5] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step272273 : Forces 13 101 13 [1,3,0,8,6,9,11,0,10,12,2,5] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step184480 : Forces 13 101 12 [1,3,0,8,6,9,11,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step272270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272271⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272272⟩, True.intro⟩, step272273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272274 : Forces 13 101 13 [1,3,0,8,6,9,0,11,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step272275 : Forces 13 101 13 [1,3,12,8,6,9,0,11,10,0,2,5] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step272276 : Forces 13 101 13 [1,3,0,8,6,9,12,11,10,0,2,5] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step272277 : Forces 13 101 13 [1,3,0,8,6,9,0,11,10,12,2,5] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step184481 : Forces 13 101 12 [1,3,0,8,6,9,0,11,10,0,2,5] [] Required := by
  refine splitGap ?_ step272274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272275⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272276⟩, True.intro⟩, True.intro⟩, step272277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184482 : Forces 13 101 12 [1,3,0,8,6,9,0,0,10,11,2,5] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step115994 : Forces 13 101 11 [1,3,0,8,6,9,0,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step184478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184479⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184480⟩, step184481⟩, True.intro⟩, step184482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115995 : Forces 13 101 11 [1,3,0,8,6,9,0,0,0,10,2,5] [] Required := by
  refine priced 1 [(1,p 0x1344739c18c6)] ?_
  decide +kernel

theorem step62770 : Forces 13 101 10 [1,3,0,8,6,9,0,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step115990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115991⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115992⟩, step115993⟩, step115994⟩, step115995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115996 : Forces 13 101 11 [1,3,0,8,6,0,9,0,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step115997 : Forces 13 101 11 [1,3,10,8,6,0,9,0,0,0,2,5] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step184483 : Forces 13 101 12 [1,3,0,8,6,10,9,0,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step184484 : Forces 13 101 12 [1,3,11,8,6,10,9,0,0,0,2,5] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step272278 : Forces 13 101 13 [1,3,0,8,6,10,9,11,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step272279 : Forces 13 101 13 [1,3,12,8,6,10,9,11,0,0,2,5] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step359762 : Forces 13 101 14 [1,3,0,8,6,10,9,11,12,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359763 : Forces 13 101 14 [1,3,13,8,6,10,9,11,12,0,2,5] [] Required := by
  refine collision 1 5 5 8 30 ?_
  decide +kernel

theorem step359764 : Forces 13 101 14 [1,3,0,8,6,10,9,11,12,13,2,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step272280 : Forces 13 101 13 [1,3,0,8,6,10,9,11,12,0,2,5] [] Required := by
  refine splitGap ?_ step359762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359763⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272281 : Forces 13 101 13 [1,3,0,8,6,10,9,11,0,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step184485 : Forces 13 101 12 [1,3,0,8,6,10,9,11,0,0,2,5] [] Required := by
  refine splitGap ?_ step272278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272279⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272280⟩, step272281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272282 : Forces 13 101 13 [1,3,0,8,6,10,9,0,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step272283 : Forces 13 101 13 [1,3,12,8,6,10,9,0,11,0,2,5] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step359765 : Forces 13 101 14 [1,3,0,8,6,10,9,12,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359766 : Forces 13 101 14 [1,3,13,8,6,10,9,12,11,0,2,5] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step359767 : Forces 13 101 14 [1,3,0,8,6,10,9,12,11,13,2,5] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step272284 : Forces 13 101 13 [1,3,0,8,6,10,9,12,11,0,2,5] [] Required := by
  refine splitGap ?_ step359765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359766⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272285 : Forces 13 101 13 [1,3,0,8,6,10,9,0,11,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step184486 : Forces 13 101 12 [1,3,0,8,6,10,9,0,11,0,2,5] [] Required := by
  refine splitGap ?_ step272282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272283⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272284⟩, True.intro⟩, step272285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272286 : Forces 13 101 13 [1,3,0,8,6,10,9,0,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step272287 : Forces 13 101 13 [1,3,12,8,6,10,9,0,0,11,2,5] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step434533 : Forces 13 101 16 [1,3,0,8,6,10,9,12,0,11,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434534 : Forces 13 101 16 [1,3,15,8,6,10,9,12,0,11,2,5] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step434535 : Forces 13 101 16 [1,3,0,8,6,10,9,12,15,11,2,5] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step409447 : Forces 13 101 15 [1,3,0,8,6,10,9,12,0,11,2,5] [] Required := by
  refine splitGap ?_ step434533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434534⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434535⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359768 : Forces 13 101 14 [1,3,0,8,6,10,9,12,0,11,2,5] [] Required := by
  refine advance 3 5 ?_ step409447
  decide +kernel

theorem step272288 : Forces 13 101 13 [1,3,0,8,6,10,9,12,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step359768
  decide +kernel

theorem step272289 : Forces 13 101 13 [1,3,0,8,6,10,9,0,12,11,2,5] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step184487 : Forces 13 101 12 [1,3,0,8,6,10,9,0,0,11,2,5] [] Required := by
  refine splitGap ?_ step272286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272287⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272288⟩, step272289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115998 : Forces 13 101 11 [1,3,0,8,6,10,9,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step184483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184485⟩, step184486⟩, step184487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184488 : Forces 13 101 12 [1,3,0,8,6,0,9,10,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step184489 : Forces 13 101 12 [1,3,11,8,6,0,9,10,0,0,2,5] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step272290 : Forces 13 101 13 [1,3,0,8,6,11,9,10,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step272291 : Forces 13 101 13 [1,3,12,8,6,11,9,10,0,0,2,5] [] Required := by
  refine collision 0 5 5 8 30 ?_
  decide +kernel

theorem step359769 : Forces 13 101 14 [1,3,0,8,6,11,9,10,12,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359770 : Forces 13 101 14 [1,3,13,8,6,11,9,10,12,0,2,5] [] Required := by
  refine collision 0 5 6 9 31 ?_
  decide +kernel

theorem step359771 : Forces 13 101 14 [1,3,0,8,6,11,9,10,12,13,2,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step272292 : Forces 13 101 13 [1,3,0,8,6,11,9,10,12,0,2,5] [] Required := by
  refine splitGap ?_ step359769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359770⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272293 : Forces 13 101 13 [1,3,0,8,6,11,9,10,0,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step184490 : Forces 13 101 12 [1,3,0,8,6,11,9,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step272290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272291⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272292⟩, step272293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272294 : Forces 13 101 13 [1,3,0,8,6,0,9,10,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step272295 : Forces 13 101 13 [1,3,12,8,6,0,9,10,11,0,2,5] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step272296 : Forces 13 101 13 [1,3,0,8,6,12,9,10,11,0,2,5] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step272297 : Forces 13 101 13 [1,3,0,8,6,0,9,10,11,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step184491 : Forces 13 101 12 [1,3,0,8,6,0,9,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step272294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272295⟩, True.intro⟩, True.intro⟩, step272296⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272298 : Forces 13 101 13 [1,3,0,8,6,0,9,10,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step272299 : Forces 13 101 13 [1,3,12,8,6,0,9,10,0,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step272300 : Forces 13 101 13 [1,3,0,8,6,12,9,10,0,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step434536 : Forces 13 101 16 [1,3,0,8,6,0,9,10,12,11,2,5] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step434537 : Forces 13 101 16 [1,3,15,8,6,0,9,10,12,11,2,5] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step434538 : Forces 13 101 16 [1,3,0,8,6,15,9,10,12,11,2,5] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step409448 : Forces 13 101 15 [1,3,0,8,6,0,9,10,12,11,2,5] [] Required := by
  refine splitGap ?_ step434536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434537⟩, True.intro⟩, True.intro⟩, step434538⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359772 : Forces 13 101 14 [1,3,0,8,6,0,9,10,12,11,2,5] [] Required := by
  refine advance 3 5 ?_ step409448
  decide +kernel

theorem step272301 : Forces 13 101 13 [1,3,0,8,6,0,9,10,12,11,2,5] [] Required := by
  refine advance 9 11 ?_ step359772
  decide +kernel

theorem step184492 : Forces 13 101 12 [1,3,0,8,6,0,9,10,0,11,2,5] [] Required := by
  refine splitGap ?_ step272298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272299⟩, True.intro⟩, True.intro⟩, step272300⟩, True.intro⟩, True.intro⟩, step272301⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115999 : Forces 13 101 11 [1,3,0,8,6,0,9,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step184488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184489⟩, True.intro⟩, True.intro⟩, step184490⟩, True.intro⟩, True.intro⟩, step184491⟩, step184492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184493 : Forces 13 101 12 [1,3,0,8,6,0,9,0,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step184494 : Forces 13 101 12 [1,3,11,8,6,0,9,0,10,0,2,5] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step272302 : Forces 13 101 13 [1,3,0,8,6,11,9,0,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step272303 : Forces 13 101 13 [1,3,12,8,6,11,9,0,10,0,2,5] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step359773 : Forces 13 101 14 [1,3,0,8,6,11,9,12,10,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359774 : Forces 13 101 14 [1,3,13,8,6,11,9,12,10,0,2,5] [] Required := by
  refine collision 0 5 6 9 31 ?_
  decide +kernel

theorem step359775 : Forces 13 101 14 [1,3,0,8,6,11,9,12,10,13,2,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step272304 : Forces 13 101 13 [1,3,0,8,6,11,9,12,10,0,2,5] [] Required := by
  refine splitGap ?_ step359773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359774⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272305 : Forces 13 101 13 [1,3,0,8,6,11,9,0,10,12,2,5] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step184495 : Forces 13 101 12 [1,3,0,8,6,11,9,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step272302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272303⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272304⟩, True.intro⟩, step272305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272306 : Forces 13 101 13 [1,3,0,8,6,0,9,11,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step272307 : Forces 13 101 13 [1,3,12,8,6,0,9,11,10,0,2,5] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step272308 : Forces 13 101 13 [1,3,0,8,6,12,9,11,10,0,2,5] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step272309 : Forces 13 101 13 [1,3,0,8,6,0,9,11,10,12,2,5] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step184496 : Forces 13 101 12 [1,3,0,8,6,0,9,11,10,0,2,5] [] Required := by
  refine splitGap ?_ step272306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272307⟩, True.intro⟩, True.intro⟩, step272308⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184497 : Forces 13 101 12 [1,3,0,8,6,0,9,0,10,11,2,5] [] Required := by
  refine priced 9 [(1,p 0x2e4a0e44731439882c518828c2),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step116000 : Forces 13 101 11 [1,3,0,8,6,0,9,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step184493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184494⟩, True.intro⟩, True.intro⟩, step184495⟩, True.intro⟩, step184496⟩, True.intro⟩, step184497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184498 : Forces 13 101 12 [1,3,0,8,6,0,9,0,0,10,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step184499 : Forces 13 101 12 [1,3,11,8,6,0,9,0,0,10,2,5] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step184500 : Forces 13 101 12 [1,3,0,8,6,11,9,0,0,10,2,5] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step359776 : Forces 13 101 14 [1,3,0,8,6,0,9,11,0,10,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step359777 : Forces 13 101 14 [1,3,13,8,6,0,9,11,0,10,2,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step434539 : Forces 13 101 16 [1,3,0,8,6,13,9,11,0,10,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434540 : Forces 13 101 16 [1,3,15,8,6,13,9,11,0,10,2,5] [] Required := by
  refine collision 0 5 5 8 33 ?_
  decide +kernel

theorem step434541 : Forces 13 101 16 [1,3,0,8,6,13,9,11,15,10,2,5] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step409449 : Forces 13 101 15 [1,3,0,8,6,13,9,11,0,10,2,5] [] Required := by
  refine splitGap ?_ step434539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434540⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434541⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359778 : Forces 13 101 14 [1,3,0,8,6,13,9,11,0,10,2,5] [] Required := by
  refine advance 3 5 ?_ step409449
  decide +kernel

theorem step359779 : Forces 13 101 14 [1,3,0,8,6,0,9,11,13,10,2,5] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] ?_
  decide +kernel

theorem step272310 : Forces 13 101 13 [1,3,0,8,6,0,9,11,0,10,2,5] [] Required := by
  refine splitGap ?_ step359776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359777⟩, True.intro⟩, True.intro⟩, step359778⟩, True.intro⟩, True.intro⟩, step359779⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184501 : Forces 13 101 12 [1,3,0,8,6,0,9,11,0,10,2,5] [] Required := by
  refine advance 9 11 ?_ step272310
  decide +kernel

theorem step184502 : Forces 13 101 12 [1,3,0,8,6,0,9,0,11,10,2,5] [] Required := by
  refine priced 9 [(1,p 0x2e4a0e44731439882c518828c2),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step116001 : Forces 13 101 11 [1,3,0,8,6,0,9,0,0,10,2,5] [] Required := by
  refine splitGap ?_ step184498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184499⟩, True.intro⟩, True.intro⟩, step184500⟩, True.intro⟩, step184501⟩, step184502⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62771 : Forces 13 101 10 [1,3,0,8,6,0,9,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step115996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115997⟩, True.intro⟩, True.intro⟩, step115998⟩, True.intro⟩, step115999⟩, step116000⟩, step116001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116002 : Forces 13 101 11 [1,3,0,8,6,0,0,9,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step116003 : Forces 13 101 11 [1,3,10,8,6,0,0,9,0,0,2,5] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step184503 : Forces 13 101 12 [1,3,0,8,6,10,0,9,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step184504 : Forces 13 101 12 [1,3,11,8,6,10,0,9,0,0,2,5] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step272311 : Forces 13 101 13 [1,3,0,8,6,10,11,9,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step272312 : Forces 13 101 13 [1,3,12,8,6,10,11,9,0,0,2,5] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step272313 : Forces 13 101 13 [1,3,0,8,6,10,11,9,12,0,2,5] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step272314 : Forces 13 101 13 [1,3,0,8,6,10,11,9,0,12,2,5] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step184505 : Forces 13 101 12 [1,3,0,8,6,10,11,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step272311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272312⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272313⟩, step272314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272315 : Forces 13 101 13 [1,3,0,8,6,10,0,9,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step272316 : Forces 13 101 13 [1,3,12,8,6,10,0,9,11,0,2,5] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step359780 : Forces 13 101 14 [1,3,0,8,6,10,12,9,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359781 : Forces 13 101 14 [1,3,13,8,6,10,12,9,11,0,2,5] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step359782 : Forces 13 101 14 [1,3,0,8,6,10,12,9,11,13,2,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step272317 : Forces 13 101 13 [1,3,0,8,6,10,12,9,11,0,2,5] [] Required := by
  refine splitGap ?_ step359780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359781⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272318 : Forces 13 101 13 [1,3,0,8,6,10,0,9,11,12,2,5] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step184506 : Forces 13 101 12 [1,3,0,8,6,10,0,9,11,0,2,5] [] Required := by
  refine splitGap ?_ step272315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272316⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272317⟩, True.intro⟩, True.intro⟩, step272318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272319 : Forces 13 101 13 [1,3,0,8,6,10,0,9,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step272320 : Forces 13 101 13 [1,3,12,8,6,10,0,9,0,11,2,5] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step434542 : Forces 13 101 16 [1,3,0,8,6,10,12,9,0,11,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434543 : Forces 13 101 16 [1,3,15,8,6,10,12,9,0,11,2,5] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step434544 : Forces 13 101 16 [1,3,0,8,6,10,12,9,15,11,2,5] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step409450 : Forces 13 101 15 [1,3,0,8,6,10,12,9,0,11,2,5] [] Required := by
  refine splitGap ?_ step434542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434543⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434544⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359783 : Forces 13 101 14 [1,3,0,8,6,10,12,9,0,11,2,5] [] Required := by
  refine advance 3 5 ?_ step409450
  decide +kernel

theorem step272321 : Forces 13 101 13 [1,3,0,8,6,10,12,9,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step359783
  decide +kernel

theorem step272322 : Forces 13 101 13 [1,3,0,8,6,10,0,9,12,11,2,5] [] Required := by
  refine priced 9 [(1,p 0x990730839439c82c518828c2),(1,p 0x39ce)] ?_
  decide +kernel

theorem step184507 : Forces 13 101 12 [1,3,0,8,6,10,0,9,0,11,2,5] [] Required := by
  refine splitGap ?_ step272319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272320⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272321⟩, True.intro⟩, step272322⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116004 : Forces 13 101 11 [1,3,0,8,6,10,0,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step184503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184504⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184505⟩, True.intro⟩, step184506⟩, step184507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184508 : Forces 13 101 12 [1,3,0,8,6,0,10,9,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step184509 : Forces 13 101 12 [1,3,11,8,6,0,10,9,0,0,2,5] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step272323 : Forces 13 101 13 [1,3,0,8,6,11,10,9,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step272324 : Forces 13 101 13 [1,3,12,8,6,11,10,9,0,0,2,5] [] Required := by
  refine collision 0 5 5 8 30 ?_
  decide +kernel

theorem step272325 : Forces 13 101 13 [1,3,0,8,6,11,10,9,12,0,2,5] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step272326 : Forces 13 101 13 [1,3,0,8,6,11,10,9,0,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step184510 : Forces 13 101 12 [1,3,0,8,6,11,10,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step272323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272324⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272325⟩, step272326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272327 : Forces 13 101 13 [1,3,0,8,6,0,10,9,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step272328 : Forces 13 101 13 [1,3,12,8,6,0,10,9,11,0,2,5] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step359784 : Forces 13 101 14 [1,3,0,8,6,12,10,9,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359785 : Forces 13 101 14 [1,3,13,8,6,12,10,9,11,0,2,5] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step359786 : Forces 13 101 14 [1,3,0,8,6,12,10,9,11,13,2,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step272329 : Forces 13 101 13 [1,3,0,8,6,12,10,9,11,0,2,5] [] Required := by
  refine splitGap ?_ step359784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359785⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272330 : Forces 13 101 13 [1,3,0,8,6,0,10,9,11,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step184511 : Forces 13 101 12 [1,3,0,8,6,0,10,9,11,0,2,5] [] Required := by
  refine splitGap ?_ step272327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272328⟩, True.intro⟩, True.intro⟩, step272329⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272331 : Forces 13 101 13 [1,3,0,8,6,0,10,9,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step272332 : Forces 13 101 13 [1,3,12,8,6,0,10,9,0,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step272333 : Forces 13 101 13 [1,3,0,8,6,12,10,9,0,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step272334 : Forces 13 101 13 [1,3,0,8,6,0,10,9,12,11,2,5] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step184512 : Forces 13 101 12 [1,3,0,8,6,0,10,9,0,11,2,5] [] Required := by
  refine splitGap ?_ step272331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272332⟩, True.intro⟩, True.intro⟩, step272333⟩, True.intro⟩, True.intro⟩, step272334⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116005 : Forces 13 101 11 [1,3,0,8,6,0,10,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step184508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184509⟩, True.intro⟩, True.intro⟩, step184510⟩, True.intro⟩, True.intro⟩, step184511⟩, step184512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184513 : Forces 13 101 12 [1,3,0,8,6,0,0,9,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step184514 : Forces 13 101 12 [1,3,11,8,6,0,0,9,10,0,2,5] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step272335 : Forces 13 101 13 [1,3,0,8,6,11,0,9,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step272336 : Forces 13 101 13 [1,3,12,8,6,11,0,9,10,0,2,5] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step359787 : Forces 13 101 14 [1,3,0,8,6,11,12,9,10,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359788 : Forces 13 101 14 [1,3,13,8,6,11,12,9,10,0,2,5] [] Required := by
  refine collision 0 5 6 9 31 ?_
  decide +kernel

theorem step359789 : Forces 13 101 14 [1,3,0,8,6,11,12,9,10,13,2,5] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step272337 : Forces 13 101 13 [1,3,0,8,6,11,12,9,10,0,2,5] [] Required := by
  refine splitGap ?_ step359787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272338 : Forces 13 101 13 [1,3,0,8,6,11,0,9,10,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step184515 : Forces 13 101 12 [1,3,0,8,6,11,0,9,10,0,2,5] [] Required := by
  refine splitGap ?_ step272335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272336⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272337⟩, True.intro⟩, True.intro⟩, step272338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272339 : Forces 13 101 13 [1,3,0,8,6,0,11,9,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step272340 : Forces 13 101 13 [1,3,12,8,6,0,11,9,10,0,2,5] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step359790 : Forces 13 101 14 [1,3,0,8,6,12,11,9,10,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359791 : Forces 13 101 14 [1,3,13,8,6,12,11,9,10,0,2,5] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step359792 : Forces 13 101 14 [1,3,0,8,6,12,11,9,10,13,2,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step272341 : Forces 13 101 13 [1,3,0,8,6,12,11,9,10,0,2,5] [] Required := by
  refine splitGap ?_ step359790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272342 : Forces 13 101 13 [1,3,0,8,6,0,11,9,10,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step184516 : Forces 13 101 12 [1,3,0,8,6,0,11,9,10,0,2,5] [] Required := by
  refine splitGap ?_ step272339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272340⟩, True.intro⟩, True.intro⟩, step272341⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184517 : Forces 13 101 12 [1,3,0,8,6,0,0,9,10,11,2,5] [] Required := by
  refine priced 9 [(1,p 0x1344731431882c518828c2),(3,p 0x1e318c)] ?_
  decide +kernel

theorem step116006 : Forces 13 101 11 [1,3,0,8,6,0,0,9,10,0,2,5] [] Required := by
  refine splitGap ?_ step184513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184514⟩, True.intro⟩, True.intro⟩, step184515⟩, step184516⟩, True.intro⟩, True.intro⟩, step184517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184518 : Forces 13 101 12 [1,3,0,8,6,0,0,9,0,10,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step184519 : Forces 13 101 12 [1,3,11,8,6,0,0,9,0,10,2,5] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step184520 : Forces 13 101 12 [1,3,0,8,6,11,0,9,0,10,2,5] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step359793 : Forces 13 101 14 [1,3,0,8,6,0,11,9,0,10,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step359794 : Forces 13 101 14 [1,3,13,8,6,0,11,9,0,10,2,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step434545 : Forces 13 101 16 [1,3,0,8,6,13,11,9,0,10,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434546 : Forces 13 101 16 [1,3,15,8,6,13,11,9,0,10,2,5] [] Required := by
  refine collision 0 5 5 8 33 ?_
  decide +kernel

theorem step434547 : Forces 13 101 16 [1,3,0,8,6,13,11,9,15,10,2,5] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step409451 : Forces 13 101 15 [1,3,0,8,6,13,11,9,0,10,2,5] [] Required := by
  refine splitGap ?_ step434545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434546⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434547⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359795 : Forces 13 101 14 [1,3,0,8,6,13,11,9,0,10,2,5] [] Required := by
  refine advance 3 5 ?_ step409451
  decide +kernel

theorem step359796 : Forces 13 101 14 [1,3,0,8,6,0,11,9,13,10,2,5] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step272343 : Forces 13 101 13 [1,3,0,8,6,0,11,9,0,10,2,5] [] Required := by
  refine splitGap ?_ step359793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359794⟩, True.intro⟩, True.intro⟩, step359795⟩, True.intro⟩, True.intro⟩, step359796⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184521 : Forces 13 101 12 [1,3,0,8,6,0,11,9,0,10,2,5] [] Required := by
  refine advance 9 11 ?_ step272343
  decide +kernel

theorem step184522 : Forces 13 101 12 [1,3,0,8,6,0,0,9,11,10,2,5] [] Required := by
  refine priced 9 [(1,p 0x1344731431882c518828c2),(3,p 0x1e318c)] ?_
  decide +kernel

theorem step116007 : Forces 13 101 11 [1,3,0,8,6,0,0,9,0,10,2,5] [] Required := by
  refine splitGap ?_ step184518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184519⟩, True.intro⟩, True.intro⟩, step184520⟩, step184521⟩, True.intro⟩, step184522⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62772 : Forces 13 101 10 [1,3,0,8,6,0,0,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step116002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116003⟩, True.intro⟩, True.intro⟩, step116004⟩, step116005⟩, True.intro⟩, step116006⟩, step116007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116008 : Forces 13 101 11 [1,3,0,8,6,0,0,0,9,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step116009 : Forces 13 101 11 [1,3,10,8,6,0,0,0,9,0,2,5] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step184523 : Forces 13 101 12 [1,3,0,8,6,10,0,0,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step184524 : Forces 13 101 12 [1,3,11,8,6,10,0,0,9,0,2,5] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step272344 : Forces 13 101 13 [1,3,0,8,6,10,11,0,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step272345 : Forces 13 101 13 [1,3,12,8,6,10,11,0,9,0,2,5] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step272346 : Forces 13 101 13 [1,3,0,8,6,10,11,12,9,0,2,5] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step272347 : Forces 13 101 13 [1,3,0,8,6,10,11,0,9,12,2,5] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step184525 : Forces 13 101 12 [1,3,0,8,6,10,11,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step272344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272346⟩, True.intro⟩, step272347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272348 : Forces 13 101 13 [1,3,0,8,6,10,0,11,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step272349 : Forces 13 101 13 [1,3,12,8,6,10,0,11,9,0,2,5] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step359797 : Forces 13 101 14 [1,3,0,8,6,10,12,11,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359798 : Forces 13 101 14 [1,3,13,8,6,10,12,11,9,0,2,5] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step359799 : Forces 13 101 14 [1,3,0,8,6,10,12,11,9,13,2,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step272350 : Forces 13 101 13 [1,3,0,8,6,10,12,11,9,0,2,5] [] Required := by
  refine splitGap ?_ step359797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359798⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272351 : Forces 13 101 13 [1,3,0,8,6,10,0,11,9,12,2,5] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step184526 : Forces 13 101 12 [1,3,0,8,6,10,0,11,9,0,2,5] [] Required := by
  refine splitGap ?_ step272348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272349⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272350⟩, True.intro⟩, True.intro⟩, step272351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184527 : Forces 13 101 12 [1,3,0,8,6,10,0,0,9,11,2,5] [] Required := by
  refine priced 9 [(1,p 0x2e990730739439c82c518828c2),(2,p 0x2239ce)] ?_
  decide +kernel

theorem step116010 : Forces 13 101 11 [1,3,0,8,6,10,0,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step184523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184524⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184525⟩, step184526⟩, True.intro⟩, step184527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184528 : Forces 13 101 12 [1,3,0,8,6,0,10,0,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step184529 : Forces 13 101 12 [1,3,11,8,6,0,10,0,9,0,2,5] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step272352 : Forces 13 101 13 [1,3,0,8,6,11,10,0,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step272353 : Forces 13 101 13 [1,3,12,8,6,11,10,0,9,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step272354 : Forces 13 101 13 [1,3,0,8,6,11,10,12,9,0,2,5] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step272355 : Forces 13 101 13 [1,3,0,8,6,11,10,0,9,12,2,5] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step184530 : Forces 13 101 12 [1,3,0,8,6,11,10,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step272352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272353⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272354⟩, True.intro⟩, step272355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272356 : Forces 13 101 13 [1,3,0,8,6,0,10,11,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step272357 : Forces 13 101 13 [1,3,12,8,6,0,10,11,9,0,2,5] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step359800 : Forces 13 101 14 [1,3,0,8,6,12,10,11,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359801 : Forces 13 101 14 [1,3,13,8,6,12,10,11,9,0,2,5] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step359802 : Forces 13 101 14 [1,3,0,8,6,12,10,11,9,13,2,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step272358 : Forces 13 101 13 [1,3,0,8,6,12,10,11,9,0,2,5] [] Required := by
  refine splitGap ?_ step359800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272359 : Forces 13 101 13 [1,3,0,8,6,0,10,11,9,12,2,5] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step184531 : Forces 13 101 12 [1,3,0,8,6,0,10,11,9,0,2,5] [] Required := by
  refine splitGap ?_ step272356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272357⟩, True.intro⟩, True.intro⟩, step272358⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184532 : Forces 13 101 12 [1,3,0,8,6,0,10,0,9,11,2,5] [] Required := by
  refine priced 9 [(1,p 0x2e4a0e44731439882c518828c2),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step116011 : Forces 13 101 11 [1,3,0,8,6,0,10,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step184528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184529⟩, True.intro⟩, True.intro⟩, step184530⟩, True.intro⟩, step184531⟩, True.intro⟩, step184532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184533 : Forces 13 101 12 [1,3,0,8,6,0,0,10,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step184534 : Forces 13 101 12 [1,3,11,8,6,0,0,10,9,0,2,5] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step272360 : Forces 13 101 13 [1,3,0,8,6,11,0,10,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step272361 : Forces 13 101 13 [1,3,12,8,6,11,0,10,9,0,2,5] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step359803 : Forces 13 101 14 [1,3,0,8,6,11,12,10,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359804 : Forces 13 101 14 [1,3,13,8,6,11,12,10,9,0,2,5] [] Required := by
  refine collision 0 5 6 9 31 ?_
  decide +kernel

theorem step359805 : Forces 13 101 14 [1,3,0,8,6,11,12,10,9,13,2,5] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step272362 : Forces 13 101 13 [1,3,0,8,6,11,12,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step359803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359804⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272363 : Forces 13 101 13 [1,3,0,8,6,11,0,10,9,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step184535 : Forces 13 101 12 [1,3,0,8,6,11,0,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step272360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272361⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272362⟩, True.intro⟩, True.intro⟩, step272363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272364 : Forces 13 101 13 [1,3,0,8,6,0,11,10,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step272365 : Forces 13 101 13 [1,3,12,8,6,0,11,10,9,0,2,5] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step359806 : Forces 13 101 14 [1,3,0,8,6,12,11,10,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359807 : Forces 13 101 14 [1,3,13,8,6,12,11,10,9,0,2,5] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step359808 : Forces 13 101 14 [1,3,0,8,6,12,11,10,9,13,2,5] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step272366 : Forces 13 101 13 [1,3,0,8,6,12,11,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step359806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359807⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272367 : Forces 13 101 13 [1,3,0,8,6,0,11,10,9,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step184536 : Forces 13 101 12 [1,3,0,8,6,0,11,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step272364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272365⟩, True.intro⟩, True.intro⟩, step272366⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184537 : Forces 13 101 12 [1,3,0,8,6,0,0,10,9,11,2,5] [] Required := by
  refine priced 9 [(1,p 0x1344731431882c518828c2),(3,p 0x1e318c)] ?_
  decide +kernel

theorem step116012 : Forces 13 101 11 [1,3,0,8,6,0,0,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step184533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184534⟩, True.intro⟩, True.intro⟩, step184535⟩, step184536⟩, True.intro⟩, True.intro⟩, step184537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116013 : Forces 13 101 11 [1,3,0,8,6,0,0,0,9,10,2,5] [] Required := by
  refine priced 9 [(1,p 0x5d344731439882c518828c2),(2,p 0x89e318c)] ?_
  decide +kernel

theorem step62773 : Forces 13 101 10 [1,3,0,8,6,0,0,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step116008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116009⟩, True.intro⟩, True.intro⟩, step116010⟩, step116011⟩, step116012⟩, True.intro⟩, step116013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62774 : Forces 13 101 10 [1,3,0,8,6,0,0,0,0,9,2,5] [] Required := by
  refine priced 1 [(1,p 0x4d13c631818c6)] ?_
  decide +kernel

theorem step29502 : Forces 13 101 9 [1,3,0,8,6,0,0,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step62768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62769⟩, True.intro⟩, True.intro⟩, step62770⟩, step62771⟩, step62772⟩, step62773⟩, step62774⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
