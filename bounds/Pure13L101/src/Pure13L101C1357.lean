import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step142289 : Forces 13 101 11 [1,4,0,7,9,0,0,3,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step142290 : Forces 13 101 11 [1,4,10,7,9,0,0,3,0,0,6,2] [] Required := by
  refine priced 5 [(1,p 0x32a9494134463143188)] ?_
  decide +kernel

theorem step220224 : Forces 13 101 12 [1,4,0,7,9,10,0,3,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step220225 : Forces 13 101 12 [1,4,11,7,9,10,0,3,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step313431 : Forces 13 101 13 [1,4,0,7,9,10,11,3,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step313432 : Forces 13 101 13 [1,4,12,7,9,10,11,3,0,0,6,2] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step313433 : Forces 13 101 13 [1,4,0,7,9,10,11,3,12,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step384077 : Forces 13 101 14 [1,4,0,7,9,10,11,3,0,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step384078 : Forces 13 101 14 [1,4,13,7,9,10,11,3,0,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step384079 : Forces 13 101 14 [1,4,0,7,9,10,11,3,13,12,6,2] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step313434 : Forces 13 101 13 [1,4,0,7,9,10,11,3,0,12,6,2] [] Required := by
  refine splitGap ?_ step384077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384078⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384079⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220226 : Forces 13 101 12 [1,4,0,7,9,10,11,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step313431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313432⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313433⟩, step313434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313435 : Forces 13 101 13 [1,4,0,7,9,10,0,3,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step313436 : Forces 13 101 13 [1,4,12,7,9,10,0,3,11,0,6,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step313437 : Forces 13 101 13 [1,4,0,7,9,10,12,3,11,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step313438 : Forces 13 101 13 [1,4,0,7,9,10,0,3,11,12,6,2] [] Required := by
  refine collision 3 6 7 10 26 ?_
  decide +kernel

theorem step220227 : Forces 13 101 12 [1,4,0,7,9,10,0,3,11,0,6,2] [] Required := by
  refine splitGap ?_ step313435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313436⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313437⟩, True.intro⟩, True.intro⟩, step313438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220228 : Forces 13 101 12 [1,4,0,7,9,10,0,3,0,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step142291 : Forces 13 101 11 [1,4,0,7,9,10,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step220224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220225⟩, True.intro⟩, True.intro⟩, True.intro⟩, step220226⟩, True.intro⟩, step220227⟩, step220228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220229 : Forces 13 101 12 [1,4,0,7,9,0,10,3,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step220230 : Forces 13 101 12 [1,4,11,7,9,0,10,3,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step313439 : Forces 13 101 13 [1,4,0,7,9,11,10,3,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step313440 : Forces 13 101 13 [1,4,12,7,9,11,10,3,0,0,6,2] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step422006 : Forces 13 101 15 [1,4,0,7,9,11,10,3,12,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step422007 : Forces 13 101 15 [1,4,14,7,9,11,10,3,12,0,6,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step422008 : Forces 13 101 15 [1,4,0,7,9,11,10,3,12,14,6,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step384080 : Forces 13 101 14 [1,4,0,7,9,11,10,3,12,0,6,2] [] Required := by
  refine splitGap ?_ step422006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422007⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313441 : Forces 13 101 13 [1,4,0,7,9,11,10,3,12,0,6,2] [] Required := by
  refine advance 6 8 ?_ step384080
  decide +kernel

theorem step313442 : Forces 13 101 13 [1,4,0,7,9,11,10,3,0,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step220231 : Forces 13 101 12 [1,4,0,7,9,11,10,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step313439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313440⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313441⟩, step313442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313443 : Forces 13 101 13 [1,4,0,7,9,0,10,3,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step313444 : Forces 13 101 13 [1,4,12,7,9,0,10,3,11,0,6,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step440145 : Forces 13 101 16 [1,4,0,7,9,12,10,3,11,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step440146 : Forces 13 101 16 [1,4,15,7,9,12,10,3,11,0,6,2] [] Required := by
  refine collision 0 5 5 9 36 ?_
  decide +kernel

theorem step440147 : Forces 13 101 16 [1,4,0,7,9,12,10,3,11,15,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step422009 : Forces 13 101 15 [1,4,0,7,9,12,10,3,11,0,6,2] [] Required := by
  refine splitGap ?_ step440145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384081 : Forces 13 101 14 [1,4,0,7,9,12,10,3,11,0,6,2] [] Required := by
  refine advance 7 9 ?_ step422009
  decide +kernel

theorem step313445 : Forces 13 101 13 [1,4,0,7,9,12,10,3,11,0,6,2] [] Required := by
  refine advance 6 8 ?_ step384081
  decide +kernel

theorem step313446 : Forces 13 101 13 [1,4,0,7,9,0,10,3,11,12,6,2] [] Required := by
  refine priced 100 [(1,p 0x4c831441883c718828c2),(8,p 0x4c831439882c518828c2),(1,p 0x44831439882c518828c2),(1,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step220232 : Forces 13 101 12 [1,4,0,7,9,0,10,3,11,0,6,2] [] Required := by
  refine splitGap ?_ step313443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313444⟩, True.intro⟩, True.intro⟩, step313445⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313447 : Forces 13 101 13 [1,4,0,7,9,0,10,3,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step313448 : Forces 13 101 13 [1,4,12,7,9,0,10,3,0,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step422010 : Forces 13 101 15 [1,4,0,7,9,12,10,3,0,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step422011 : Forces 13 101 15 [1,4,14,7,9,12,10,3,0,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step422012 : Forces 13 101 15 [1,4,0,7,9,12,10,3,14,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step384082 : Forces 13 101 14 [1,4,0,7,9,12,10,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step422010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422011⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422012⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313449 : Forces 13 101 13 [1,4,0,7,9,12,10,3,0,11,6,2] [] Required := by
  refine advance 6 8 ?_ step384082
  decide +kernel

theorem step313450 : Forces 13 101 13 [1,4,0,7,9,0,10,3,12,11,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step220233 : Forces 13 101 12 [1,4,0,7,9,0,10,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step313447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313448⟩, True.intro⟩, True.intro⟩, step313449⟩, True.intro⟩, True.intro⟩, step313450⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142292 : Forces 13 101 11 [1,4,0,7,9,0,10,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step220229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220230⟩, True.intro⟩, True.intro⟩, step220231⟩, True.intro⟩, True.intro⟩, step220232⟩, step220233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220234 : Forces 13 101 12 [1,4,0,7,9,0,0,3,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step220235 : Forces 13 101 12 [1,4,11,7,9,0,0,3,10,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step313451 : Forces 13 101 13 [1,4,0,7,9,11,0,3,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step313452 : Forces 13 101 13 [1,4,12,7,9,11,0,3,10,0,6,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step422013 : Forces 13 101 15 [1,4,0,7,9,11,12,3,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step422014 : Forces 13 101 15 [1,4,14,7,9,11,12,3,10,0,6,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step422015 : Forces 13 101 15 [1,4,0,7,9,11,12,3,10,14,6,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step384083 : Forces 13 101 14 [1,4,0,7,9,11,12,3,10,0,6,2] [] Required := by
  refine splitGap ?_ step422013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422014⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313453 : Forces 13 101 13 [1,4,0,7,9,11,12,3,10,0,6,2] [] Required := by
  refine advance 7 9 ?_ step384083
  decide +kernel

theorem step313454 : Forces 13 101 13 [1,4,0,7,9,11,0,3,10,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step220236 : Forces 13 101 12 [1,4,0,7,9,11,0,3,10,0,6,2] [] Required := by
  refine splitGap ?_ step313451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313452⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313453⟩, True.intro⟩, True.intro⟩, step313454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313455 : Forces 13 101 13 [1,4,0,7,9,0,11,3,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step313456 : Forces 13 101 13 [1,4,12,7,9,0,11,3,10,0,6,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step440148 : Forces 13 101 16 [1,4,0,7,9,12,11,3,10,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step440149 : Forces 13 101 16 [1,4,15,7,9,12,11,3,10,0,6,2] [] Required := by
  refine collision 0 5 5 9 36 ?_
  decide +kernel

theorem step440150 : Forces 13 101 16 [1,4,0,7,9,12,11,3,10,15,6,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step422016 : Forces 13 101 15 [1,4,0,7,9,12,11,3,10,0,6,2] [] Required := by
  refine splitGap ?_ step440148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440149⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384084 : Forces 13 101 14 [1,4,0,7,9,12,11,3,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step422016
  decide +kernel

theorem step313457 : Forces 13 101 13 [1,4,0,7,9,12,11,3,10,0,6,2] [] Required := by
  refine advance 7 9 ?_ step384084
  decide +kernel

theorem step313458 : Forces 13 101 13 [1,4,0,7,9,0,11,3,10,12,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831431882c518828c2)] ?_
  decide +kernel

theorem step220237 : Forces 13 101 12 [1,4,0,7,9,0,11,3,10,0,6,2] [] Required := by
  refine splitGap ?_ step313455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313456⟩, True.intro⟩, True.intro⟩, step313457⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313459 : Forces 13 101 13 [1,4,0,7,9,0,0,3,10,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step313460 : Forces 13 101 13 [1,4,12,7,9,0,0,3,10,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step313461 : Forces 13 101 13 [1,4,0,7,9,12,0,3,10,11,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step313462 : Forces 13 101 13 [1,4,0,7,9,0,12,3,10,11,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831431882c518828c2)] ?_
  decide +kernel

theorem step220238 : Forces 13 101 12 [1,4,0,7,9,0,0,3,10,11,6,2] [] Required := by
  refine splitGap ?_ step313459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313460⟩, True.intro⟩, True.intro⟩, step313461⟩, step313462⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142293 : Forces 13 101 11 [1,4,0,7,9,0,0,3,10,0,6,2] [] Required := by
  refine splitGap ?_ step220234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220235⟩, True.intro⟩, True.intro⟩, step220236⟩, step220237⟩, True.intro⟩, True.intro⟩, step220238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142294 : Forces 13 101 11 [1,4,0,7,9,0,0,3,0,10,6,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step81564 : Forces 13 101 10 [1,4,0,7,9,0,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step142289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142290⟩, True.intro⟩, True.intro⟩, step142291⟩, step142292⟩, True.intro⟩, step142293⟩, step142294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142295 : Forces 13 101 11 [1,4,0,7,0,9,0,3,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step220239 : Forces 13 101 12 [1,4,10,7,0,9,0,3,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step220240 : Forces 13 101 12 [1,4,10,7,11,9,0,3,0,0,6,2] [] Required := by
  refine priced 10001 [(909,p 0x1964c4a0992730839439c8),(455,p 0x65325282241cc)] ?_
  decide +kernel

theorem step220241 : Forces 13 101 12 [1,4,10,7,0,9,11,3,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step220242 : Forces 13 101 12 [1,4,10,7,0,9,0,3,11,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step220243 : Forces 13 101 12 [1,4,10,7,0,9,0,3,0,11,6,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step142296 : Forces 13 101 11 [1,4,10,7,0,9,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step220239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step220240⟩, True.intro⟩, step220241⟩, True.intro⟩, step220242⟩, step220243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220244 : Forces 13 101 12 [1,4,0,7,10,9,0,3,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step220245 : Forces 13 101 12 [1,4,11,7,10,9,0,3,0,0,6,2] [] Required := by
  refine priced 10001 [(909,p 0x1964c4a0992730839439c8),(455,p 0x65325282241cc)] ?_
  decide +kernel

theorem step313463 : Forces 13 101 13 [1,4,0,7,10,9,11,3,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step313464 : Forces 13 101 13 [1,4,12,7,10,9,11,3,0,0,6,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step313465 : Forces 13 101 13 [1,4,0,7,10,9,11,3,12,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step313466 : Forces 13 101 13 [1,4,0,7,10,9,11,3,0,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step220246 : Forces 13 101 12 [1,4,0,7,10,9,11,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step313463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313464⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313465⟩, step313466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313467 : Forces 13 101 13 [1,4,0,7,10,9,0,3,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step313468 : Forces 13 101 13 [1,4,12,7,10,9,0,3,11,0,6,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step313469 : Forces 13 101 13 [1,4,0,7,10,9,12,3,11,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step313470 : Forces 13 101 13 [1,4,0,7,10,9,0,3,11,12,6,2] [] Required := by
  refine collision 3 6 7 10 26 ?_
  decide +kernel

theorem step220247 : Forces 13 101 12 [1,4,0,7,10,9,0,3,11,0,6,2] [] Required := by
  refine splitGap ?_ step313467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313468⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313469⟩, True.intro⟩, True.intro⟩, step313470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220248 : Forces 13 101 12 [1,4,0,7,10,9,0,3,0,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step142297 : Forces 13 101 11 [1,4,0,7,10,9,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step220244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220245⟩, True.intro⟩, True.intro⟩, True.intro⟩, step220246⟩, True.intro⟩, step220247⟩, step220248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220249 : Forces 13 101 12 [1,4,0,7,0,9,10,3,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step220250 : Forces 13 101 12 [1,4,11,7,0,9,10,3,0,0,6,2] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step313471 : Forces 13 101 13 [1,4,0,7,11,9,10,3,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step313472 : Forces 13 101 13 [1,4,12,7,11,9,10,3,0,0,6,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step422017 : Forces 13 101 15 [1,4,0,7,11,9,10,3,12,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step422018 : Forces 13 101 15 [1,4,14,7,11,9,10,3,12,0,6,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step422019 : Forces 13 101 15 [1,4,0,7,11,9,10,3,12,14,6,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step384085 : Forces 13 101 14 [1,4,0,7,11,9,10,3,12,0,6,2] [] Required := by
  refine splitGap ?_ step422017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422018⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313473 : Forces 13 101 13 [1,4,0,7,11,9,10,3,12,0,6,2] [] Required := by
  refine advance 6 8 ?_ step384085
  decide +kernel

theorem step313474 : Forces 13 101 13 [1,4,0,7,11,9,10,3,0,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step220251 : Forces 13 101 12 [1,4,0,7,11,9,10,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step313471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313472⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313473⟩, step313474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313475 : Forces 13 101 13 [1,4,0,7,0,9,10,3,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step313476 : Forces 13 101 13 [1,4,12,7,0,9,10,3,11,0,6,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step313477 : Forces 13 101 13 [1,4,0,7,12,9,10,3,11,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step313478 : Forces 13 101 13 [1,4,0,7,0,9,10,3,11,12,6,2] [] Required := by
  refine priced 10001 [(471,p 0x22414834518828c2),(117,p 0x1e39482c518820c2),(118,p 0x1e39482c418820c2),(235,p 0x1e314824418820c2),(353,p 0x1a314824418820c2)] ?_
  decide +kernel

theorem step220252 : Forces 13 101 12 [1,4,0,7,0,9,10,3,11,0,6,2] [] Required := by
  refine splitGap ?_ step313475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313476⟩, True.intro⟩, step313477⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220253 : Forces 13 101 12 [1,4,0,7,0,9,10,3,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step142298 : Forces 13 101 11 [1,4,0,7,0,9,10,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step220249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220250⟩, True.intro⟩, step220251⟩, True.intro⟩, True.intro⟩, True.intro⟩, step220252⟩, step220253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220254 : Forces 13 101 12 [1,4,0,7,0,9,0,3,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step313479 : Forces 13 101 13 [1,4,11,7,0,9,0,3,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step422020 : Forces 13 101 15 [1,4,11,7,12,9,0,3,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step422021 : Forces 13 101 15 [1,4,11,7,12,9,14,3,10,0,6,2] [] Required := by
  refine collision 0 4 5 7 23 ?_
  decide +kernel

theorem step422022 : Forces 13 101 15 [1,4,11,7,12,9,0,3,10,14,6,2] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step384086 : Forces 13 101 14 [1,4,11,7,12,9,0,3,10,0,6,2] [] Required := by
  refine splitGap ?_ step422020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422021⟩, True.intro⟩, True.intro⟩, step422022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313480 : Forces 13 101 13 [1,4,11,7,12,9,0,3,10,0,6,2] [] Required := by
  refine advance 7 9 ?_ step384086
  decide +kernel

theorem step313481 : Forces 13 101 13 [1,4,11,7,0,9,12,3,10,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step313482 : Forces 13 101 13 [1,4,11,7,0,9,0,3,10,12,6,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step220255 : Forces 13 101 12 [1,4,11,7,0,9,0,3,10,0,6,2] [] Required := by
  refine splitGap ?_ step313479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313480⟩, True.intro⟩, step313481⟩, True.intro⟩, True.intro⟩, step313482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313483 : Forces 13 101 13 [1,4,0,7,11,9,0,3,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step422023 : Forces 13 101 15 [1,4,12,7,11,9,0,3,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step422024 : Forces 13 101 15 [1,4,12,7,11,9,14,3,10,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step422025 : Forces 13 101 15 [1,4,12,7,11,9,0,3,10,14,6,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step384087 : Forces 13 101 14 [1,4,12,7,11,9,0,3,10,0,6,2] [] Required := by
  refine splitGap ?_ step422023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422024⟩, True.intro⟩, True.intro⟩, step422025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313484 : Forces 13 101 13 [1,4,12,7,11,9,0,3,10,0,6,2] [] Required := by
  refine advance 7 9 ?_ step384087
  decide +kernel

theorem step422026 : Forces 13 101 15 [1,4,0,7,11,9,12,3,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step422027 : Forces 13 101 15 [1,4,14,7,11,9,12,3,10,0,6,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step422028 : Forces 13 101 15 [1,4,0,7,11,9,12,3,10,14,6,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step384088 : Forces 13 101 14 [1,4,0,7,11,9,12,3,10,0,6,2] [] Required := by
  refine splitGap ?_ step422026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422027⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313485 : Forces 13 101 13 [1,4,0,7,11,9,12,3,10,0,6,2] [] Required := by
  refine advance 7 9 ?_ step384088
  decide +kernel

theorem step313486 : Forces 13 101 13 [1,4,0,7,11,9,0,3,10,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step220256 : Forces 13 101 12 [1,4,0,7,11,9,0,3,10,0,6,2] [] Required := by
  refine splitGap ?_ step313483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313484⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313485⟩, True.intro⟩, True.intro⟩, step313486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313487 : Forces 13 101 13 [1,4,0,7,0,9,11,3,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step313488 : Forces 13 101 13 [1,4,12,7,0,9,11,3,10,0,6,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step440151 : Forces 13 101 16 [1,4,0,7,12,9,11,3,10,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step440152 : Forces 13 101 16 [1,4,15,7,12,9,11,3,10,0,6,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step440153 : Forces 13 101 16 [1,4,0,7,12,9,11,3,10,15,6,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step422029 : Forces 13 101 15 [1,4,0,7,12,9,11,3,10,0,6,2] [] Required := by
  refine splitGap ?_ step440151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440152⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384089 : Forces 13 101 14 [1,4,0,7,12,9,11,3,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step422029
  decide +kernel

theorem step313489 : Forces 13 101 13 [1,4,0,7,12,9,11,3,10,0,6,2] [] Required := by
  refine advance 7 9 ?_ step384089
  decide +kernel

theorem step313490 : Forces 13 101 13 [1,4,0,7,0,9,11,3,10,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step220257 : Forces 13 101 12 [1,4,0,7,0,9,11,3,10,0,6,2] [] Required := by
  refine splitGap ?_ step313487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313488⟩, True.intro⟩, step313489⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220258 : Forces 13 101 12 [1,4,0,7,0,9,0,3,10,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step142299 : Forces 13 101 11 [1,4,0,7,0,9,0,3,10,0,6,2] [] Required := by
  refine splitGap ?_ step220254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220255⟩, True.intro⟩, step220256⟩, True.intro⟩, step220257⟩, True.intro⟩, True.intro⟩, step220258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220259 : Forces 13 101 12 [1,4,0,7,0,9,0,3,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step220260 : Forces 13 101 12 [1,4,11,7,0,9,0,3,0,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step220261 : Forces 13 101 12 [1,4,0,7,11,9,0,3,0,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step313491 : Forces 13 101 13 [1,4,0,7,0,9,11,3,0,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step313492 : Forces 13 101 13 [1,4,12,7,0,9,11,3,0,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step384090 : Forces 13 101 14 [1,4,0,7,12,9,11,3,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step384091 : Forces 13 101 14 [1,4,13,7,12,9,11,3,0,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step384092 : Forces 13 101 14 [1,4,0,7,12,9,11,3,13,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step313493 : Forces 13 101 13 [1,4,0,7,12,9,11,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step384090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313494 : Forces 13 101 13 [1,4,0,7,0,9,11,3,12,10,6,2] [] Required := by
  refine priced 10001 [(471,p 0x22414834518828c2),(117,p 0x1e39482c518820c2),(118,p 0x1e39482c418820c2),(235,p 0x1e314824418820c2),(353,p 0x1a314824418820c2)] ?_
  decide +kernel

theorem step220262 : Forces 13 101 12 [1,4,0,7,0,9,11,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step313491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313492⟩, True.intro⟩, step313493⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313494⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220263 : Forces 13 101 12 [1,4,0,7,0,9,0,3,11,10,6,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step142300 : Forces 13 101 11 [1,4,0,7,0,9,0,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step220259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220260⟩, True.intro⟩, step220261⟩, True.intro⟩, step220262⟩, True.intro⟩, step220263⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81565 : Forces 13 101 10 [1,4,0,7,0,9,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step142295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142296⟩, True.intro⟩, step142297⟩, True.intro⟩, step142298⟩, True.intro⟩, step142299⟩, step142300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142301 : Forces 13 101 11 [1,4,0,7,0,0,9,3,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step142302 : Forces 13 101 11 [1,4,10,7,0,0,9,3,0,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x65525281293913452902946)] ?_
  decide +kernel

theorem step220264 : Forces 13 101 12 [1,4,0,7,10,0,9,3,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step220265 : Forces 13 101 12 [1,4,11,7,10,0,9,3,0,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x65325281e318a),(1,p 0x154c94a0318c)] ?_
  decide +kernel

theorem step384093 : Forces 13 101 14 [1,4,0,7,10,11,9,3,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step384094 : Forces 13 101 14 [1,4,13,7,10,11,9,3,0,0,6,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step422030 : Forces 13 101 15 [1,4,0,7,10,11,9,3,13,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step422031 : Forces 13 101 15 [1,4,14,7,10,11,9,3,13,0,6,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step422032 : Forces 13 101 15 [1,4,0,7,10,11,9,3,13,14,6,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step384095 : Forces 13 101 14 [1,4,0,7,10,11,9,3,13,0,6,2] [] Required := by
  refine splitGap ?_ step422030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384096 : Forces 13 101 14 [1,4,0,7,10,11,9,3,0,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step313495 : Forces 13 101 13 [1,4,0,7,10,11,9,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step384093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384094⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384095⟩, step384096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220266 : Forces 13 101 12 [1,4,0,7,10,11,9,3,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step313495
  decide +kernel

theorem step384097 : Forces 13 101 14 [1,4,0,7,10,0,9,3,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step384098 : Forces 13 101 14 [1,4,13,7,10,0,9,3,11,0,6,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step384099 : Forces 13 101 14 [1,4,0,7,10,13,9,3,11,0,6,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step384100 : Forces 13 101 14 [1,4,0,7,10,0,9,3,11,13,6,2] [] Required := by
  refine priced 10000 [(741,p 0x4c831441882c518828c2),(370,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step313496 : Forces 13 101 13 [1,4,0,7,10,0,9,3,11,0,6,2] [] Required := by
  refine splitGap ?_ step384097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384098⟩, True.intro⟩, True.intro⟩, step384099⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220267 : Forces 13 101 12 [1,4,0,7,10,0,9,3,11,0,6,2] [] Required := by
  refine advance 6 8 ?_ step313496
  decide +kernel

theorem step220268 : Forces 13 101 12 [1,4,0,7,10,0,9,3,0,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step142303 : Forces 13 101 11 [1,4,0,7,10,0,9,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step220264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220265⟩, True.intro⟩, True.intro⟩, step220266⟩, True.intro⟩, True.intro⟩, step220267⟩, step220268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220269 : Forces 13 101 12 [1,4,0,7,0,10,9,3,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step220270 : Forces 13 101 12 [1,4,11,7,0,10,9,3,0,0,6,2] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step384101 : Forces 13 101 14 [1,4,0,7,11,10,9,3,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step384102 : Forces 13 101 14 [1,4,13,7,11,10,9,3,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step422033 : Forces 13 101 15 [1,4,0,7,11,10,9,3,13,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step422034 : Forces 13 101 15 [1,4,14,7,11,10,9,3,13,0,6,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step422035 : Forces 13 101 15 [1,4,0,7,11,10,9,3,13,14,6,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step384103 : Forces 13 101 14 [1,4,0,7,11,10,9,3,13,0,6,2] [] Required := by
  refine splitGap ?_ step422033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422034⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384104 : Forces 13 101 14 [1,4,0,7,11,10,9,3,0,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step313497 : Forces 13 101 13 [1,4,0,7,11,10,9,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step384101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384102⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384103⟩, step384104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220271 : Forces 13 101 12 [1,4,0,7,11,10,9,3,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step313497
  decide +kernel

theorem step384105 : Forces 13 101 14 [1,4,0,7,0,10,9,3,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step440154 : Forces 13 101 16 [1,4,13,7,0,10,9,3,11,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step440155 : Forces 13 101 16 [1,4,13,7,15,10,9,3,11,0,6,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step440156 : Forces 13 101 16 [1,4,13,7,0,10,9,3,11,15,6,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step422036 : Forces 13 101 15 [1,4,13,7,0,10,9,3,11,0,6,2] [] Required := by
  refine splitGap ?_ step440154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440155⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384106 : Forces 13 101 14 [1,4,13,7,0,10,9,3,11,0,6,2] [] Required := by
  refine advance 7 9 ?_ step422036
  decide +kernel

theorem step384107 : Forces 13 101 14 [1,4,0,7,13,10,9,3,11,0,6,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step384108 : Forces 13 101 14 [1,4,0,7,0,10,9,3,11,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step313498 : Forces 13 101 13 [1,4,0,7,0,10,9,3,11,0,6,2] [] Required := by
  refine splitGap ?_ step384105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384106⟩, True.intro⟩, step384107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220272 : Forces 13 101 12 [1,4,0,7,0,10,9,3,11,0,6,2] [] Required := by
  refine advance 6 8 ?_ step313498
  decide +kernel

theorem step220273 : Forces 13 101 12 [1,4,0,7,0,10,9,3,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step142304 : Forces 13 101 11 [1,4,0,7,0,10,9,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step220269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220270⟩, True.intro⟩, step220271⟩, True.intro⟩, True.intro⟩, True.intro⟩, step220272⟩, step220273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220274 : Forces 13 101 12 [1,4,0,7,0,0,9,3,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step220275 : Forces 13 101 12 [1,4,11,7,0,0,9,3,10,0,6,2] [] Required := by
  refine collision 1 4 6 9 22 ?_
  decide +kernel

theorem step422037 : Forces 13 101 15 [1,4,0,7,11,0,9,3,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step422038 : Forces 13 101 15 [1,4,14,7,11,0,9,3,10,0,6,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step440157 : Forces 13 101 16 [1,4,0,7,11,14,9,3,10,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step440158 : Forces 13 101 16 [1,4,15,7,11,14,9,3,10,0,6,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step440159 : Forces 13 101 16 [1,4,0,7,11,14,9,3,10,15,6,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step422039 : Forces 13 101 15 [1,4,0,7,11,14,9,3,10,0,6,2] [] Required := by
  refine splitGap ?_ step440157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440158⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422040 : Forces 13 101 15 [1,4,0,7,11,0,9,3,10,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step384109 : Forces 13 101 14 [1,4,0,7,11,0,9,3,10,0,6,2] [] Required := by
  refine splitGap ?_ step422037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422038⟩, True.intro⟩, True.intro⟩, step422039⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313499 : Forces 13 101 13 [1,4,0,7,11,0,9,3,10,0,6,2] [] Required := by
  refine advance 7 9 ?_ step384109
  decide +kernel

theorem step220276 : Forces 13 101 12 [1,4,0,7,11,0,9,3,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step313499
  decide +kernel

theorem step422041 : Forces 13 101 15 [1,4,0,7,0,11,9,3,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step440160 : Forces 13 101 16 [1,4,14,7,0,11,9,3,10,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step440161 : Forces 13 101 16 [1,4,14,7,15,11,9,3,10,0,6,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step440162 : Forces 13 101 16 [1,4,14,7,0,11,9,3,10,15,6,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step422042 : Forces 13 101 15 [1,4,14,7,0,11,9,3,10,0,6,2] [] Required := by
  refine splitGap ?_ step440160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440161⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440163 : Forces 13 101 16 [1,4,0,7,14,11,9,3,10,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step440164 : Forces 13 101 16 [1,4,15,7,14,11,9,3,10,0,6,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step440165 : Forces 13 101 16 [1,4,0,7,14,11,9,3,10,15,6,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step422043 : Forces 13 101 15 [1,4,0,7,14,11,9,3,10,0,6,2] [] Required := by
  refine splitGap ?_ step440163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440164⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422044 : Forces 13 101 15 [1,4,0,7,0,11,9,3,10,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step384110 : Forces 13 101 14 [1,4,0,7,0,11,9,3,10,0,6,2] [] Required := by
  refine splitGap ?_ step422041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422042⟩, True.intro⟩, step422043⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313500 : Forces 13 101 13 [1,4,0,7,0,11,9,3,10,0,6,2] [] Required := by
  refine advance 7 9 ?_ step384110
  decide +kernel

theorem step220277 : Forces 13 101 12 [1,4,0,7,0,11,9,3,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step313500
  decide +kernel

theorem step220278 : Forces 13 101 12 [1,4,0,7,0,0,9,3,10,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step142305 : Forces 13 101 11 [1,4,0,7,0,0,9,3,10,0,6,2] [] Required := by
  refine splitGap ?_ step220274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220275⟩, True.intro⟩, step220276⟩, step220277⟩, True.intro⟩, True.intro⟩, True.intro⟩, step220278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220279 : Forces 13 101 12 [1,4,0,7,0,0,9,3,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step220280 : Forces 13 101 12 [1,4,11,7,0,0,9,3,0,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step220281 : Forces 13 101 12 [1,4,0,7,11,0,9,3,0,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step384111 : Forces 13 101 14 [1,4,0,7,0,11,9,3,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step384112 : Forces 13 101 14 [1,4,13,7,0,11,9,3,0,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step384113 : Forces 13 101 14 [1,4,0,7,13,11,9,3,0,10,6,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step384114 : Forces 13 101 14 [1,4,0,7,0,11,9,3,13,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step313501 : Forces 13 101 13 [1,4,0,7,0,11,9,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step384111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384112⟩, True.intro⟩, step384113⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384114⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220282 : Forces 13 101 12 [1,4,0,7,0,11,9,3,0,10,6,2] [] Required := by
  refine advance 6 8 ?_ step313501
  decide +kernel

theorem step220283 : Forces 13 101 12 [1,4,0,7,0,0,9,3,11,10,6,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step142306 : Forces 13 101 11 [1,4,0,7,0,0,9,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step220279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220280⟩, True.intro⟩, step220281⟩, step220282⟩, True.intro⟩, True.intro⟩, step220283⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81566 : Forces 13 101 10 [1,4,0,7,0,0,9,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step142301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142302⟩, True.intro⟩, step142303⟩, step142304⟩, True.intro⟩, True.intro⟩, step142305⟩, step142306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142307 : Forces 13 101 11 [1,4,0,7,0,0,0,3,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step220284 : Forces 13 101 12 [1,4,10,7,0,0,0,3,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134d11ca40a51852882942),(1,p 0x1931492689e3148),(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step220285 : Forces 13 101 12 [1,4,10,7,11,0,0,3,9,0,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x192d4914a4134463143188),(1428,p 0x294a22318c)] ?_
  decide +kernel

theorem step384115 : Forces 13 101 14 [1,4,10,7,0,11,0,3,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step447609 : Forces 13 101 17 [1,4,10,7,13,11,0,3,9,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step447610 : Forces 13 101 17 [1,4,10,7,13,11,16,3,9,0,6,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step447611 : Forces 13 101 17 [1,4,10,7,13,11,0,3,9,16,6,2] [] Required := by
  refine collision 4 6 9 12 24 ?_
  decide +kernel

theorem step440166 : Forces 13 101 16 [1,4,10,7,13,11,0,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step447609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447610⟩, True.intro⟩, True.intro⟩, step447611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422045 : Forces 13 101 15 [1,4,10,7,13,11,0,3,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step440166
  decide +kernel

theorem step384116 : Forces 13 101 14 [1,4,10,7,13,11,0,3,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step422045
  decide +kernel

theorem step384117 : Forces 13 101 14 [1,4,10,7,0,11,13,3,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xa528294a)] ?_
  decide +kernel

theorem step384118 : Forces 13 101 14 [1,4,10,7,0,11,0,3,9,13,6,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step313502 : Forces 13 101 13 [1,4,10,7,0,11,0,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step384115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384116⟩, True.intro⟩, step384117⟩, True.intro⟩, True.intro⟩, step384118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220286 : Forces 13 101 12 [1,4,10,7,0,11,0,3,9,0,6,2] [] Required := by
  refine advance 7 9 ?_ step313502
  decide +kernel

theorem step220287 : Forces 13 101 12 [1,4,10,7,0,0,11,3,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step220288 : Forces 13 101 12 [1,4,10,7,0,0,0,3,9,11,6,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step142308 : Forces 13 101 11 [1,4,10,7,0,0,0,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step220284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step220285⟩, step220286⟩, step220287⟩, True.intro⟩, True.intro⟩, step220288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220289 : Forces 13 101 12 [1,4,0,7,10,0,0,3,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step220290 : Forces 13 101 12 [1,4,11,7,10,0,0,3,9,0,6,2] [] Required := by
  refine priced 9999 [(769,p 0x19314918a4134463143188),(3077,p 0x294a22318c),(3077,p 0x318c)] ?_
  decide +kernel

theorem step384119 : Forces 13 101 14 [1,4,0,7,10,11,0,3,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step384120 : Forces 13 101 14 [1,4,13,7,10,11,0,3,9,0,6,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step422046 : Forces 13 101 15 [1,4,0,7,10,11,13,3,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step422047 : Forces 13 101 15 [1,4,14,7,10,11,13,3,9,0,6,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step422048 : Forces 13 101 15 [1,4,0,7,10,11,13,3,9,14,6,2] [] Required := by
  refine collision 4 7 7 12 34 ?_
  decide +kernel

theorem step384121 : Forces 13 101 14 [1,4,0,7,10,11,13,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step422046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422047⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384122 : Forces 13 101 14 [1,4,0,7,10,11,0,3,9,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step313503 : Forces 13 101 13 [1,4,0,7,10,11,0,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step384119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384120⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384121⟩, True.intro⟩, True.intro⟩, step384122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220291 : Forces 13 101 12 [1,4,0,7,10,11,0,3,9,0,6,2] [] Required := by
  refine advance 7 9 ?_ step313503
  decide +kernel

theorem step384123 : Forces 13 101 14 [1,4,0,7,10,0,11,3,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step384124 : Forces 13 101 14 [1,4,13,7,10,0,11,3,9,0,6,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step384125 : Forces 13 101 14 [1,4,0,7,10,13,11,3,9,0,6,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step384126 : Forces 13 101 14 [1,4,0,7,10,0,11,3,9,13,6,2] [] Required := by
  refine priced 10000 [(741,p 0x4c831441882c518828c2),(370,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step313504 : Forces 13 101 13 [1,4,0,7,10,0,11,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step384123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384124⟩, True.intro⟩, True.intro⟩, step384125⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220292 : Forces 13 101 12 [1,4,0,7,10,0,11,3,9,0,6,2] [] Required := by
  refine advance 7 9 ?_ step313504
  decide +kernel

theorem step220293 : Forces 13 101 12 [1,4,0,7,10,0,0,3,9,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step142309 : Forces 13 101 11 [1,4,0,7,10,0,0,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step220289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220290⟩, True.intro⟩, True.intro⟩, step220291⟩, step220292⟩, True.intro⟩, True.intro⟩, step220293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220294 : Forces 13 101 12 [1,4,0,7,0,10,0,3,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step384127 : Forces 13 101 14 [1,4,11,7,0,10,0,3,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step384128 : Forces 13 101 14 [1,4,11,7,13,10,0,3,9,0,6,2] [] Required := by
  refine collision 0 4 4 6 23 ?_
  decide +kernel

theorem step384129 : Forces 13 101 14 [1,4,11,7,0,10,13,3,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step384130 : Forces 13 101 14 [1,4,11,7,0,10,0,3,9,13,6,2] [] Required := by
  refine collision 1 4 8 10 22 ?_
  decide +kernel

theorem step313505 : Forces 13 101 13 [1,4,11,7,0,10,0,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step384127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384128⟩, True.intro⟩, step384129⟩, True.intro⟩, True.intro⟩, step384130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220295 : Forces 13 101 12 [1,4,11,7,0,10,0,3,9,0,6,2] [] Required := by
  refine advance 7 9 ?_ step313505
  decide +kernel

theorem step384131 : Forces 13 101 14 [1,4,0,7,11,10,0,3,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step384132 : Forces 13 101 14 [1,4,13,7,11,10,0,3,9,0,6,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step422049 : Forces 13 101 15 [1,4,0,7,11,10,13,3,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step422050 : Forces 13 101 15 [1,4,14,7,11,10,13,3,9,0,6,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step422051 : Forces 13 101 15 [1,4,0,7,11,10,13,3,9,14,6,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step384133 : Forces 13 101 14 [1,4,0,7,11,10,13,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step422049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422050⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384134 : Forces 13 101 14 [1,4,0,7,11,10,0,3,9,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step313506 : Forces 13 101 13 [1,4,0,7,11,10,0,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step384131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384132⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384133⟩, True.intro⟩, True.intro⟩, step384134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220296 : Forces 13 101 12 [1,4,0,7,11,10,0,3,9,0,6,2] [] Required := by
  refine advance 7 9 ?_ step313506
  decide +kernel

theorem step384135 : Forces 13 101 14 [1,4,0,7,0,10,11,3,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step384136 : Forces 13 101 14 [1,4,13,7,0,10,11,3,9,0,6,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step384137 : Forces 13 101 14 [1,4,0,7,13,10,11,3,9,0,6,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step384138 : Forces 13 101 14 [1,4,0,7,0,10,11,3,9,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step313507 : Forces 13 101 13 [1,4,0,7,0,10,11,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step384135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384136⟩, True.intro⟩, step384137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220297 : Forces 13 101 12 [1,4,0,7,0,10,11,3,9,0,6,2] [] Required := by
  refine advance 7 9 ?_ step313507
  decide +kernel

theorem step220298 : Forces 13 101 12 [1,4,0,7,0,10,0,3,9,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step142310 : Forces 13 101 11 [1,4,0,7,0,10,0,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step220294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220295⟩, True.intro⟩, step220296⟩, True.intro⟩, step220297⟩, True.intro⟩, True.intro⟩, step220298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220299 : Forces 13 101 12 [1,4,0,7,0,0,10,3,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step220300 : Forces 13 101 12 [1,4,11,7,0,0,10,3,9,0,6,2] [] Required := by
  refine collision 1 4 6 9 22 ?_
  decide +kernel

theorem step422052 : Forces 13 101 15 [1,4,0,7,11,0,10,3,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step422053 : Forces 13 101 15 [1,4,14,7,11,0,10,3,9,0,6,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step440167 : Forces 13 101 16 [1,4,0,7,11,14,10,3,9,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step440168 : Forces 13 101 16 [1,4,15,7,11,14,10,3,9,0,6,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step440169 : Forces 13 101 16 [1,4,0,7,11,14,10,3,9,15,6,2] [] Required := by
  refine collision 3 6 8 12 32 ?_
  decide +kernel

theorem step422054 : Forces 13 101 15 [1,4,0,7,11,14,10,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step440167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440168⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422055 : Forces 13 101 15 [1,4,0,7,11,0,10,3,9,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step384139 : Forces 13 101 14 [1,4,0,7,11,0,10,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step422052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422053⟩, True.intro⟩, True.intro⟩, step422054⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313508 : Forces 13 101 13 [1,4,0,7,11,0,10,3,9,0,6,2] [] Required := by
  refine advance 6 8 ?_ step384139
  decide +kernel

theorem step220301 : Forces 13 101 12 [1,4,0,7,11,0,10,3,9,0,6,2] [] Required := by
  refine advance 7 9 ?_ step313508
  decide +kernel

theorem step422056 : Forces 13 101 15 [1,4,0,7,0,11,10,3,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step422057 : Forces 13 101 15 [1,4,14,7,0,11,10,3,9,0,6,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step422058 : Forces 13 101 15 [1,4,0,7,14,11,10,3,9,0,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step422059 : Forces 13 101 15 [1,4,0,7,0,11,10,3,9,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step384140 : Forces 13 101 14 [1,4,0,7,0,11,10,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step422056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422057⟩, True.intro⟩, step422058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313509 : Forces 13 101 13 [1,4,0,7,0,11,10,3,9,0,6,2] [] Required := by
  refine advance 6 8 ?_ step384140
  decide +kernel

theorem step220302 : Forces 13 101 12 [1,4,0,7,0,11,10,3,9,0,6,2] [] Required := by
  refine advance 7 9 ?_ step313509
  decide +kernel

theorem step220303 : Forces 13 101 12 [1,4,0,7,0,0,10,3,9,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step142311 : Forces 13 101 11 [1,4,0,7,0,0,10,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step220299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220300⟩, True.intro⟩, step220301⟩, step220302⟩, True.intro⟩, True.intro⟩, True.intro⟩, step220303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142312 : Forces 13 101 11 [1,4,0,7,0,0,0,3,9,10,6,2] [] Required := by
  refine priced 10000 [(667,p 0x269a239482c518828c2),(666,p 0x2689e314824418820c2)] ?_
  decide +kernel

theorem step81567 : Forces 13 101 10 [1,4,0,7,0,0,0,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step142307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142308⟩, True.intro⟩, step142309⟩, step142310⟩, step142311⟩, True.intro⟩, True.intro⟩, step142312⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
