import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32127 : Forces 14 118 11 [1,3,0,0,0,6,0,8,0,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step32128 : Forces 14 118 11 [1,3,10,0,0,6,0,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step59862 : Forces 14 118 12 [1,3,0,10,0,6,0,8,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step59863 : Forces 14 118 12 [1,3,11,10,0,6,0,8,0,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step102996 : Forces 14 118 13 [1,3,0,10,11,6,0,8,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step102997 : Forces 14 118 13 [1,3,12,10,11,6,0,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step143250 : Forces 14 118 14 [1,3,0,10,11,6,12,8,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step143251 : Forces 14 118 14 [1,3,13,10,11,6,12,8,0,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step143252 : Forces 14 118 14 [1,3,0,10,11,6,12,8,13,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step143253 : Forces 14 118 14 [1,3,0,10,11,6,12,8,0,13,9,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step102998 : Forces 14 118 13 [1,3,0,10,11,6,12,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step143250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143251⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143252⟩, step143253⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143254 : Forces 14 118 14 [1,3,0,10,11,6,0,8,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step143255 : Forces 14 118 14 [1,3,13,10,11,6,0,8,12,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step143256 : Forces 14 118 14 [1,3,0,10,11,6,13,8,12,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step143257 : Forces 14 118 14 [1,3,0,10,11,6,0,8,12,13,9,5,2] [] Required := by
  refine collision 3 6 9 12 27 ?_
  decide +kernel

theorem step102999 : Forces 14 118 13 [1,3,0,10,11,6,0,8,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step143254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143255⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143256⟩, True.intro⟩, True.intro⟩, step143257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103000 : Forces 14 118 13 [1,3,0,10,11,6,0,8,0,12,9,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step59864 : Forces 14 118 12 [1,3,0,10,11,6,0,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step102996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102997⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102998⟩, True.intro⟩, step102999⟩, step103000⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103001 : Forces 14 118 13 [1,3,0,10,0,6,11,8,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step103002 : Forces 14 118 13 [1,3,12,10,0,6,11,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step143258 : Forces 14 118 14 [1,3,0,10,12,6,11,8,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step143259 : Forces 14 118 14 [1,3,13,10,12,6,11,8,0,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step176340 : Forces 14 118 16 [1,3,0,10,12,6,11,8,13,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step176341 : Forces 14 118 16 [1,3,15,10,12,6,11,8,13,0,9,5,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step176342 : Forces 14 118 16 [1,3,0,10,12,6,11,8,13,15,9,5,2] [] Required := by
  refine collision 4 7 9 12 29 ?_
  decide +kernel

theorem step165998 : Forces 14 118 15 [1,3,0,10,12,6,11,8,13,0,9,5,2] [] Required := by
  refine splitGap ?_ step176340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176341⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176342⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143260 : Forces 14 118 14 [1,3,0,10,12,6,11,8,13,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step165998
  decide +kernel

theorem step143261 : Forces 14 118 14 [1,3,0,10,12,6,11,8,0,13,9,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step103003 : Forces 14 118 13 [1,3,0,10,12,6,11,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step143258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143259⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143260⟩, step143261⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143262 : Forces 14 118 14 [1,3,0,10,0,6,11,8,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step143263 : Forces 14 118 14 [1,3,13,10,0,6,11,8,12,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step143264 : Forces 14 118 14 [1,3,0,10,13,6,11,8,12,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step143265 : Forces 14 118 14 [1,3,0,10,0,6,11,8,12,13,9,5,2] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step103004 : Forces 14 118 13 [1,3,0,10,0,6,11,8,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step143262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143263⟩, True.intro⟩, step143264⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143265⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143266 : Forces 14 118 14 [1,3,0,10,0,6,11,8,0,12,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step143267 : Forces 14 118 14 [1,3,13,10,0,6,11,8,0,12,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step143268 : Forces 14 118 14 [1,3,0,10,13,6,11,8,0,12,9,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step143269 : Forces 14 118 14 [1,3,0,10,0,6,11,8,13,12,9,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step103005 : Forces 14 118 13 [1,3,0,10,0,6,11,8,0,12,9,5,2] [] Required := by
  refine splitGap ?_ step143266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143267⟩, True.intro⟩, step143268⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143269⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59865 : Forces 14 118 12 [1,3,0,10,0,6,11,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step103001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103002⟩, True.intro⟩, step103003⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103004⟩, step103005⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103006 : Forces 14 118 13 [1,3,0,10,0,6,0,8,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step103007 : Forces 14 118 13 [1,3,12,10,0,6,0,8,11,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step143270 : Forces 14 118 14 [1,3,0,10,12,6,0,8,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step143271 : Forces 14 118 14 [1,3,13,10,12,6,0,8,11,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step143272 : Forces 14 118 14 [1,3,0,10,12,6,13,8,11,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step143273 : Forces 14 118 14 [1,3,0,10,12,6,0,8,11,13,9,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step103008 : Forces 14 118 13 [1,3,0,10,12,6,0,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step143270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143271⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143272⟩, True.intro⟩, True.intro⟩, step143273⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143274 : Forces 14 118 14 [1,3,0,10,0,6,12,8,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step143275 : Forces 14 118 14 [1,3,13,10,0,6,12,8,11,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step143276 : Forces 14 118 14 [1,3,0,10,13,6,12,8,11,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step143277 : Forces 14 118 14 [1,3,0,10,0,6,12,8,11,13,9,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step103009 : Forces 14 118 13 [1,3,0,10,0,6,12,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step143274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143275⟩, True.intro⟩, step143276⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143277⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143278 : Forces 14 118 14 [1,3,0,10,0,6,0,8,11,12,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step143279 : Forces 14 118 14 [1,3,13,10,0,6,0,8,11,12,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step143280 : Forces 14 118 14 [1,3,0,10,13,6,0,8,11,12,9,5,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step143281 : Forces 14 118 14 [1,3,0,10,0,6,13,8,11,12,9,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step103010 : Forces 14 118 13 [1,3,0,10,0,6,0,8,11,12,9,5,2] [] Required := by
  refine splitGap ?_ step143278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143279⟩, True.intro⟩, step143280⟩, True.intro⟩, step143281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59866 : Forces 14 118 12 [1,3,0,10,0,6,0,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step103006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103007⟩, True.intro⟩, step103008⟩, True.intro⟩, step103009⟩, True.intro⟩, True.intro⟩, step103010⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103011 : Forces 14 118 13 [1,3,0,10,0,6,0,8,0,11,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step103012 : Forces 14 118 13 [1,3,12,10,0,6,0,8,0,11,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step143282 : Forces 14 118 14 [1,3,0,10,12,6,0,8,0,11,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step143283 : Forces 14 118 14 [1,3,13,10,12,6,0,8,0,11,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step143284 : Forces 14 118 14 [1,3,0,10,12,6,13,8,0,11,9,5,2] [] Required := by
  refine collision 5 8 9 13 27 ?_
  decide +kernel

theorem step176343 : Forces 14 118 16 [1,3,0,10,12,6,0,8,13,11,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step176344 : Forces 14 118 16 [1,3,15,10,12,6,0,8,13,11,9,5,2] [] Required := by
  refine collision 2 4 9 12 25 ?_
  decide +kernel

theorem step176345 : Forces 14 118 16 [1,3,0,10,12,6,15,8,13,11,9,5,2] [] Required := by
  refine collision 4 7 8 11 33 ?_
  decide +kernel

theorem step165999 : Forces 14 118 15 [1,3,0,10,12,6,0,8,13,11,9,5,2] [] Required := by
  refine splitGap ?_ step176343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176344⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143285 : Forces 14 118 14 [1,3,0,10,12,6,0,8,13,11,9,5,2] [] Required := by
  refine advance 10 12 ?_ step165999
  decide +kernel

theorem step103013 : Forces 14 118 13 [1,3,0,10,12,6,0,8,0,11,9,5,2] [] Required := by
  refine splitGap ?_ step143282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143283⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143284⟩, True.intro⟩, step143285⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103014 : Forces 14 118 13 [1,3,0,10,0,6,12,8,0,11,9,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step103015 : Forces 14 118 13 [1,3,0,10,0,6,0,8,12,11,9,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step59867 : Forces 14 118 12 [1,3,0,10,0,6,0,8,0,11,9,5,2] [] Required := by
  refine splitGap ?_ step103011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103012⟩, True.intro⟩, step103013⟩, True.intro⟩, step103014⟩, True.intro⟩, step103015⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32129 : Forces 14 118 11 [1,3,0,10,0,6,0,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step59862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59863⟩, True.intro⟩, step59864⟩, True.intro⟩, step59865⟩, True.intro⟩, step59866⟩, step59867⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32130 : Forces 14 118 11 [1,3,0,0,10,6,0,8,0,0,9,5,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step32131 : Forces 14 118 11 [1,3,0,0,0,6,10,8,0,0,9,5,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step59868 : Forces 14 118 12 [1,3,0,0,0,6,0,8,10,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step59869 : Forces 14 118 12 [1,3,11,0,0,6,0,8,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step103016 : Forces 14 118 13 [1,3,0,11,0,6,0,8,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step103017 : Forces 14 118 13 [1,3,12,11,0,6,0,8,10,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step103018 : Forces 14 118 13 [1,3,0,11,12,6,0,8,10,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step103019 : Forces 14 118 13 [1,3,0,11,0,6,12,8,10,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step103020 : Forces 14 118 13 [1,3,0,11,0,6,0,8,10,12,9,5,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step59870 : Forces 14 118 12 [1,3,0,11,0,6,0,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step103016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103017⟩, True.intro⟩, step103018⟩, True.intro⟩, step103019⟩, True.intro⟩, True.intro⟩, step103020⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103021 : Forces 14 118 13 [1,3,0,0,11,6,0,8,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step103022 : Forces 14 118 13 [1,3,12,0,11,6,0,8,10,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step143286 : Forces 14 118 14 [1,3,0,12,11,6,0,8,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step143287 : Forces 14 118 14 [1,3,13,12,11,6,0,8,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step176346 : Forces 14 118 16 [1,3,0,12,11,6,13,8,10,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step176347 : Forces 14 118 16 [1,3,15,12,11,6,13,8,10,0,9,5,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step176348 : Forces 14 118 16 [1,3,0,12,11,6,13,8,10,15,9,5,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step166000 : Forces 14 118 15 [1,3,0,12,11,6,13,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step176346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176347⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176348⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143288 : Forces 14 118 14 [1,3,0,12,11,6,13,8,10,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step166000
  decide +kernel

theorem step143289 : Forces 14 118 14 [1,3,0,12,11,6,0,8,10,13,9,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step103023 : Forces 14 118 13 [1,3,0,12,11,6,0,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step143286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143287⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143288⟩, True.intro⟩, True.intro⟩, step143289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103024 : Forces 14 118 13 [1,3,0,0,11,6,12,8,10,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step103025 : Forces 14 118 13 [1,3,0,0,11,6,0,8,10,12,9,5,2] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step59871 : Forces 14 118 12 [1,3,0,0,11,6,0,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step103021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103022⟩, step103023⟩, True.intro⟩, True.intro⟩, step103024⟩, True.intro⟩, True.intro⟩, step103025⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103026 : Forces 14 118 13 [1,3,0,0,0,6,11,8,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e44f34518828c2),(2,p 0x6ca52452903cd24418820c2),(2,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step103027 : Forces 14 118 13 [1,3,12,0,0,6,11,8,10,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step143290 : Forces 14 118 14 [1,3,0,12,0,6,11,8,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step143291 : Forces 14 118 14 [1,3,13,12,0,6,11,8,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step143292 : Forces 14 118 14 [1,3,0,12,13,6,11,8,10,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step143293 : Forces 14 118 14 [1,3,0,12,0,6,11,8,10,13,9,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step103028 : Forces 14 118 13 [1,3,0,12,0,6,11,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step143290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143291⟩, True.intro⟩, step143292⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143293⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103029 : Forces 14 118 13 [1,3,0,0,12,6,11,8,10,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step103030 : Forces 14 118 13 [1,3,0,0,0,6,11,8,10,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x44f34518828c2),(2,p 0x3cd24418820c2),(2,p 0x3491c318818c2)] ?_
  decide +kernel

theorem step59872 : Forces 14 118 12 [1,3,0,0,0,6,11,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step103026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103027⟩, step103028⟩, step103029⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103030⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59873 : Forces 14 118 12 [1,3,0,0,0,6,0,8,10,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step32132 : Forces 14 118 11 [1,3,0,0,0,6,0,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step59868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59869⟩, step59870⟩, step59871⟩, True.intro⟩, step59872⟩, True.intro⟩, True.intro⟩, step59873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59874 : Forces 14 118 12 [1,3,0,0,0,6,0,8,0,10,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1b2d282a49cc44f34518828c2),(2,p 0x1529282641cc3cd24418820c2),(2,p 0x1325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step59875 : Forces 14 118 12 [1,3,11,0,0,6,0,8,0,10,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step103031 : Forces 14 118 13 [1,3,0,11,0,6,0,8,0,10,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step103032 : Forces 14 118 13 [1,3,12,11,0,6,0,8,0,10,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step143294 : Forces 14 118 14 [1,3,0,11,12,6,0,8,0,10,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step143295 : Forces 14 118 14 [1,3,13,11,12,6,0,8,0,10,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step143296 : Forces 14 118 14 [1,3,0,11,12,6,13,8,0,10,9,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step143297 : Forces 14 118 14 [1,3,0,11,12,6,0,8,13,10,9,5,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step103033 : Forces 14 118 13 [1,3,0,11,12,6,0,8,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step143294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143295⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143296⟩, True.intro⟩, step143297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103034 : Forces 14 118 13 [1,3,0,11,0,6,12,8,0,10,9,5,2] [] Required := by
  refine collision 5 8 9 13 26 ?_
  decide +kernel

theorem step103035 : Forces 14 118 13 [1,3,0,11,0,6,0,8,12,10,9,5,2] [] Required := by
  refine priced 25 [(1,p 0x1524e622394834518828c2),(1,p 0x1524e62239482c518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step59876 : Forces 14 118 12 [1,3,0,11,0,6,0,8,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step103031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103032⟩, True.intro⟩, step103033⟩, True.intro⟩, step103034⟩, True.intro⟩, step103035⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103036 : Forces 14 118 13 [1,3,0,0,11,6,0,8,0,10,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step103037 : Forces 14 118 13 [1,3,12,0,11,6,0,8,0,10,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step143298 : Forces 14 118 14 [1,3,0,12,11,6,0,8,0,10,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step143299 : Forces 14 118 14 [1,3,13,12,11,6,0,8,0,10,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step143300 : Forces 14 118 14 [1,3,0,12,11,6,13,8,0,10,9,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step143301 : Forces 14 118 14 [1,3,0,12,11,6,0,8,13,10,9,5,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step103038 : Forces 14 118 13 [1,3,0,12,11,6,0,8,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step143298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143299⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143300⟩, True.intro⟩, step143301⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103039 : Forces 14 118 13 [1,3,0,0,11,6,12,8,0,10,9,5,2] [] Required := by
  refine collision 5 8 9 13 26 ?_
  decide +kernel

theorem step103040 : Forces 14 118 13 [1,3,0,0,11,6,0,8,12,10,9,5,2] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step59877 : Forces 14 118 12 [1,3,0,0,11,6,0,8,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step103036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103037⟩, step103038⟩, True.intro⟩, True.intro⟩, step103039⟩, True.intro⟩, step103040⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59878 : Forces 14 118 12 [1,3,0,0,0,6,11,8,0,10,9,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step59879 : Forces 14 118 12 [1,3,0,0,0,6,0,8,11,10,9,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step32133 : Forces 14 118 11 [1,3,0,0,0,6,0,8,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step59874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59875⟩, step59876⟩, step59877⟩, True.intro⟩, step59878⟩, True.intro⟩, step59879⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17399 : Forces 14 118 10 [1,3,0,0,0,6,0,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step32127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32128⟩, step32129⟩, step32130⟩, True.intro⟩, step32131⟩, True.intro⟩, step32132⟩, step32133⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17400 : Forces 14 118 10 [1,3,0,0,0,6,0,0,8,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa49cc44f34518828c2),(2,p 0x1b6ca524aa641cc3cd24418820c2),(2,p 0x6ca5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step32134 : Forces 14 118 11 [1,3,9,0,0,6,0,0,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e62278c41852082902),(2,p 0xdb6529255320e61e68841842082102),(2,p 0x3652944d11ce61a2108)] ?_
  decide +kernel

theorem step32135 : Forces 14 118 11 [1,3,9,10,0,6,0,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(1667,p 0xdae52924d11ce61a2948),(1666,p 0xcaa52924d11ce61a2948)] ?_
  decide +kernel

theorem step32136 : Forces 14 118 11 [1,3,9,0,10,6,0,0,8,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2e529444739c2108)] ?_
  decide +kernel

theorem step32137 : Forces 14 118 11 [1,3,9,0,0,6,10,0,8,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2e52942108162108)] ?_
  decide +kernel

theorem step59880 : Forces 14 118 12 [1,3,9,0,0,6,0,10,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step59881 : Forces 14 118 12 [1,3,9,11,0,6,0,10,8,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x36a94a4911ce61a2948)] ?_
  decide +kernel

theorem step59882 : Forces 14 118 12 [1,3,9,0,11,6,0,10,8,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xb94a50739c2108)] ?_
  decide +kernel

theorem step59883 : Forces 14 118 12 [1,3,9,0,0,6,11,10,8,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x17294a162108)] ?_
  decide +kernel

theorem step166001 : Forces 14 118 15 [1,3,9,0,0,6,0,10,8,11,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step176349 : Forces 14 118 16 [1,3,9,14,0,6,0,10,8,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step176350 : Forces 14 118 16 [1,3,9,14,15,6,0,10,8,11,0,5,2] [] Required := by
  refine collision 3 5 7 10 29 ?_
  decide +kernel

theorem step182363 : Forces 14 118 17 [1,3,9,14,0,6,15,10,8,11,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step182364 : Forces 14 118 17 [1,3,9,14,16,6,15,10,8,11,0,5,2] [] Required := by
  refine collision 2 5 5 9 39 ?_
  decide +kernel

theorem step182365 : Forces 14 118 17 [1,3,9,14,0,6,15,10,8,11,16,5,2] [] Required := by
  refine collision 2 4 10 13 23 ?_
  decide +kernel

theorem step176351 : Forces 14 118 16 [1,3,9,14,0,6,15,10,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step182363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182364⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176352 : Forces 14 118 16 [1,3,9,14,0,6,0,10,8,11,15,5,2] [] Required := by
  refine collision 1 4 9 11 26 ?_
  decide +kernel

theorem step166002 : Forces 14 118 15 [1,3,9,14,0,6,0,10,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step176349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176350⟩, True.intro⟩, step176351⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176353 : Forces 14 118 16 [1,3,9,0,14,6,0,10,8,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step176354 : Forces 14 118 16 [1,3,9,15,14,6,0,10,8,11,0,5,2] [] Required := by
  refine collision 3 5 7 10 29 ?_
  decide +kernel

theorem step182366 : Forces 14 118 17 [1,3,9,0,14,6,15,10,8,11,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182367 : Forces 14 118 17 [1,3,9,16,14,6,15,10,8,11,0,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step182368 : Forces 14 118 17 [1,3,9,0,14,6,15,10,8,11,16,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step176355 : Forces 14 118 16 [1,3,9,0,14,6,15,10,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step182366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182367⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176356 : Forces 14 118 16 [1,3,9,0,14,6,0,10,8,11,15,5,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step166003 : Forces 14 118 15 [1,3,9,0,14,6,0,10,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step176353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176354⟩, True.intro⟩, True.intro⟩, step176355⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176357 : Forces 14 118 16 [1,3,9,0,0,6,14,10,8,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step176358 : Forces 14 118 16 [1,3,9,15,0,6,14,10,8,11,0,5,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step182369 : Forces 14 118 17 [1,3,9,0,15,6,14,10,8,11,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182370 : Forces 14 118 17 [1,3,9,16,15,6,14,10,8,11,0,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step182371 : Forces 14 118 17 [1,3,9,0,15,6,14,10,8,11,16,5,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step176359 : Forces 14 118 16 [1,3,9,0,15,6,14,10,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step182369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182370⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176360 : Forces 14 118 16 [1,3,9,0,0,6,14,10,8,11,15,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step166004 : Forces 14 118 15 [1,3,9,0,0,6,14,10,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step176357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176358⟩, step176359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166005 : Forces 14 118 15 [1,3,9,0,0,6,0,10,8,11,14,5,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step143302 : Forces 14 118 14 [1,3,9,0,0,6,0,10,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step166001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step166002⟩, step166003⟩, True.intro⟩, step166004⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103041 : Forces 14 118 13 [1,3,9,0,0,6,0,10,8,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step143302
  decide +kernel

theorem step59884 : Forces 14 118 12 [1,3,9,0,0,6,0,10,8,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step103041
  decide +kernel

theorem step59885 : Forces 14 118 12 [1,3,9,0,0,6,0,10,8,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step32138 : Forces 14 118 11 [1,3,9,0,0,6,0,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step59880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step59881⟩, step59882⟩, True.intro⟩, step59883⟩, True.intro⟩, True.intro⟩, step59884⟩, step59885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59886 : Forces 14 118 12 [1,3,9,0,0,6,0,0,8,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e62278c41852082902),(2,p 0x366ad455320e61e68841842082102),(2,p 0x6ad64d11ce61a2108)] ?_
  decide +kernel

theorem step59887 : Forces 14 118 12 [1,3,9,11,0,6,0,0,8,10,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x6ad64d11ce61a2948)] ?_
  decide +kernel

theorem step59888 : Forces 14 118 12 [1,3,9,0,11,6,0,0,8,10,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ad644739c2108)] ?_
  decide +kernel

theorem step59889 : Forces 14 118 12 [1,3,9,0,0,6,11,0,8,10,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step166006 : Forces 14 118 15 [1,3,9,0,0,6,0,11,8,10,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step176361 : Forces 14 118 16 [1,3,9,14,0,6,0,11,8,10,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step176362 : Forces 14 118 16 [1,3,9,14,15,6,0,11,8,10,0,5,2] [] Required := by
  refine collision 3 5 7 10 29 ?_
  decide +kernel

theorem step176363 : Forces 14 118 16 [1,3,9,14,0,6,15,11,8,10,0,5,2] [] Required := by
  refine collision 1 4 6 8 26 ?_
  decide +kernel

theorem step176364 : Forces 14 118 16 [1,3,9,14,0,6,0,11,8,10,15,5,2] [] Required := by
  refine priced 3 [(1,p 0x111ce61a2948)] ?_
  decide +kernel

theorem step166007 : Forces 14 118 15 [1,3,9,14,0,6,0,11,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step176361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176362⟩, True.intro⟩, step176363⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176365 : Forces 14 118 16 [1,3,9,0,14,6,0,11,8,10,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step176366 : Forces 14 118 16 [1,3,9,15,14,6,0,11,8,10,0,5,2] [] Required := by
  refine collision 3 5 7 10 29 ?_
  decide +kernel

theorem step182372 : Forces 14 118 17 [1,3,9,0,14,6,15,11,8,10,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182373 : Forces 14 118 17 [1,3,9,16,14,6,15,11,8,10,0,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step182374 : Forces 14 118 17 [1,3,9,0,14,6,15,11,8,10,16,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step176367 : Forces 14 118 16 [1,3,9,0,14,6,15,11,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step182372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182373⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176368 : Forces 14 118 16 [1,3,9,0,14,6,0,11,8,10,15,5,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step166008 : Forces 14 118 15 [1,3,9,0,14,6,0,11,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step176365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176366⟩, True.intro⟩, True.intro⟩, step176367⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176369 : Forces 14 118 16 [1,3,9,0,0,6,14,11,8,10,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step182375 : Forces 14 118 17 [1,3,9,15,0,6,14,11,8,10,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step182376 : Forces 14 118 17 [1,3,9,15,16,6,14,11,8,10,0,5,2] [] Required := by
  refine collision 1 5 6 10 43 ?_
  decide +kernel

theorem step182377 : Forces 14 118 17 [1,3,9,15,0,6,14,11,8,10,16,5,2] [] Required := by
  refine collision 6 9 9 13 33 ?_
  decide +kernel

theorem step176370 : Forces 14 118 16 [1,3,9,15,0,6,14,11,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step182375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182378 : Forces 14 118 17 [1,3,9,0,15,6,14,11,8,10,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182379 : Forces 14 118 17 [1,3,9,16,15,6,14,11,8,10,0,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step182380 : Forces 14 118 17 [1,3,9,0,15,6,14,11,8,10,16,5,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step176371 : Forces 14 118 16 [1,3,9,0,15,6,14,11,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step182378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182379⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176372 : Forces 14 118 16 [1,3,9,0,0,6,14,11,8,10,15,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step166009 : Forces 14 118 15 [1,3,9,0,0,6,14,11,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step176369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176370⟩, step176371⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166010 : Forces 14 118 15 [1,3,9,0,0,6,0,11,8,10,14,5,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step143303 : Forces 14 118 14 [1,3,9,0,0,6,0,11,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step166006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step166007⟩, step166008⟩, True.intro⟩, step166009⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103042 : Forces 14 118 13 [1,3,9,0,0,6,0,11,8,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step143303
  decide +kernel

theorem step59890 : Forces 14 118 12 [1,3,9,0,0,6,0,11,8,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step103042
  decide +kernel

theorem step59891 : Forces 14 118 12 [1,3,9,0,0,6,0,0,8,10,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step32139 : Forces 14 118 11 [1,3,9,0,0,6,0,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step59886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step59887⟩, step59888⟩, True.intro⟩, step59889⟩, step59890⟩, True.intro⟩, True.intro⟩, step59891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32140 : Forces 14 118 11 [1,3,9,0,0,6,0,0,8,0,10,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x2e52924d11ce61a58841842082102),(2857,p 0x2a52924cf1ce61a2108)] ?_
  decide +kernel

theorem step17401 : Forces 14 118 10 [1,3,9,0,0,6,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step32134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32135⟩, step32136⟩, True.intro⟩, step32137⟩, step32138⟩, True.intro⟩, step32139⟩, step32140⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
