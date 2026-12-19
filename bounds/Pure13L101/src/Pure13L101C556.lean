import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step62845 : Forces 13 101 10 [1,3,0,0,0,6,0,0,0,8,2,5] [9] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f2c518828c2),(1,p 0x329a641cc3cd24418820c2),(1,p 0x269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step62846 : Forces 13 101 10 [1,3,9,0,0,6,0,0,0,8,2,5] [] Required := by
  refine priced 1 [(1,p 0x4d11ce7162108)] ?_
  decide +kernel

theorem step62847 : Forces 13 101 10 [1,3,0,9,0,6,0,0,0,8,2,5] [] Required := by
  refine priced 10002 [(1667,p 0x194d120e61e314824418820c2),(1666,p 0x1344739c294a),(1667,p 0x4210)] ?_
  decide +kernel

theorem step62848 : Forces 13 101 10 [1,3,0,0,9,6,0,0,0,8,2,5] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step62849 : Forces 13 101 10 [1,3,0,0,0,6,9,0,0,8,2,5] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step185254 : Forces 13 101 12 [1,3,0,0,0,6,0,9,0,8,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step185255 : Forces 13 101 12 [1,3,11,0,0,6,0,9,0,8,2,5] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step273380 : Forces 13 101 13 [1,3,0,11,0,6,0,9,0,8,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step273381 : Forces 13 101 13 [1,3,12,11,0,6,0,9,0,8,2,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step360253 : Forces 13 101 14 [1,3,0,11,12,6,0,9,0,8,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step360254 : Forces 13 101 14 [1,3,13,11,12,6,0,9,0,8,2,5] [] Required := by
  refine priced 1 [(1,p 0x94a439ce)] ?_
  decide +kernel

theorem step409577 : Forces 13 101 15 [1,3,0,11,12,6,13,9,0,8,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409578 : Forces 13 101 15 [1,3,14,11,12,6,13,9,0,8,2,5] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step409579 : Forces 13 101 15 [1,3,0,11,12,6,13,9,14,8,2,5] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step360255 : Forces 13 101 14 [1,3,0,11,12,6,13,9,0,8,2,5] [] Required := by
  refine splitGap ?_ step409577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409578⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409579⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360256 : Forces 13 101 14 [1,3,0,11,12,6,0,9,13,8,2,5] [] Required := by
  refine collision 3 5 8 11 23 ?_
  decide +kernel

theorem step273382 : Forces 13 101 13 [1,3,0,11,12,6,0,9,0,8,2,5] [] Required := by
  refine splitGap ?_ step360253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360254⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360255⟩, True.intro⟩, step360256⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360257 : Forces 13 101 14 [1,3,0,11,0,6,12,9,0,8,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step360258 : Forces 13 101 14 [1,3,13,11,0,6,12,9,0,8,2,5] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step409580 : Forces 13 101 15 [1,3,0,11,13,6,12,9,0,8,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409581 : Forces 13 101 15 [1,3,14,11,13,6,12,9,0,8,2,5] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step409582 : Forces 13 101 15 [1,3,0,11,13,6,12,9,14,8,2,5] [] Required := by
  refine collision 3 5 8 11 24 ?_
  decide +kernel

theorem step360259 : Forces 13 101 14 [1,3,0,11,13,6,12,9,0,8,2,5] [] Required := by
  refine splitGap ?_ step409580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409582⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360260 : Forces 13 101 14 [1,3,0,11,0,6,12,9,13,8,2,5] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step273383 : Forces 13 101 13 [1,3,0,11,0,6,12,9,0,8,2,5] [] Required := by
  refine splitGap ?_ step360257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360258⟩, True.intro⟩, step360259⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360260⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273384 : Forces 13 101 13 [1,3,0,11,0,6,0,9,12,8,2,5] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step185256 : Forces 13 101 12 [1,3,0,11,0,6,0,9,0,8,2,5] [] Required := by
  refine splitGap ?_ step273380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273381⟩, True.intro⟩, step273382⟩, True.intro⟩, step273383⟩, True.intro⟩, step273384⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273385 : Forces 13 101 13 [1,3,0,0,11,6,0,9,0,8,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step273386 : Forces 13 101 13 [1,3,12,0,11,6,0,9,0,8,2,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step360261 : Forces 13 101 14 [1,3,0,12,11,6,0,9,0,8,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step360262 : Forces 13 101 14 [1,3,13,12,11,6,0,9,0,8,2,5] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step409583 : Forces 13 101 15 [1,3,0,12,11,6,13,9,0,8,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409584 : Forces 13 101 15 [1,3,14,12,11,6,13,9,0,8,2,5] [] Required := by
  refine collision 0 4 4 7 30 ?_
  decide +kernel

theorem step409585 : Forces 13 101 15 [1,3,0,12,11,6,13,9,14,8,2,5] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step360263 : Forces 13 101 14 [1,3,0,12,11,6,13,9,0,8,2,5] [] Required := by
  refine splitGap ?_ step409583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409584⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409585⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360264 : Forces 13 101 14 [1,3,0,12,11,6,0,9,13,8,2,5] [] Required := by
  refine collision 3 5 8 11 23 ?_
  decide +kernel

theorem step273387 : Forces 13 101 13 [1,3,0,12,11,6,0,9,0,8,2,5] [] Required := by
  refine splitGap ?_ step360261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360262⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360263⟩, True.intro⟩, step360264⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273388 : Forces 13 101 13 [1,3,0,0,11,6,12,9,0,8,2,5] [] Required := by
  refine priced 5 [(1,p 0xb92940b1c318818c2),(1,p 0x94a448e18c4)] ?_
  decide +kernel

theorem step273389 : Forces 13 101 13 [1,3,0,0,11,6,0,9,12,8,2,5] [] Required := by
  refine priced 3 [(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step185257 : Forces 13 101 12 [1,3,0,0,11,6,0,9,0,8,2,5] [] Required := by
  refine splitGap ?_ step273385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273386⟩, step273387⟩, True.intro⟩, True.intro⟩, step273388⟩, True.intro⟩, step273389⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273390 : Forces 13 101 13 [1,3,0,0,0,6,11,9,0,8,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step273391 : Forces 13 101 13 [1,3,12,0,0,6,11,9,0,8,2,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step360265 : Forces 13 101 14 [1,3,0,12,0,6,11,9,0,8,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step360266 : Forces 13 101 14 [1,3,13,12,0,6,11,9,0,8,2,5] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step409586 : Forces 13 101 15 [1,3,0,12,13,6,11,9,0,8,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409587 : Forces 13 101 15 [1,3,14,12,13,6,11,9,0,8,2,5] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step409588 : Forces 13 101 15 [1,3,0,12,13,6,11,9,14,8,2,5] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step360267 : Forces 13 101 14 [1,3,0,12,13,6,11,9,0,8,2,5] [] Required := by
  refine splitGap ?_ step409586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409587⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409588⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360268 : Forces 13 101 14 [1,3,0,12,0,6,11,9,13,8,2,5] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step273392 : Forces 13 101 13 [1,3,0,12,0,6,11,9,0,8,2,5] [] Required := by
  refine splitGap ?_ step360265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360266⟩, True.intro⟩, step360267⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360268⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273393 : Forces 13 101 13 [1,3,0,0,12,6,11,9,0,8,2,5] [] Required := by
  refine priced 5 [(1,p 0xb92940b1c318818c2),(1,p 0x94a448e18c4)] ?_
  decide +kernel

theorem step273394 : Forces 13 101 13 [1,3,0,0,0,6,11,9,12,8,2,5] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step185258 : Forces 13 101 12 [1,3,0,0,0,6,11,9,0,8,2,5] [] Required := by
  refine splitGap ?_ step273390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273391⟩, step273392⟩, step273393⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273394⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185259 : Forces 13 101 12 [1,3,0,0,0,6,0,9,11,8,2,5] [] Required := by
  refine priced 3 [(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step116286 : Forces 13 101 11 [1,3,0,0,0,6,0,9,0,8,2,5] [] Required := by
  refine splitGap ?_ step185254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185255⟩, step185256⟩, step185257⟩, True.intro⟩, step185258⟩, True.intro⟩, step185259⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62850 : Forces 13 101 10 [1,3,0,0,0,6,0,9,0,8,2,5] [] Required := by
  refine advance 9 11 ?_ step116286
  decide +kernel

theorem step62851 : Forces 13 101 10 [1,3,0,0,0,6,0,0,9,8,2,5] [] Required := by
  refine priced 3 [(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step29515 : Forces 13 101 9 [1,3,0,0,0,6,0,0,0,8,2,5] [] Required := by
  refine splitGap ?_ step62845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62846⟩, step62847⟩, step62848⟩, True.intro⟩, step62849⟩, step62850⟩, step62851⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29516 : Forces 13 101 9 [1,3,0,0,0,0,6,0,0,0,2,5] [8] Required := by
  refine priced 18 [(1,p 0xcb2c92839344f2c518828c2),(1,p 0xcb299283913cd24418820c2),(1,p 0xca6990838f34b1c318818c2)] ?_
  decide +kernel

theorem step29517 : Forces 13 101 9 [1,3,8,0,0,0,6,0,0,0,2,5] [] Required := by
  refine priced 8 [(1,p 0x6594c941c89e58a41842082102),(1,p 0x5d344841c7962108),(1,p 0x4c84206962108)] ?_
  decide +kernel

end Pure13L101
