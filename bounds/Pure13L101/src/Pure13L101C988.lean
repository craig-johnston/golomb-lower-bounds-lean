import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step72481 : Forces 13 101 10 [1,3,0,6,0,0,0,8,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step72482 : Forces 13 101 10 [1,3,9,6,0,0,0,8,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step131416 : Forces 13 101 11 [1,3,0,6,9,0,0,8,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step131417 : Forces 13 101 11 [1,3,10,6,9,0,0,8,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step206268 : Forces 13 101 12 [1,3,0,6,9,10,0,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step206269 : Forces 13 101 12 [1,3,11,6,9,10,0,8,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step206270 : Forces 13 101 12 [1,3,0,6,9,10,11,8,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step206271 : Forces 13 101 12 [1,3,0,6,9,10,0,8,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step297447 : Forces 13 101 13 [1,3,0,6,9,10,0,8,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step297448 : Forces 13 101 13 [1,3,12,6,9,10,0,8,0,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step374338 : Forces 13 101 14 [1,3,0,6,9,10,12,8,0,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step374339 : Forces 13 101 14 [1,3,13,6,9,10,12,8,0,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step374340 : Forces 13 101 14 [1,3,0,6,9,10,12,8,13,11,5,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step297449 : Forces 13 101 13 [1,3,0,6,9,10,12,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step374338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374339⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374340⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374341 : Forces 13 101 14 [1,3,0,6,9,10,0,8,12,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step374342 : Forces 13 101 14 [1,3,13,6,9,10,0,8,12,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step374343 : Forces 13 101 14 [1,3,0,6,9,10,13,8,12,11,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step297450 : Forces 13 101 13 [1,3,0,6,9,10,0,8,12,11,5,2] [] Required := by
  refine splitGap ?_ step374341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374342⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206272 : Forces 13 101 12 [1,3,0,6,9,10,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step297447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297448⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297449⟩, True.intro⟩, step297450⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131418 : Forces 13 101 11 [1,3,0,6,9,10,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step206268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206269⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206270⟩, True.intro⟩, step206271⟩, step206272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206273 : Forces 13 101 12 [1,3,0,6,9,0,10,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step206274 : Forces 13 101 12 [1,3,11,6,9,0,10,8,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step297451 : Forces 13 101 13 [1,3,0,6,9,11,10,8,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step297452 : Forces 13 101 13 [1,3,12,6,9,11,10,8,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step297453 : Forces 13 101 13 [1,3,0,6,9,11,10,8,12,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step374344 : Forces 13 101 14 [1,3,0,6,9,11,10,8,0,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step374345 : Forces 13 101 14 [1,3,13,6,9,11,10,8,0,12,5,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step374346 : Forces 13 101 14 [1,3,0,6,9,11,10,8,13,12,5,2] [] Required := by
  refine collision 4 7 8 11 30 ?_
  decide +kernel

theorem step297454 : Forces 13 101 13 [1,3,0,6,9,11,10,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step374344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374346⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206275 : Forces 13 101 12 [1,3,0,6,9,11,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step297451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297452⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297453⟩, step297454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297455 : Forces 13 101 13 [1,3,0,6,9,0,10,8,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step297456 : Forces 13 101 13 [1,3,12,6,9,0,10,8,11,0,5,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step374347 : Forces 13 101 14 [1,3,0,6,9,12,10,8,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374348 : Forces 13 101 14 [1,3,13,6,9,12,10,8,11,0,5,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step374349 : Forces 13 101 14 [1,3,0,6,9,12,10,8,11,13,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step297457 : Forces 13 101 13 [1,3,0,6,9,12,10,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step374347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374348⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297458 : Forces 13 101 13 [1,3,0,6,9,0,10,8,11,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step206276 : Forces 13 101 12 [1,3,0,6,9,0,10,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step297455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297456⟩, True.intro⟩, True.intro⟩, step297457⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206277 : Forces 13 101 12 [1,3,0,6,9,0,10,8,0,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step131419 : Forces 13 101 11 [1,3,0,6,9,0,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step206273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206274⟩, True.intro⟩, True.intro⟩, step206275⟩, True.intro⟩, True.intro⟩, step206276⟩, step206277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206278 : Forces 13 101 12 [1,3,0,6,9,0,0,8,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step206279 : Forces 13 101 12 [1,3,11,6,9,0,0,8,10,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step297459 : Forces 13 101 13 [1,3,0,6,9,11,0,8,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step297460 : Forces 13 101 13 [1,3,12,6,9,11,0,8,10,0,5,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step297461 : Forces 13 101 13 [1,3,0,6,9,11,12,8,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step374350 : Forces 13 101 14 [1,3,0,6,9,11,0,8,10,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step374351 : Forces 13 101 14 [1,3,13,6,9,11,0,8,10,12,5,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step416721 : Forces 13 101 15 [1,3,0,6,9,11,13,8,10,12,5,2] [14] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step416722 : Forces 13 101 15 [1,3,14,6,9,11,13,8,10,12,5,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step374352 : Forces 13 101 14 [1,3,0,6,9,11,13,8,10,12,5,2] [] Required := by
  refine splitGap ?_ step416721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416722⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297462 : Forces 13 101 13 [1,3,0,6,9,11,0,8,10,12,5,2] [] Required := by
  refine splitGap ?_ step374350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374351⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374352⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206280 : Forces 13 101 12 [1,3,0,6,9,11,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step297459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297460⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297461⟩, True.intro⟩, True.intro⟩, step297462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297463 : Forces 13 101 13 [1,3,0,6,9,0,11,8,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step297464 : Forces 13 101 13 [1,3,12,6,9,0,11,8,10,0,5,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step374353 : Forces 13 101 14 [1,3,0,6,9,12,11,8,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374354 : Forces 13 101 14 [1,3,13,6,9,12,11,8,10,0,5,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step374355 : Forces 13 101 14 [1,3,0,6,9,12,11,8,10,13,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step297465 : Forces 13 101 13 [1,3,0,6,9,12,11,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step374353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374354⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297466 : Forces 13 101 13 [1,3,0,6,9,0,11,8,10,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step206281 : Forces 13 101 12 [1,3,0,6,9,0,11,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step297463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297464⟩, True.intro⟩, True.intro⟩, step297465⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206282 : Forces 13 101 12 [1,3,0,6,9,0,0,8,10,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step131420 : Forces 13 101 11 [1,3,0,6,9,0,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step206278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206279⟩, True.intro⟩, True.intro⟩, step206280⟩, step206281⟩, True.intro⟩, True.intro⟩, step206282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131421 : Forces 13 101 11 [1,3,0,6,9,0,0,8,0,10,5,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step72483 : Forces 13 101 10 [1,3,0,6,9,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step131416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131417⟩, True.intro⟩, True.intro⟩, step131418⟩, step131419⟩, True.intro⟩, step131420⟩, step131421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131422 : Forces 13 101 11 [1,3,0,6,0,9,0,8,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step131423 : Forces 13 101 11 [1,3,10,6,0,9,0,8,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step206283 : Forces 13 101 12 [1,3,0,6,10,9,0,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step206284 : Forces 13 101 12 [1,3,11,6,10,9,0,8,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step206285 : Forces 13 101 12 [1,3,0,6,10,9,11,8,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step206286 : Forces 13 101 12 [1,3,0,6,10,9,0,8,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step206287 : Forces 13 101 12 [1,3,0,6,10,9,0,8,0,11,5,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step131424 : Forces 13 101 11 [1,3,0,6,10,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step206283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206284⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206285⟩, True.intro⟩, step206286⟩, step206287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206288 : Forces 13 101 12 [1,3,0,6,0,9,10,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step206289 : Forces 13 101 12 [1,3,11,6,0,9,10,8,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step297467 : Forces 13 101 13 [1,3,0,6,11,9,10,8,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step297468 : Forces 13 101 13 [1,3,12,6,11,9,10,8,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step297469 : Forces 13 101 13 [1,3,0,6,11,9,10,8,12,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step297470 : Forces 13 101 13 [1,3,0,6,11,9,10,8,0,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step206290 : Forces 13 101 12 [1,3,0,6,11,9,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step297467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297468⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297469⟩, step297470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206291 : Forces 13 101 12 [1,3,0,6,0,9,10,8,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step206292 : Forces 13 101 12 [1,3,0,6,0,9,10,8,0,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step131425 : Forces 13 101 11 [1,3,0,6,0,9,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step206288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206289⟩, True.intro⟩, step206290⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206291⟩, step206292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206293 : Forces 13 101 12 [1,3,0,6,0,9,0,8,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step206294 : Forces 13 101 12 [1,3,11,6,0,9,0,8,10,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step297471 : Forces 13 101 13 [1,3,0,6,11,9,0,8,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step297472 : Forces 13 101 13 [1,3,12,6,11,9,0,8,10,0,5,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step297473 : Forces 13 101 13 [1,3,0,6,11,9,12,8,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step297474 : Forces 13 101 13 [1,3,0,6,11,9,0,8,10,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step206295 : Forces 13 101 12 [1,3,0,6,11,9,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step297471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297472⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297473⟩, True.intro⟩, True.intro⟩, step297474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297475 : Forces 13 101 13 [1,3,0,6,0,9,11,8,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step297476 : Forces 13 101 13 [1,3,12,6,0,9,11,8,10,0,5,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step297477 : Forces 13 101 13 [1,3,0,6,12,9,11,8,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step297478 : Forces 13 101 13 [1,3,0,6,0,9,11,8,10,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step206296 : Forces 13 101 12 [1,3,0,6,0,9,11,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step297475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297476⟩, True.intro⟩, step297477⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206297 : Forces 13 101 12 [1,3,0,6,0,9,0,8,10,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step131426 : Forces 13 101 11 [1,3,0,6,0,9,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step206293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206294⟩, True.intro⟩, step206295⟩, True.intro⟩, step206296⟩, True.intro⟩, True.intro⟩, step206297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206298 : Forces 13 101 12 [1,3,0,6,0,9,0,8,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step206299 : Forces 13 101 12 [1,3,11,6,0,9,0,8,0,10,5,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step206300 : Forces 13 101 12 [1,3,0,6,11,9,0,8,0,10,5,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step297479 : Forces 13 101 13 [1,3,0,6,0,9,11,8,0,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step297480 : Forces 13 101 13 [1,3,12,6,0,9,11,8,0,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step374356 : Forces 13 101 14 [1,3,0,6,12,9,11,8,0,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step374357 : Forces 13 101 14 [1,3,13,6,12,9,11,8,0,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step374358 : Forces 13 101 14 [1,3,0,6,12,9,11,8,13,10,5,2] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step297481 : Forces 13 101 13 [1,3,0,6,12,9,11,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step374356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374357⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374358⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297482 : Forces 13 101 13 [1,3,0,6,0,9,11,8,12,10,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step206301 : Forces 13 101 12 [1,3,0,6,0,9,11,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step297479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297480⟩, True.intro⟩, step297481⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297482⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297483 : Forces 13 101 13 [1,3,0,6,0,9,0,8,11,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step297484 : Forces 13 101 13 [1,3,12,6,0,9,0,8,11,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step297485 : Forces 13 101 13 [1,3,0,6,12,9,0,8,11,10,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step297486 : Forces 13 101 13 [1,3,0,6,0,9,12,8,11,10,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step206302 : Forces 13 101 12 [1,3,0,6,0,9,0,8,11,10,5,2] [] Required := by
  refine splitGap ?_ step297483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297484⟩, True.intro⟩, step297485⟩, True.intro⟩, step297486⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131427 : Forces 13 101 11 [1,3,0,6,0,9,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step206298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206299⟩, True.intro⟩, step206300⟩, True.intro⟩, step206301⟩, True.intro⟩, step206302⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72484 : Forces 13 101 10 [1,3,0,6,0,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step131422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131423⟩, True.intro⟩, step131424⟩, True.intro⟩, step131425⟩, True.intro⟩, step131426⟩, step131427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131428 : Forces 13 101 11 [1,3,0,6,0,0,9,8,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step131429 : Forces 13 101 11 [1,3,10,6,0,0,9,8,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step206303 : Forces 13 101 12 [1,3,0,6,10,0,9,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step206304 : Forces 13 101 12 [1,3,11,6,10,0,9,8,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step297487 : Forces 13 101 13 [1,3,0,6,10,11,9,8,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step297488 : Forces 13 101 13 [1,3,12,6,10,11,9,8,0,0,5,2] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step297489 : Forces 13 101 13 [1,3,0,6,10,11,9,8,12,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step297490 : Forces 13 101 13 [1,3,0,6,10,11,9,8,0,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step206305 : Forces 13 101 12 [1,3,0,6,10,11,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step297487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297489⟩, step297490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297491 : Forces 13 101 13 [1,3,0,6,10,0,9,8,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step297492 : Forces 13 101 13 [1,3,12,6,10,0,9,8,11,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step297493 : Forces 13 101 13 [1,3,0,6,10,12,9,8,11,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step297494 : Forces 13 101 13 [1,3,0,6,10,0,9,8,11,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step206306 : Forces 13 101 12 [1,3,0,6,10,0,9,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step297491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297492⟩, True.intro⟩, True.intro⟩, step297493⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206307 : Forces 13 101 12 [1,3,0,6,10,0,9,8,0,11,5,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step131430 : Forces 13 101 11 [1,3,0,6,10,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step206303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206304⟩, True.intro⟩, True.intro⟩, step206305⟩, True.intro⟩, True.intro⟩, step206306⟩, step206307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206308 : Forces 13 101 12 [1,3,0,6,0,10,9,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step206309 : Forces 13 101 12 [1,3,11,6,0,10,9,8,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step206310 : Forces 13 101 12 [1,3,0,6,11,10,9,8,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step206311 : Forces 13 101 12 [1,3,0,6,0,10,9,8,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step297495 : Forces 13 101 13 [1,3,0,6,0,10,9,8,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step297496 : Forces 13 101 13 [1,3,12,6,0,10,9,8,0,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step297497 : Forces 13 101 13 [1,3,0,6,12,10,9,8,0,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step374359 : Forces 13 101 14 [1,3,0,6,0,10,9,8,12,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step374360 : Forces 13 101 14 [1,3,13,6,0,10,9,8,12,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step374361 : Forces 13 101 14 [1,3,0,6,13,10,9,8,12,11,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step297498 : Forces 13 101 13 [1,3,0,6,0,10,9,8,12,11,5,2] [] Required := by
  refine splitGap ?_ step374359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374360⟩, True.intro⟩, step374361⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206312 : Forces 13 101 12 [1,3,0,6,0,10,9,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step297495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297496⟩, True.intro⟩, step297497⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297498⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131431 : Forces 13 101 11 [1,3,0,6,0,10,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step206308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206309⟩, True.intro⟩, step206310⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206311⟩, step206312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206313 : Forces 13 101 12 [1,3,0,6,0,0,9,8,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step206314 : Forces 13 101 12 [1,3,11,6,0,0,9,8,10,0,5,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step206315 : Forces 13 101 12 [1,3,0,6,11,0,9,8,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step297499 : Forces 13 101 13 [1,3,0,6,0,11,9,8,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step297500 : Forces 13 101 13 [1,3,12,6,0,11,9,8,10,0,5,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step297501 : Forces 13 101 13 [1,3,0,6,12,11,9,8,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step297502 : Forces 13 101 13 [1,3,0,6,0,11,9,8,10,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step206316 : Forces 13 101 12 [1,3,0,6,0,11,9,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step297499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297500⟩, True.intro⟩, step297501⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206317 : Forces 13 101 12 [1,3,0,6,0,0,9,8,10,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step131432 : Forces 13 101 11 [1,3,0,6,0,0,9,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step206313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206314⟩, True.intro⟩, step206315⟩, step206316⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131433 : Forces 13 101 11 [1,3,0,6,0,0,9,8,0,10,5,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step72485 : Forces 13 101 10 [1,3,0,6,0,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step131428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131429⟩, True.intro⟩, step131430⟩, step131431⟩, True.intro⟩, True.intro⟩, step131432⟩, step131433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131434 : Forces 13 101 11 [1,3,0,6,0,0,0,8,9,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step131435 : Forces 13 101 11 [1,3,10,6,0,0,0,8,9,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step206318 : Forces 13 101 12 [1,3,0,6,10,0,0,8,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step206319 : Forces 13 101 12 [1,3,11,6,10,0,0,8,9,0,5,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step297503 : Forces 13 101 13 [1,3,0,6,10,11,0,8,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step297504 : Forces 13 101 13 [1,3,12,6,10,11,0,8,9,0,5,2] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step374362 : Forces 13 101 14 [1,3,0,6,10,11,12,8,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374363 : Forces 13 101 14 [1,3,13,6,10,11,12,8,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step374364 : Forces 13 101 14 [1,3,0,6,10,11,12,8,9,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step297505 : Forces 13 101 13 [1,3,0,6,10,11,12,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step374362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374363⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297506 : Forces 13 101 13 [1,3,0,6,10,11,0,8,9,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step206320 : Forces 13 101 12 [1,3,0,6,10,11,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step297503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297504⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297505⟩, True.intro⟩, True.intro⟩, step297506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297507 : Forces 13 101 13 [1,3,0,6,10,0,11,8,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step297508 : Forces 13 101 13 [1,3,12,6,10,0,11,8,9,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step297509 : Forces 13 101 13 [1,3,0,6,10,12,11,8,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step297510 : Forces 13 101 13 [1,3,0,6,10,0,11,8,9,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step206321 : Forces 13 101 12 [1,3,0,6,10,0,11,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step297507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297508⟩, True.intro⟩, True.intro⟩, step297509⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206322 : Forces 13 101 12 [1,3,0,6,10,0,0,8,9,11,5,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step131436 : Forces 13 101 11 [1,3,0,6,10,0,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step206318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206319⟩, True.intro⟩, True.intro⟩, step206320⟩, step206321⟩, True.intro⟩, True.intro⟩, step206322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206323 : Forces 13 101 12 [1,3,0,6,0,10,0,8,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step206324 : Forces 13 101 12 [1,3,11,6,0,10,0,8,9,0,5,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step206325 : Forces 13 101 12 [1,3,0,6,11,10,0,8,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step297511 : Forces 13 101 13 [1,3,0,6,0,10,11,8,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step297512 : Forces 13 101 13 [1,3,12,6,0,10,11,8,9,0,5,2] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step297513 : Forces 13 101 13 [1,3,0,6,12,10,11,8,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step297514 : Forces 13 101 13 [1,3,0,6,0,10,11,8,9,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step206326 : Forces 13 101 12 [1,3,0,6,0,10,11,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step297511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297512⟩, True.intro⟩, step297513⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297515 : Forces 13 101 13 [1,3,0,6,0,10,0,8,9,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step297516 : Forces 13 101 13 [1,3,12,6,0,10,0,8,9,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step297517 : Forces 13 101 13 [1,3,0,6,12,10,0,8,9,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step297518 : Forces 13 101 13 [1,3,0,6,0,10,12,8,9,11,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step206327 : Forces 13 101 12 [1,3,0,6,0,10,0,8,9,11,5,2] [] Required := by
  refine splitGap ?_ step297515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297516⟩, True.intro⟩, step297517⟩, True.intro⟩, step297518⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131437 : Forces 13 101 11 [1,3,0,6,0,10,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step206323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206324⟩, True.intro⟩, step206325⟩, True.intro⟩, step206326⟩, True.intro⟩, True.intro⟩, step206327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206328 : Forces 13 101 12 [1,3,0,6,0,0,10,8,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step206329 : Forces 13 101 12 [1,3,11,6,0,0,10,8,9,0,5,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step206330 : Forces 13 101 12 [1,3,0,6,11,0,10,8,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step297519 : Forces 13 101 13 [1,3,0,6,0,11,10,8,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step297520 : Forces 13 101 13 [1,3,12,6,0,11,10,8,9,0,5,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step297521 : Forces 13 101 13 [1,3,0,6,12,11,10,8,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step297522 : Forces 13 101 13 [1,3,0,6,0,11,10,8,9,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step206331 : Forces 13 101 12 [1,3,0,6,0,11,10,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step297519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297520⟩, True.intro⟩, step297521⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206332 : Forces 13 101 12 [1,3,0,6,0,0,10,8,9,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step131438 : Forces 13 101 11 [1,3,0,6,0,0,10,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step206328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206329⟩, True.intro⟩, step206330⟩, step206331⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131439 : Forces 13 101 11 [1,3,0,6,0,0,0,8,9,10,5,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step72486 : Forces 13 101 10 [1,3,0,6,0,0,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step131434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131435⟩, True.intro⟩, step131436⟩, step131437⟩, step131438⟩, True.intro⟩, True.intro⟩, step131439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131440 : Forces 13 101 11 [1,3,0,6,0,0,0,8,0,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step131441 : Forces 13 101 11 [1,3,10,6,0,0,0,8,0,9,5,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step131442 : Forces 13 101 11 [1,3,0,6,10,0,0,8,0,9,5,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step206333 : Forces 13 101 12 [1,3,0,6,0,10,0,8,0,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step206334 : Forces 13 101 12 [1,3,11,6,0,10,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step297523 : Forces 13 101 13 [1,3,0,6,11,10,0,8,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step297524 : Forces 13 101 13 [1,3,12,6,11,10,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step374365 : Forces 13 101 14 [1,3,0,6,11,10,12,8,0,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step374366 : Forces 13 101 14 [1,3,13,6,11,10,12,8,0,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step374367 : Forces 13 101 14 [1,3,0,6,11,10,12,8,13,9,5,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step297525 : Forces 13 101 13 [1,3,0,6,11,10,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step374365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374366⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374367⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297526 : Forces 13 101 13 [1,3,0,6,11,10,0,8,12,9,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step206335 : Forces 13 101 12 [1,3,0,6,11,10,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step297523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297524⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297525⟩, True.intro⟩, step297526⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297527 : Forces 13 101 13 [1,3,0,6,0,10,11,8,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step297528 : Forces 13 101 13 [1,3,12,6,0,10,11,8,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step374368 : Forces 13 101 14 [1,3,0,6,12,10,11,8,0,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step374369 : Forces 13 101 14 [1,3,13,6,12,10,11,8,0,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step374370 : Forces 13 101 14 [1,3,0,6,12,10,11,8,13,9,5,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step297529 : Forces 13 101 13 [1,3,0,6,12,10,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step374368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374369⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374370⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297530 : Forces 13 101 13 [1,3,0,6,0,10,11,8,12,9,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step206336 : Forces 13 101 12 [1,3,0,6,0,10,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step297527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297528⟩, True.intro⟩, step297529⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297530⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297531 : Forces 13 101 13 [1,3,0,6,0,10,0,8,11,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step297532 : Forces 13 101 13 [1,3,12,6,0,10,0,8,11,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step297533 : Forces 13 101 13 [1,3,0,6,12,10,0,8,11,9,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step297534 : Forces 13 101 13 [1,3,0,6,0,10,12,8,11,9,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step206337 : Forces 13 101 12 [1,3,0,6,0,10,0,8,11,9,5,2] [] Required := by
  refine splitGap ?_ step297531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297532⟩, True.intro⟩, step297533⟩, True.intro⟩, step297534⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131443 : Forces 13 101 11 [1,3,0,6,0,10,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step206333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206334⟩, True.intro⟩, step206335⟩, True.intro⟩, step206336⟩, True.intro⟩, step206337⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206338 : Forces 13 101 12 [1,3,0,6,0,0,10,8,0,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step206339 : Forces 13 101 12 [1,3,11,6,0,0,10,8,0,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step297535 : Forces 13 101 13 [1,3,0,6,11,0,10,8,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step297536 : Forces 13 101 13 [1,3,12,6,11,0,10,8,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step374371 : Forces 13 101 14 [1,3,0,6,11,12,10,8,0,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step374372 : Forces 13 101 14 [1,3,13,6,11,12,10,8,0,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step374373 : Forces 13 101 14 [1,3,0,6,11,12,10,8,13,9,5,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step297537 : Forces 13 101 13 [1,3,0,6,11,12,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step374371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374372⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374373⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374374 : Forces 13 101 14 [1,3,0,6,11,0,10,8,12,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step374375 : Forces 13 101 14 [1,3,13,6,11,0,10,8,12,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step374376 : Forces 13 101 14 [1,3,0,6,11,13,10,8,12,9,5,2] [] Required := by
  refine collision 4 7 7 11 34 ?_
  decide +kernel

theorem step297538 : Forces 13 101 13 [1,3,0,6,11,0,10,8,12,9,5,2] [] Required := by
  refine splitGap ?_ step374374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374375⟩, True.intro⟩, True.intro⟩, step374376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206340 : Forces 13 101 12 [1,3,0,6,11,0,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step297535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297536⟩, True.intro⟩, True.intro⟩, step297537⟩, True.intro⟩, True.intro⟩, step297538⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297539 : Forces 13 101 13 [1,3,0,6,0,11,10,8,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step297540 : Forces 13 101 13 [1,3,12,6,0,11,10,8,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step297541 : Forces 13 101 13 [1,3,0,6,12,11,10,8,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step297542 : Forces 13 101 13 [1,3,0,6,0,11,10,8,12,9,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step206341 : Forces 13 101 12 [1,3,0,6,0,11,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step297539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297540⟩, True.intro⟩, step297541⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297542⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297543 : Forces 13 101 13 [1,3,0,6,0,0,10,8,11,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step297544 : Forces 13 101 13 [1,3,12,6,0,0,10,8,11,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step297545 : Forces 13 101 13 [1,3,0,6,12,0,10,8,11,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step374377 : Forces 13 101 14 [1,3,0,6,0,12,10,8,11,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step374378 : Forces 13 101 14 [1,3,13,6,0,12,10,8,11,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step374379 : Forces 13 101 14 [1,3,0,6,13,12,10,8,11,9,5,2] [] Required := by
  refine collision 4 6 8 11 25 ?_
  decide +kernel

theorem step297546 : Forces 13 101 13 [1,3,0,6,0,12,10,8,11,9,5,2] [] Required := by
  refine splitGap ?_ step374377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374378⟩, True.intro⟩, step374379⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206342 : Forces 13 101 12 [1,3,0,6,0,0,10,8,11,9,5,2] [] Required := by
  refine splitGap ?_ step297543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297544⟩, True.intro⟩, step297545⟩, step297546⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131444 : Forces 13 101 11 [1,3,0,6,0,0,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step206338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206339⟩, True.intro⟩, step206340⟩, step206341⟩, True.intro⟩, True.intro⟩, step206342⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206343 : Forces 13 101 12 [1,3,0,6,0,0,0,8,10,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step206344 : Forces 13 101 12 [1,3,11,6,0,0,0,8,10,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step297547 : Forces 13 101 13 [1,3,0,6,11,0,0,8,10,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step297548 : Forces 13 101 13 [1,3,12,6,11,0,0,8,10,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step374380 : Forces 13 101 14 [1,3,0,6,11,12,0,8,10,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step374381 : Forces 13 101 14 [1,3,13,6,11,12,0,8,10,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step437600 : Forces 13 101 16 [1,3,0,6,11,12,13,8,10,9,5,2] [15] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step437601 : Forces 13 101 16 [1,3,15,6,11,12,13,8,10,9,5,2] [] Required := by
  refine collision 1 4 8 11 24 ?_
  decide +kernel

theorem step416723 : Forces 13 101 15 [1,3,0,6,11,12,13,8,10,9,5,2] [] Required := by
  refine splitGap ?_ step437600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437601⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374382 : Forces 13 101 14 [1,3,0,6,11,12,13,8,10,9,5,2] [] Required := by
  refine advance 9 11 ?_ step416723
  decide +kernel

theorem step297549 : Forces 13 101 13 [1,3,0,6,11,12,0,8,10,9,5,2] [] Required := by
  refine splitGap ?_ step374380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374381⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374382⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374383 : Forces 13 101 14 [1,3,0,6,11,0,12,8,10,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step374384 : Forces 13 101 14 [1,3,13,6,11,0,12,8,10,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step374385 : Forces 13 101 14 [1,3,0,6,11,13,12,8,10,9,5,2] [] Required := by
  refine collision 4 6 8 11 24 ?_
  decide +kernel

theorem step297550 : Forces 13 101 13 [1,3,0,6,11,0,12,8,10,9,5,2] [] Required := by
  refine splitGap ?_ step374383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374384⟩, True.intro⟩, True.intro⟩, step374385⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206345 : Forces 13 101 12 [1,3,0,6,11,0,0,8,10,9,5,2] [] Required := by
  refine splitGap ?_ step297547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297548⟩, True.intro⟩, True.intro⟩, step297549⟩, step297550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297551 : Forces 13 101 13 [1,3,0,6,0,11,0,8,10,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step297552 : Forces 13 101 13 [1,3,12,6,0,11,0,8,10,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step297553 : Forces 13 101 13 [1,3,0,6,12,11,0,8,10,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step374386 : Forces 13 101 14 [1,3,0,6,0,11,12,8,10,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step374387 : Forces 13 101 14 [1,3,13,6,0,11,12,8,10,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step374388 : Forces 13 101 14 [1,3,0,6,13,11,12,8,10,9,5,2] [] Required := by
  refine collision 4 6 8 11 24 ?_
  decide +kernel

theorem step297554 : Forces 13 101 13 [1,3,0,6,0,11,12,8,10,9,5,2] [] Required := by
  refine splitGap ?_ step374386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374387⟩, True.intro⟩, step374388⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206346 : Forces 13 101 12 [1,3,0,6,0,11,0,8,10,9,5,2] [] Required := by
  refine splitGap ?_ step297551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297552⟩, True.intro⟩, step297553⟩, True.intro⟩, step297554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206347 : Forces 13 101 12 [1,3,0,6,0,0,11,8,10,9,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step131445 : Forces 13 101 11 [1,3,0,6,0,0,0,8,10,9,5,2] [] Required := by
  refine splitGap ?_ step206343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206344⟩, True.intro⟩, step206345⟩, step206346⟩, step206347⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72487 : Forces 13 101 10 [1,3,0,6,0,0,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step131440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131441⟩, True.intro⟩, step131442⟩, step131443⟩, step131444⟩, True.intro⟩, step131445⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33637 : Forces 13 101 9 [1,3,0,6,0,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step72481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72482⟩, True.intro⟩, step72483⟩, step72484⟩, step72485⟩, True.intro⟩, step72486⟩, step72487⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
