import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32225 : Forces 13 101 9 [1,3,0,6,0,5,0,0,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e62239482c518828c2),(1,p 0xcb262924d320e61e314824418820c2),(1,p 0x3262944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step32226 : Forces 13 101 9 [1,3,8,6,0,5,0,0,7,0,0,2] [] Required := by
  refine priced 10003 [(417,p 0x65931492a990730f1ca40e51862883142),(208,p 0xcb252925511ce61a2948),(625,p 0xcb252924d11ce61a2948),(1458,p 0x32a94a4933c7398294a),(625,p 0xc94a5133c7398294a)] ?_
  decide +kernel

theorem step68617 : Forces 13 101 10 [1,3,0,6,8,5,0,0,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314932992730839439c82c518828c2),(1,p 0x32c98a4934c839839ca24418820c2),(1,p 0x64c5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step68618 : Forces 13 101 10 [1,3,9,6,8,5,0,0,7,0,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step68619 : Forces 13 101 10 [1,3,0,6,8,5,9,0,7,0,0,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step68620 : Forces 13 101 10 [1,3,0,6,8,5,0,9,7,0,0,2] [] Required := by
  refine priced 9997 [(625,p 0x32c98a48c520a94730939441c834618830c2),(208,p 0x32c98a48c520992730839439c834618830c2),(1250,p 0x2e5294)] ?_
  decide +kernel

theorem step125345 : Forces 13 101 11 [1,3,0,6,8,5,0,0,7,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step125346 : Forces 13 101 11 [1,3,10,6,8,5,0,0,7,9,0,2] [] Required := by
  refine collision 2 4 8 10 16 ?_
  decide +kernel

theorem step125347 : Forces 13 101 11 [1,3,0,6,8,5,10,0,7,9,0,2] [] Required := by
  refine priced 10000 [(556,p 0x19316a18b499290714830941442083c618830c2),(277,p 0xc98b50c5a4a928389418420a34518828c2),(3889,p 0x5ad6)] ?_
  decide +kernel

theorem step125348 : Forces 13 101 11 [1,3,0,6,8,5,0,10,7,9,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a18b48c5a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step125349 : Forces 13 101 11 [1,3,0,6,8,5,0,0,7,9,10,2] [] Required := by
  refine collision 3 6 9 11 19 ?_
  decide +kernel

theorem step68621 : Forces 13 101 10 [1,3,0,6,8,5,0,0,7,9,0,2] [] Required := by
  refine splitGap ?_ step125345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125346⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125347⟩, step125348⟩, True.intro⟩, True.intro⟩, step125349⟩, True.intro⟩
  decide +kernel

theorem step125350 : Forces 13 101 11 [1,3,0,6,8,5,0,0,7,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step125351 : Forces 13 101 11 [1,3,10,6,8,5,0,0,7,0,9,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step289314 : Forces 13 101 13 [1,3,0,6,8,5,10,0,7,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step289315 : Forces 13 101 13 [1,3,12,6,8,5,10,0,7,0,9,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step289316 : Forces 13 101 13 [1,3,0,6,8,5,10,12,7,0,9,2] [] Required := by
  refine collision 3 6 7 9 19 ?_
  decide +kernel

theorem step289317 : Forces 13 101 13 [1,3,0,6,8,5,10,0,7,12,9,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step199472 : Forces 13 101 12 [1,3,0,6,8,5,10,0,7,0,9,2] [] Required := by
  refine splitGap ?_ step289314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289315⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289316⟩, True.intro⟩, step289317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125352 : Forces 13 101 11 [1,3,0,6,8,5,10,0,7,0,9,2] [] Required := by
  refine advance 10 12 ?_ step199472
  decide +kernel

theorem step125353 : Forces 13 101 11 [1,3,0,6,8,5,0,10,7,0,9,2] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520a94730939441c834618830c2),(277,p 0xc98a48c520a92730839439c834618830c2),(1111,p 0x5294)] ?_
  decide +kernel

theorem step125354 : Forces 13 101 11 [1,3,0,6,8,5,0,0,7,10,9,2] [] Required := by
  refine collision 3 6 9 11 19 ?_
  decide +kernel

theorem step68622 : Forces 13 101 10 [1,3,0,6,8,5,0,0,7,0,9,2] [] Required := by
  refine splitGap ?_ step125350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125351⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125352⟩, step125353⟩, True.intro⟩, step125354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32227 : Forces 13 101 9 [1,3,0,6,8,5,0,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step68617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68618⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68619⟩, step68620⟩, True.intro⟩, step68621⟩, step68622⟩, True.intro⟩
  decide +kernel

theorem step68623 : Forces 13 101 10 [1,3,0,6,0,5,8,0,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062239482c518828c2),(1,p 0x6593149264a0e21061e314824418820c2),(1,p 0xc98a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step68624 : Forces 13 101 10 [1,3,9,6,0,5,8,0,7,0,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step125355 : Forces 13 101 11 [1,3,0,6,9,5,8,0,7,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c524c928389418420a2c518828c2),(1,p 0xcb262924c941c420c24418820c2),(1,p 0x19314a26420e1c318818c2)] ?_
  decide +kernel

theorem step125356 : Forces 13 101 11 [1,3,10,6,9,5,8,0,7,0,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step125357 : Forces 13 101 11 [1,3,0,6,9,5,8,10,7,0,0,2] [] Required := by
  refine priced 10002 [(441,p 0x1964c524629034618820c2),(147,p 0x1964c524629024418820c2),(687,p 0xcb2629224418820c2),(49,p 0xcb262921c318818c2),(147,p 0xcaa52921c318818c2)] ?_
  decide +kernel

theorem step125358 : Forces 13 101 11 [1,3,0,6,9,5,8,0,7,10,0,2] [] Required := by
  refine priced 10000 [(556,p 0x19316a18b499290714830941442083c618830c2),(277,p 0xc98b50c5a4a928389418420a34518828c2),(3889,p 0x5ad6)] ?_
  decide +kernel

theorem step199473 : Forces 13 101 12 [1,3,0,6,9,5,8,0,7,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step199474 : Forces 13 101 12 [1,3,11,6,9,5,8,0,7,0,10,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step199475 : Forces 13 101 12 [1,3,0,6,9,5,8,11,7,0,10,2] [] Required := by
  refine priced 9996 [(556,p 0x19314918a40a51c528c34618830c2),(277,p 0x64c524629034618830c2)] ?_
  decide +kernel

theorem step199476 : Forces 13 101 12 [1,3,0,6,9,5,8,0,7,11,10,2] [] Required := by
  refine collision 3 7 8 11 28 ?_
  decide +kernel

theorem step125359 : Forces 13 101 11 [1,3,0,6,9,5,8,0,7,0,10,2] [] Required := by
  refine splitGap ?_ step199473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199474⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199475⟩, True.intro⟩, step199476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68625 : Forces 13 101 10 [1,3,0,6,9,5,8,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step125355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125357⟩, True.intro⟩, step125358⟩, step125359⟩, True.intro⟩
  decide +kernel

theorem step125360 : Forces 13 101 11 [1,3,0,6,0,5,8,9,7,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0xcb2629231482239482c518828c2),(1,p 0x65931491e314824418820c2),(1,p 0x19314a1a29481c318818c2)] ?_
  decide +kernel

theorem step125361 : Forces 13 101 11 [1,3,10,6,0,5,8,9,7,0,0,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step125362 : Forces 13 101 11 [1,3,0,6,10,5,8,9,7,0,0,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step125363 : Forces 13 101 11 [1,3,0,6,0,5,8,9,7,10,0,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step199477 : Forces 13 101 12 [1,3,0,6,0,5,8,9,7,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step199478 : Forces 13 101 12 [1,3,11,6,0,5,8,9,7,0,10,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step199479 : Forces 13 101 12 [1,3,0,6,11,5,8,9,7,0,10,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step199480 : Forces 13 101 12 [1,3,0,6,0,5,8,9,7,11,10,2] [] Required := by
  refine priced 9997 [(256,p 0x2649483c618830c2),(1026,p 0x1e314824418820c2),(513,p 0x529418c6)] ?_
  decide +kernel

theorem step125364 : Forces 13 101 11 [1,3,0,6,0,5,8,9,7,0,10,2] [] Required := by
  refine splitGap ?_ step199477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199478⟩, True.intro⟩, step199479⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68626 : Forces 13 101 10 [1,3,0,6,0,5,8,9,7,0,0,2] [] Required := by
  refine splitGap ?_ step125360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125361⟩, True.intro⟩, step125362⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125363⟩, step125364⟩, True.intro⟩
  decide +kernel

theorem step68627 : Forces 13 101 10 [1,3,0,6,0,5,8,0,7,9,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step125365 : Forces 13 101 11 [1,3,0,6,0,5,8,0,7,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step125366 : Forces 13 101 11 [1,3,10,6,0,5,8,0,7,0,9,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step289318 : Forces 13 101 13 [1,3,0,6,10,5,8,0,7,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step289319 : Forces 13 101 13 [1,3,12,6,10,5,8,0,7,0,9,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step289320 : Forces 13 101 13 [1,3,0,6,10,5,8,12,7,0,9,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520528e34618830c2),(454,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step289321 : Forces 13 101 13 [1,3,0,6,10,5,8,0,7,12,9,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step199481 : Forces 13 101 12 [1,3,0,6,10,5,8,0,7,0,9,2] [] Required := by
  refine splitGap ?_ step289318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289319⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289320⟩, True.intro⟩, step289321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125367 : Forces 13 101 11 [1,3,0,6,10,5,8,0,7,0,9,2] [] Required := by
  refine advance 10 12 ?_ step199481
  decide +kernel

theorem step289322 : Forces 13 101 13 [1,3,0,6,0,5,8,10,7,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step289323 : Forces 13 101 13 [1,3,12,6,0,5,8,10,7,0,9,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step289324 : Forces 13 101 13 [1,3,0,6,12,5,8,10,7,0,9,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step289325 : Forces 13 101 13 [1,3,0,6,0,5,8,10,7,12,9,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step199482 : Forces 13 101 12 [1,3,0,6,0,5,8,10,7,0,9,2] [] Required := by
  refine splitGap ?_ step289322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289323⟩, True.intro⟩, step289324⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125368 : Forces 13 101 11 [1,3,0,6,0,5,8,10,7,0,9,2] [] Required := by
  refine advance 10 12 ?_ step199482
  decide +kernel

theorem step289326 : Forces 13 101 13 [1,3,0,6,0,5,8,0,7,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step289327 : Forces 13 101 13 [1,3,12,6,0,5,8,0,7,10,9,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step289328 : Forces 13 101 13 [1,3,0,6,12,5,8,0,7,10,9,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step289329 : Forces 13 101 13 [1,3,0,6,0,5,8,12,7,10,9,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step199483 : Forces 13 101 12 [1,3,0,6,0,5,8,0,7,10,9,2] [] Required := by
  refine splitGap ?_ step289326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289327⟩, True.intro⟩, step289328⟩, True.intro⟩, True.intro⟩, step289329⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125369 : Forces 13 101 11 [1,3,0,6,0,5,8,0,7,10,9,2] [] Required := by
  refine advance 10 12 ?_ step199483
  decide +kernel

theorem step68628 : Forces 13 101 10 [1,3,0,6,0,5,8,0,7,0,9,2] [] Required := by
  refine splitGap ?_ step125365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125366⟩, True.intro⟩, step125367⟩, True.intro⟩, True.intro⟩, step125368⟩, True.intro⟩, step125369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32228 : Forces 13 101 9 [1,3,0,6,0,5,8,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step68623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68624⟩, True.intro⟩, step68625⟩, True.intro⟩, True.intro⟩, step68626⟩, True.intro⟩, step68627⟩, step68628⟩, True.intro⟩
  decide +kernel

theorem step68629 : Forces 13 101 10 [1,3,0,6,0,5,0,8,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step68630 : Forces 13 101 10 [1,3,9,6,0,5,0,8,7,0,0,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step68631 : Forces 13 101 10 [1,3,0,6,9,5,0,8,7,0,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step125370 : Forces 13 101 11 [1,3,0,6,0,5,9,8,7,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0xcb2629231482239482c518828c2),(1,p 0x65931491e314824418820c2),(1,p 0x19314a1a29481c318818c2)] ?_
  decide +kernel

theorem step125371 : Forces 13 101 11 [1,3,10,6,0,5,9,8,7,0,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step125372 : Forces 13 101 11 [1,3,0,6,10,5,9,8,7,0,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step125373 : Forces 13 101 11 [1,3,0,6,0,5,9,8,7,10,0,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step199484 : Forces 13 101 12 [1,3,0,6,0,5,9,8,7,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step199485 : Forces 13 101 12 [1,3,11,6,0,5,9,8,7,0,10,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step199486 : Forces 13 101 12 [1,3,0,6,11,5,9,8,7,0,10,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step199487 : Forces 13 101 12 [1,3,0,6,0,5,9,8,7,11,10,2] [] Required := by
  refine priced 9997 [(256,p 0x2649483c618830c2),(1026,p 0x1e314824418820c2),(513,p 0x529418c6)] ?_
  decide +kernel

theorem step125374 : Forces 13 101 11 [1,3,0,6,0,5,9,8,7,0,10,2] [] Required := by
  refine splitGap ?_ step199484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199485⟩, True.intro⟩, step199486⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68632 : Forces 13 101 10 [1,3,0,6,0,5,9,8,7,0,0,2] [] Required := by
  refine splitGap ?_ step125370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125371⟩, True.intro⟩, step125372⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125373⟩, step125374⟩, True.intro⟩
  decide +kernel

theorem step125375 : Forces 13 101 11 [1,3,0,6,0,5,0,8,7,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step125376 : Forces 13 101 11 [1,3,10,6,0,5,0,8,7,9,0,2] [] Required := by
  refine collision 2 4 8 10 16 ?_
  decide +kernel

theorem step125377 : Forces 13 101 11 [1,3,0,6,10,5,0,8,7,9,0,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step125378 : Forces 13 101 11 [1,3,0,6,0,5,10,8,7,9,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step199488 : Forces 13 101 12 [1,3,0,6,0,5,0,8,7,9,10,2] [11] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step199489 : Forces 13 101 12 [1,3,11,6,0,5,0,8,7,9,10,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step199490 : Forces 13 101 12 [1,3,0,6,11,5,0,8,7,9,10,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step199491 : Forces 13 101 12 [1,3,0,6,0,5,11,8,7,9,10,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step125379 : Forces 13 101 11 [1,3,0,6,0,5,0,8,7,9,10,2] [] Required := by
  refine splitGap ?_ step199488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199489⟩, True.intro⟩, step199490⟩, True.intro⟩, step199491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68633 : Forces 13 101 10 [1,3,0,6,0,5,0,8,7,9,0,2] [] Required := by
  refine splitGap ?_ step125375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125376⟩, True.intro⟩, step125377⟩, True.intro⟩, step125378⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125379⟩, True.intro⟩
  decide +kernel

theorem step125380 : Forces 13 101 11 [1,3,0,6,0,5,0,8,7,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step125381 : Forces 13 101 11 [1,3,10,6,0,5,0,8,7,0,9,2] [] Required := by
  refine priced 10000 [(370,p 0xc98a48c520992730f18a40c51862883142),(741,p 0x19294914a41320e61a3148),(741,p 0xc94a49320e61a3148)] ?_
  decide +kernel

theorem step125382 : Forces 13 101 11 [1,3,0,6,10,5,0,8,7,0,9,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step125383 : Forces 13 101 11 [1,3,0,6,0,5,10,8,7,0,9,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step289330 : Forces 13 101 13 [1,3,0,6,0,5,0,8,7,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step289331 : Forces 13 101 13 [1,3,12,6,0,5,0,8,7,10,9,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step289332 : Forces 13 101 13 [1,3,0,6,12,5,0,8,7,10,9,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step289333 : Forces 13 101 13 [1,3,0,6,0,5,12,8,7,10,9,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step199492 : Forces 13 101 12 [1,3,0,6,0,5,0,8,7,10,9,2] [] Required := by
  refine splitGap ?_ step289330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289331⟩, True.intro⟩, step289332⟩, True.intro⟩, step289333⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125384 : Forces 13 101 11 [1,3,0,6,0,5,0,8,7,10,9,2] [] Required := by
  refine advance 10 12 ?_ step199492
  decide +kernel

theorem step68634 : Forces 13 101 10 [1,3,0,6,0,5,0,8,7,0,9,2] [] Required := by
  refine splitGap ?_ step125380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125381⟩, True.intro⟩, step125382⟩, True.intro⟩, step125383⟩, True.intro⟩, True.intro⟩, step125384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32229 : Forces 13 101 9 [1,3,0,6,0,5,0,8,7,0,0,2] [] Required := by
  refine splitGap ?_ step68629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68630⟩, True.intro⟩, step68631⟩, True.intro⟩, step68632⟩, True.intro⟩, True.intro⟩, step68633⟩, step68634⟩, True.intro⟩
  decide +kernel

theorem step68635 : Forces 13 101 10 [1,3,0,6,0,5,0,0,7,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62239482c518828c2),(1,p 0x64c5a862d24d320e61e314824418820c2),(1,p 0x3262d44d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step68636 : Forces 13 101 10 [1,3,9,6,0,5,0,0,7,8,0,2] [] Required := by
  refine collision 2 4 8 10 15 ?_
  decide +kernel

theorem step68637 : Forces 13 101 10 [1,3,0,6,9,5,0,0,7,8,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step68638 : Forces 13 101 10 [1,3,0,6,0,5,9,0,7,8,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step125385 : Forces 13 101 11 [1,3,0,6,0,5,0,9,7,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step125386 : Forces 13 101 11 [1,3,10,6,0,5,0,9,7,8,0,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step125387 : Forces 13 101 11 [1,3,0,6,10,5,0,9,7,8,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step125388 : Forces 13 101 11 [1,3,0,6,0,5,10,9,7,8,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step199493 : Forces 13 101 12 [1,3,0,6,0,5,0,9,7,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step199494 : Forces 13 101 12 [1,3,11,6,0,5,0,9,7,8,10,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step199495 : Forces 13 101 12 [1,3,0,6,11,5,0,9,7,8,10,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step199496 : Forces 13 101 12 [1,3,0,6,0,5,11,9,7,8,10,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step125389 : Forces 13 101 11 [1,3,0,6,0,5,0,9,7,8,10,2] [] Required := by
  refine splitGap ?_ step199493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199494⟩, True.intro⟩, step199495⟩, True.intro⟩, step199496⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68639 : Forces 13 101 10 [1,3,0,6,0,5,0,9,7,8,0,2] [] Required := by
  refine splitGap ?_ step125385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125386⟩, True.intro⟩, step125387⟩, True.intro⟩, step125388⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125389⟩, True.intro⟩
  decide +kernel

theorem step125390 : Forces 13 101 11 [1,3,0,6,0,5,0,0,7,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step125391 : Forces 13 101 11 [1,3,10,6,0,5,0,0,7,8,9,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step125392 : Forces 13 101 11 [1,3,0,6,10,5,0,0,7,8,9,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step125393 : Forces 13 101 11 [1,3,0,6,0,5,10,0,7,8,9,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step125394 : Forces 13 101 11 [1,3,0,6,0,5,0,10,7,8,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step68640 : Forces 13 101 10 [1,3,0,6,0,5,0,0,7,8,9,2] [] Required := by
  refine splitGap ?_ step125390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125391⟩, True.intro⟩, step125392⟩, True.intro⟩, step125393⟩, step125394⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32230 : Forces 13 101 9 [1,3,0,6,0,5,0,0,7,8,0,2] [] Required := by
  refine splitGap ?_ step68635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68636⟩, True.intro⟩, step68637⟩, True.intro⟩, step68638⟩, step68639⟩, True.intro⟩, True.intro⟩, step68640⟩, True.intro⟩
  decide +kernel

theorem step68641 : Forces 13 101 10 [1,3,0,6,0,5,0,0,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step68642 : Forces 13 101 10 [1,3,9,6,0,5,0,0,7,0,8,2] [] Required := by
  refine priced 3 [(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step199497 : Forces 13 101 12 [1,3,0,6,9,5,0,0,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step199498 : Forces 13 101 12 [1,3,11,6,9,5,0,0,7,0,8,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step289334 : Forces 13 101 13 [1,3,0,6,9,5,11,0,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step289335 : Forces 13 101 13 [1,3,12,6,9,5,11,0,7,0,8,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step368939 : Forces 13 101 14 [1,3,0,6,9,5,11,12,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step368940 : Forces 13 101 14 [1,3,13,6,9,5,11,12,7,0,8,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step368941 : Forces 13 101 14 [1,3,0,6,9,5,11,12,7,13,8,2] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step289336 : Forces 13 101 13 [1,3,0,6,9,5,11,12,7,0,8,2] [] Required := by
  refine splitGap ?_ step368939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368940⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289337 : Forces 13 101 13 [1,3,0,6,9,5,11,0,7,12,8,2] [] Required := by
  refine collision 3 6 9 11 20 ?_
  decide +kernel

theorem step199499 : Forces 13 101 12 [1,3,0,6,9,5,11,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step289334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289335⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289336⟩, True.intro⟩, step289337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289338 : Forces 13 101 13 [1,3,0,6,9,5,0,11,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step289339 : Forces 13 101 13 [1,3,12,6,9,5,0,11,7,0,8,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step289340 : Forces 13 101 13 [1,3,0,6,9,5,12,11,7,0,8,2] [] Required := by
  refine priced 12 [(1,p 0x19314918a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step289341 : Forces 13 101 13 [1,3,0,6,9,5,0,11,7,12,8,2] [] Required := by
  refine collision 3 6 9 11 20 ?_
  decide +kernel

theorem step199500 : Forces 13 101 12 [1,3,0,6,9,5,0,11,7,0,8,2] [] Required := by
  refine splitGap ?_ step289338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289339⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289340⟩, True.intro⟩, True.intro⟩, step289341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289342 : Forces 13 101 13 [1,3,0,6,9,5,0,0,7,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step289343 : Forces 13 101 13 [1,3,12,6,9,5,0,0,7,11,8,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step289344 : Forces 13 101 13 [1,3,0,6,9,5,12,0,7,11,8,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step289345 : Forces 13 101 13 [1,3,0,6,9,5,0,12,7,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step199501 : Forces 13 101 12 [1,3,0,6,9,5,0,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step289342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289343⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289344⟩, step289345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125395 : Forces 13 101 11 [1,3,0,6,9,5,0,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step199497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199498⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199499⟩, step199500⟩, True.intro⟩, step199501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68643 : Forces 13 101 10 [1,3,0,6,9,5,0,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step125395
  decide +kernel

theorem step199502 : Forces 13 101 12 [1,3,0,6,0,5,9,0,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step199503 : Forces 13 101 12 [1,3,11,6,0,5,9,0,7,0,8,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step289346 : Forces 13 101 13 [1,3,0,6,11,5,9,0,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step289347 : Forces 13 101 13 [1,3,12,6,11,5,9,0,7,0,8,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step368942 : Forces 13 101 14 [1,3,0,6,11,5,9,12,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step368943 : Forces 13 101 14 [1,3,13,6,11,5,9,12,7,0,8,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step368944 : Forces 13 101 14 [1,3,0,6,11,5,9,12,7,13,8,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step289348 : Forces 13 101 13 [1,3,0,6,11,5,9,12,7,0,8,2] [] Required := by
  refine splitGap ?_ step368942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368943⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289349 : Forces 13 101 13 [1,3,0,6,11,5,9,0,7,12,8,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step199504 : Forces 13 101 12 [1,3,0,6,11,5,9,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step289346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289347⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289348⟩, True.intro⟩, step289349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289350 : Forces 13 101 13 [1,3,0,6,0,5,9,11,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step289351 : Forces 13 101 13 [1,3,12,6,0,5,9,11,7,0,8,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step289352 : Forces 13 101 13 [1,3,0,6,12,5,9,11,7,0,8,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step289353 : Forces 13 101 13 [1,3,0,6,0,5,9,11,7,12,8,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step199505 : Forces 13 101 12 [1,3,0,6,0,5,9,11,7,0,8,2] [] Required := by
  refine splitGap ?_ step289350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289351⟩, True.intro⟩, step289352⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289354 : Forces 13 101 13 [1,3,0,6,0,5,9,0,7,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step289355 : Forces 13 101 13 [1,3,12,6,0,5,9,0,7,11,8,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step289356 : Forces 13 101 13 [1,3,0,6,12,5,9,0,7,11,8,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step289357 : Forces 13 101 13 [1,3,0,6,0,5,9,12,7,11,8,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step199506 : Forces 13 101 12 [1,3,0,6,0,5,9,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step289354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289355⟩, True.intro⟩, step289356⟩, True.intro⟩, True.intro⟩, step289357⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125396 : Forces 13 101 11 [1,3,0,6,0,5,9,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step199502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199503⟩, True.intro⟩, step199504⟩, True.intro⟩, True.intro⟩, step199505⟩, True.intro⟩, step199506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68644 : Forces 13 101 10 [1,3,0,6,0,5,9,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step125396
  decide +kernel

theorem step199507 : Forces 13 101 12 [1,3,0,6,0,5,0,9,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step289358 : Forces 13 101 13 [1,3,11,6,0,5,0,9,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step289359 : Forces 13 101 13 [1,3,11,6,12,5,0,9,7,0,8,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step289360 : Forces 13 101 13 [1,3,11,6,0,5,12,9,7,0,8,2] [] Required := by
  refine collision 0 4 6 8 21 ?_
  decide +kernel

theorem step289361 : Forces 13 101 13 [1,3,11,6,0,5,0,9,7,12,8,2] [] Required := by
  refine collision 1 4 9 11 20 ?_
  decide +kernel

theorem step199508 : Forces 13 101 12 [1,3,11,6,0,5,0,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step289358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289359⟩, True.intro⟩, step289360⟩, True.intro⟩, True.intro⟩, step289361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199509 : Forces 13 101 12 [1,3,0,6,11,5,0,9,7,0,8,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step199510 : Forces 13 101 12 [1,3,0,6,0,5,11,9,7,0,8,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step289362 : Forces 13 101 13 [1,3,0,6,0,5,0,9,7,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step289363 : Forces 13 101 13 [1,3,12,6,0,5,0,9,7,11,8,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step289364 : Forces 13 101 13 [1,3,0,6,12,5,0,9,7,11,8,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step289365 : Forces 13 101 13 [1,3,0,6,0,5,12,9,7,11,8,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step199511 : Forces 13 101 12 [1,3,0,6,0,5,0,9,7,11,8,2] [] Required := by
  refine splitGap ?_ step289362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289363⟩, True.intro⟩, step289364⟩, True.intro⟩, step289365⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125397 : Forces 13 101 11 [1,3,0,6,0,5,0,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step199507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199508⟩, True.intro⟩, step199509⟩, True.intro⟩, step199510⟩, True.intro⟩, True.intro⟩, step199511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68645 : Forces 13 101 10 [1,3,0,6,0,5,0,9,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step125397
  decide +kernel

theorem step199512 : Forces 13 101 12 [1,3,0,6,0,5,0,0,7,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step199513 : Forces 13 101 12 [1,3,11,6,0,5,0,0,7,9,8,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step199514 : Forces 13 101 12 [1,3,0,6,11,5,0,0,7,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step199515 : Forces 13 101 12 [1,3,0,6,0,5,11,0,7,9,8,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step289366 : Forces 13 101 13 [1,3,0,6,0,5,0,11,7,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step289367 : Forces 13 101 13 [1,3,12,6,0,5,0,11,7,9,8,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step289368 : Forces 13 101 13 [1,3,0,6,12,5,0,11,7,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step289369 : Forces 13 101 13 [1,3,0,6,0,5,12,11,7,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step199516 : Forces 13 101 12 [1,3,0,6,0,5,0,11,7,9,8,2] [] Required := by
  refine splitGap ?_ step289366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289367⟩, True.intro⟩, step289368⟩, True.intro⟩, step289369⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125398 : Forces 13 101 11 [1,3,0,6,0,5,0,0,7,9,8,2] [] Required := by
  refine splitGap ?_ step199512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199513⟩, True.intro⟩, step199514⟩, True.intro⟩, step199515⟩, step199516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68646 : Forces 13 101 10 [1,3,0,6,0,5,0,0,7,9,8,2] [] Required := by
  refine advance 10 12 ?_ step125398
  decide +kernel

theorem step32231 : Forces 13 101 9 [1,3,0,6,0,5,0,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step68641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68642⟩, True.intro⟩, step68643⟩, True.intro⟩, step68644⟩, step68645⟩, True.intro⟩, step68646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14456 : Forces 13 101 8 [1,3,0,6,0,5,0,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step32225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32226⟩, True.intro⟩, step32227⟩, True.intro⟩, step32228⟩, step32229⟩, True.intro⟩, step32230⟩, step32231⟩, True.intro⟩
  decide +kernel

end Pure13L101
