import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46326 : Forces 13 101 9 [3,1,0,0,0,5,0,6,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step46327 : Forces 13 101 9 [3,1,8,0,0,5,0,6,0,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step159413 : Forces 13 101 11 [3,1,0,8,0,5,0,6,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step159414 : Forces 13 101 11 [3,1,10,8,0,5,0,6,0,0,7,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step243362 : Forces 13 101 12 [3,1,0,8,10,5,0,6,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step243363 : Forces 13 101 12 [3,1,11,8,10,5,0,6,0,0,7,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step339239 : Forces 13 101 13 [3,1,0,8,10,5,11,6,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step339240 : Forces 13 101 13 [3,1,12,8,10,5,11,6,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step339241 : Forces 13 101 13 [3,1,0,8,10,5,11,6,12,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step398615 : Forces 13 101 14 [3,1,0,8,10,5,11,6,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step398616 : Forces 13 101 14 [3,1,13,8,10,5,11,6,0,12,7,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step398617 : Forces 13 101 14 [3,1,0,8,10,5,11,6,13,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step339242 : Forces 13 101 13 [3,1,0,8,10,5,11,6,0,12,7,2] [] Required := by
  refine splitGap ?_ step398615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398617⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243364 : Forces 13 101 12 [3,1,0,8,10,5,11,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step339239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339240⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339241⟩, step339242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339243 : Forces 13 101 13 [3,1,0,8,10,5,0,6,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step339244 : Forces 13 101 13 [3,1,12,8,10,5,0,6,11,0,7,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step339245 : Forces 13 101 13 [3,1,0,8,10,5,12,6,11,0,7,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step339246 : Forces 13 101 13 [3,1,0,8,10,5,0,6,11,12,7,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step243365 : Forces 13 101 12 [3,1,0,8,10,5,0,6,11,0,7,2] [] Required := by
  refine splitGap ?_ step339243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339244⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339245⟩, True.intro⟩, True.intro⟩, step339246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243366 : Forces 13 101 12 [3,1,0,8,10,5,0,6,0,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step159415 : Forces 13 101 11 [3,1,0,8,10,5,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step243362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243363⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243364⟩, True.intro⟩, step243365⟩, step243366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243367 : Forces 13 101 12 [3,1,0,8,0,5,10,6,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step243368 : Forces 13 101 12 [3,1,11,8,0,5,10,6,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step243369 : Forces 13 101 12 [3,1,0,8,11,5,10,6,0,0,7,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step339247 : Forces 13 101 13 [3,1,0,8,0,5,10,6,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step339248 : Forces 13 101 13 [3,1,12,8,0,5,10,6,11,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step339249 : Forces 13 101 13 [3,1,0,8,12,5,10,6,11,0,7,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step339250 : Forces 13 101 13 [3,1,0,8,0,5,10,6,11,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step243370 : Forces 13 101 12 [3,1,0,8,0,5,10,6,11,0,7,2] [] Required := by
  refine splitGap ?_ step339247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339248⟩, True.intro⟩, step339249⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339251 : Forces 13 101 13 [3,1,0,8,0,5,10,6,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step339252 : Forces 13 101 13 [3,1,12,8,0,5,10,6,0,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step339253 : Forces 13 101 13 [3,1,0,8,12,5,10,6,0,11,7,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step339254 : Forces 13 101 13 [3,1,0,8,0,5,10,6,12,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step243371 : Forces 13 101 12 [3,1,0,8,0,5,10,6,0,11,7,2] [] Required := by
  refine splitGap ?_ step339251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339252⟩, True.intro⟩, step339253⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339254⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159416 : Forces 13 101 11 [3,1,0,8,0,5,10,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step243367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243368⟩, True.intro⟩, step243369⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243370⟩, step243371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243372 : Forces 13 101 12 [3,1,0,8,0,5,0,6,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step243373 : Forces 13 101 12 [3,1,11,8,0,5,0,6,10,0,7,2] [] Required := by
  refine priced 10004 [(455,p 0xc98a48c520a9273111ca40c51862883142),(1363,p 0xc94a49120e61a2948)] ?_
  decide +kernel

theorem step243374 : Forces 13 101 12 [3,1,0,8,11,5,0,6,10,0,7,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step243375 : Forces 13 101 12 [3,1,0,8,0,5,11,6,10,0,7,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step339255 : Forces 13 101 13 [3,1,0,8,0,5,0,6,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step339256 : Forces 13 101 13 [3,1,12,8,0,5,0,6,10,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step339257 : Forces 13 101 13 [3,1,0,8,12,5,0,6,10,11,7,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step339258 : Forces 13 101 13 [3,1,0,8,0,5,12,6,10,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step243376 : Forces 13 101 12 [3,1,0,8,0,5,0,6,10,11,7,2] [] Required := by
  refine splitGap ?_ step339255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339256⟩, True.intro⟩, step339257⟩, True.intro⟩, step339258⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159417 : Forces 13 101 11 [3,1,0,8,0,5,0,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step243372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243373⟩, True.intro⟩, step243374⟩, True.intro⟩, step243375⟩, True.intro⟩, True.intro⟩, step243376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243377 : Forces 13 101 12 [3,1,0,8,0,5,0,6,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step243378 : Forces 13 101 12 [3,1,11,8,0,5,0,6,0,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step243379 : Forces 13 101 12 [3,1,0,8,11,5,0,6,0,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step243380 : Forces 13 101 12 [3,1,0,8,0,5,11,6,0,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step243381 : Forces 13 101 12 [3,1,0,8,0,5,0,6,11,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step159418 : Forces 13 101 11 [3,1,0,8,0,5,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step243377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243378⟩, True.intro⟩, step243379⟩, True.intro⟩, step243380⟩, True.intro⟩, step243381⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95058 : Forces 13 101 10 [3,1,0,8,0,5,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step159413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159414⟩, True.intro⟩, step159415⟩, True.intro⟩, step159416⟩, True.intro⟩, step159417⟩, step159418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46328 : Forces 13 101 9 [3,1,0,8,0,5,0,6,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step95058
  decide +kernel

theorem step159419 : Forces 13 101 11 [3,1,0,0,8,5,0,6,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step159420 : Forces 13 101 11 [3,1,10,0,8,5,0,6,0,0,7,2] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step243382 : Forces 13 101 12 [3,1,0,10,8,5,0,6,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step243383 : Forces 13 101 12 [3,1,11,10,8,5,0,6,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step243384 : Forces 13 101 12 [3,1,0,10,8,5,11,6,0,0,7,2] [] Required := by
  refine priced 10003 [(667,p 0x659312814938a4984a4a34618830c2),(666,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step243385 : Forces 13 101 12 [3,1,0,10,8,5,0,6,11,0,7,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step243386 : Forces 13 101 12 [3,1,0,10,8,5,0,6,0,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step159421 : Forces 13 101 11 [3,1,0,10,8,5,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step243382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243383⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243384⟩, True.intro⟩, step243385⟩, step243386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243387 : Forces 13 101 12 [3,1,0,0,8,5,10,6,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step243388 : Forces 13 101 12 [3,1,11,0,8,5,10,6,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step243389 : Forces 13 101 12 [3,1,0,11,8,5,10,6,0,0,7,2] [] Required := by
  refine priced 10003 [(667,p 0x659312814938a4984a4a34618830c2),(666,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step339259 : Forces 13 101 13 [3,1,0,0,8,5,10,6,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step339260 : Forces 13 101 13 [3,1,12,0,8,5,10,6,11,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step339261 : Forces 13 101 13 [3,1,0,12,8,5,10,6,11,0,7,2] [] Required := by
  refine priced 11 [(1,p 0xc98a48c520528e34618828c2)] ?_
  decide +kernel

theorem step339262 : Forces 13 101 13 [3,1,0,0,8,5,10,6,11,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step243390 : Forces 13 101 12 [3,1,0,0,8,5,10,6,11,0,7,2] [] Required := by
  refine splitGap ?_ step339259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339260⟩, step339261⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243391 : Forces 13 101 12 [3,1,0,0,8,5,10,6,0,11,7,2] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step159422 : Forces 13 101 11 [3,1,0,0,8,5,10,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step243387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243388⟩, step243389⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243390⟩, step243391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243392 : Forces 13 101 12 [3,1,0,0,8,5,0,6,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step243393 : Forces 13 101 12 [3,1,11,0,8,5,0,6,10,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step339263 : Forces 13 101 13 [3,1,0,11,8,5,0,6,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step339264 : Forces 13 101 13 [3,1,12,11,8,5,0,6,10,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step339265 : Forces 13 101 13 [3,1,0,11,8,5,12,6,10,0,7,2] [] Required := by
  refine priced 11 [(1,p 0xc98a48c520528e34618828c2)] ?_
  decide +kernel

theorem step339266 : Forces 13 101 13 [3,1,0,11,8,5,0,6,10,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step243394 : Forces 13 101 12 [3,1,0,11,8,5,0,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step339263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339264⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339265⟩, True.intro⟩, True.intro⟩, step339266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243395 : Forces 13 101 12 [3,1,0,0,8,5,11,6,10,0,7,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step339267 : Forces 13 101 13 [3,1,0,0,8,5,0,6,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step339268 : Forces 13 101 13 [3,1,12,0,8,5,0,6,10,11,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step339269 : Forces 13 101 13 [3,1,0,12,8,5,0,6,10,11,7,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step339270 : Forces 13 101 13 [3,1,0,0,8,5,12,6,10,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step243396 : Forces 13 101 12 [3,1,0,0,8,5,0,6,10,11,7,2] [] Required := by
  refine splitGap ?_ step339267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339268⟩, step339269⟩, True.intro⟩, True.intro⟩, step339270⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159423 : Forces 13 101 11 [3,1,0,0,8,5,0,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step243392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243393⟩, step243394⟩, True.intro⟩, True.intro⟩, step243395⟩, True.intro⟩, True.intro⟩, step243396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243397 : Forces 13 101 12 [3,1,0,0,8,5,0,6,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step243398 : Forces 13 101 12 [3,1,11,0,8,5,0,6,0,10,7,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step243399 : Forces 13 101 12 [3,1,0,11,8,5,0,6,0,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step243400 : Forces 13 101 12 [3,1,0,0,8,5,11,6,0,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step243401 : Forces 13 101 12 [3,1,0,0,8,5,0,6,11,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step159424 : Forces 13 101 11 [3,1,0,0,8,5,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step243397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243398⟩, step243399⟩, True.intro⟩, True.intro⟩, step243400⟩, True.intro⟩, step243401⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95059 : Forces 13 101 10 [3,1,0,0,8,5,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step159419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159420⟩, step159421⟩, True.intro⟩, True.intro⟩, step159422⟩, True.intro⟩, step159423⟩, step159424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46329 : Forces 13 101 9 [3,1,0,0,8,5,0,6,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step95059
  decide +kernel

theorem step159425 : Forces 13 101 11 [3,1,0,0,0,5,8,6,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step159426 : Forces 13 101 11 [3,1,10,0,0,5,8,6,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step243402 : Forces 13 101 12 [3,1,0,10,0,5,8,6,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step243403 : Forces 13 101 12 [3,1,11,10,0,5,8,6,0,0,7,2] [] Required := by
  refine priced 3 [(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step339271 : Forces 13 101 13 [3,1,0,10,11,5,8,6,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step339272 : Forces 13 101 13 [3,1,12,10,11,5,8,6,0,0,7,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step339273 : Forces 13 101 13 [3,1,0,10,11,5,8,6,12,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step339274 : Forces 13 101 13 [3,1,0,10,11,5,8,6,0,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step243404 : Forces 13 101 12 [3,1,0,10,11,5,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step339271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339272⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339273⟩, step339274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339275 : Forces 13 101 13 [3,1,0,10,0,5,8,6,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step339276 : Forces 13 101 13 [3,1,12,10,0,5,8,6,11,0,7,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step339277 : Forces 13 101 13 [3,1,0,10,12,5,8,6,11,0,7,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step339278 : Forces 13 101 13 [3,1,0,10,0,5,8,6,11,12,7,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step243405 : Forces 13 101 12 [3,1,0,10,0,5,8,6,11,0,7,2] [] Required := by
  refine splitGap ?_ step339275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339276⟩, True.intro⟩, step339277⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339279 : Forces 13 101 13 [3,1,0,10,0,5,8,6,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step339280 : Forces 13 101 13 [3,1,12,10,0,5,8,6,0,11,7,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step443591 : Forces 13 101 16 [3,1,0,10,12,5,8,6,0,11,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443592 : Forces 13 101 16 [3,1,15,10,12,5,8,6,0,11,7,2] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step443593 : Forces 13 101 16 [3,1,0,10,12,5,8,6,15,11,7,2] [] Required := by
  refine collision 3 7 8 12 35 ?_
  decide +kernel

theorem step430120 : Forces 13 101 15 [3,1,0,10,12,5,8,6,0,11,7,2] [] Required := by
  refine splitGap ?_ step443591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443592⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398618 : Forces 13 101 14 [3,1,0,10,12,5,8,6,0,11,7,2] [] Required := by
  refine advance 6 8 ?_ step430120
  decide +kernel

theorem step339281 : Forces 13 101 13 [3,1,0,10,12,5,8,6,0,11,7,2] [] Required := by
  refine advance 5 7 ?_ step398618
  decide +kernel

theorem step339282 : Forces 13 101 13 [3,1,0,10,0,5,8,6,12,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step243406 : Forces 13 101 12 [3,1,0,10,0,5,8,6,0,11,7,2] [] Required := by
  refine splitGap ?_ step339279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339280⟩, True.intro⟩, step339281⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339282⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159427 : Forces 13 101 11 [3,1,0,10,0,5,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step243402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243403⟩, True.intro⟩, step243404⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243405⟩, step243406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159428 : Forces 13 101 11 [3,1,0,0,10,5,8,6,0,0,7,2] [] Required := by
  refine priced 9999 [(159,p 0x1964c4a0624e312614929344818840c2),(317,p 0x1964c4a0624e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step159429 : Forces 13 101 11 [3,1,0,0,0,5,8,6,10,0,7,2] [] Required := by
  refine priced 9999 [(147,p 0x19314918a40c51c628c4d33c718830c2),(1029,p 0x64c524529044d24418820c2),(589,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step159430 : Forces 13 101 11 [3,1,0,0,0,5,8,6,0,10,7,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step95060 : Forces 13 101 10 [3,1,0,0,0,5,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step159425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159426⟩, step159427⟩, step159428⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159429⟩, step159430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46330 : Forces 13 101 9 [3,1,0,0,0,5,8,6,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step95060
  decide +kernel

theorem step159431 : Forces 13 101 11 [3,1,0,0,0,5,0,6,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step159432 : Forces 13 101 11 [3,1,10,0,0,5,0,6,8,0,7,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step243407 : Forces 13 101 12 [3,1,0,10,0,5,0,6,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step398619 : Forces 13 101 14 [3,1,11,10,0,5,0,6,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step398620 : Forces 13 101 14 [3,1,11,10,13,5,0,6,8,0,7,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step448997 : Forces 13 101 17 [3,1,11,10,0,5,13,6,8,0,7,2] [16] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step448998 : Forces 13 101 17 [3,1,11,10,16,5,13,6,8,0,7,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step448999 : Forces 13 101 17 [3,1,11,10,0,5,13,6,8,16,7,2] [] Required := by
  refine collision 0 4 9 12 25 ?_
  decide +kernel

theorem step443594 : Forces 13 101 16 [3,1,11,10,0,5,13,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step448997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448998⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430121 : Forces 13 101 15 [3,1,11,10,0,5,13,6,8,0,7,2] [] Required := by
  refine advance 0 3 ?_ step443594
  decide +kernel

theorem step398621 : Forces 13 101 14 [3,1,11,10,0,5,13,6,8,0,7,2] [] Required := by
  refine advance 7 9 ?_ step430121
  decide +kernel

theorem step398622 : Forces 13 101 14 [3,1,11,10,0,5,0,6,8,13,7,2] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step339283 : Forces 13 101 13 [3,1,11,10,0,5,0,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step398619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398620⟩, True.intro⟩, step398621⟩, True.intro⟩, True.intro⟩, step398622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243408 : Forces 13 101 12 [3,1,11,10,0,5,0,6,8,0,7,2] [] Required := by
  refine advance 1 3 ?_ step339283
  decide +kernel

theorem step339284 : Forces 13 101 13 [3,1,0,10,11,5,0,6,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step339285 : Forces 13 101 13 [3,1,12,10,11,5,0,6,8,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step339286 : Forces 13 101 13 [3,1,0,10,11,5,12,6,8,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step339287 : Forces 13 101 13 [3,1,0,10,11,5,0,6,8,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step243409 : Forces 13 101 12 [3,1,0,10,11,5,0,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step339284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339285⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339286⟩, True.intro⟩, True.intro⟩, step339287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339288 : Forces 13 101 13 [3,1,0,10,0,5,11,6,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step339289 : Forces 13 101 13 [3,1,12,10,0,5,11,6,8,0,7,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step339290 : Forces 13 101 13 [3,1,0,10,12,5,11,6,8,0,7,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step339291 : Forces 13 101 13 [3,1,0,10,0,5,11,6,8,12,7,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step243410 : Forces 13 101 12 [3,1,0,10,0,5,11,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step339288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339289⟩, True.intro⟩, step339290⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243411 : Forces 13 101 12 [3,1,0,10,0,5,0,6,8,11,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step159433 : Forces 13 101 11 [3,1,0,10,0,5,0,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step243407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243408⟩, True.intro⟩, step243409⟩, True.intro⟩, step243410⟩, True.intro⟩, True.intro⟩, step243411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243412 : Forces 13 101 12 [3,1,0,0,10,5,0,6,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step243413 : Forces 13 101 12 [3,1,11,0,10,5,0,6,8,0,7,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step339292 : Forces 13 101 13 [3,1,0,11,10,5,0,6,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step339293 : Forces 13 101 13 [3,1,12,11,10,5,0,6,8,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730739439c8),(1,p 0x39ce)] ?_
  decide +kernel

theorem step339294 : Forces 13 101 13 [3,1,0,11,10,5,12,6,8,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step339295 : Forces 13 101 13 [3,1,0,11,10,5,0,6,8,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step243414 : Forces 13 101 12 [3,1,0,11,10,5,0,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step339292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339293⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339294⟩, True.intro⟩, True.intro⟩, step339295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339296 : Forces 13 101 13 [3,1,0,0,10,5,11,6,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step339297 : Forces 13 101 13 [3,1,12,0,10,5,11,6,8,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step339298 : Forces 13 101 13 [3,1,0,12,10,5,11,6,8,0,7,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step339299 : Forces 13 101 13 [3,1,0,0,10,5,11,6,8,12,7,2] [] Required := by
  refine collision 4 7 7 10 26 ?_
  decide +kernel

theorem step243415 : Forces 13 101 12 [3,1,0,0,10,5,11,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step339296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339297⟩, step339298⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243416 : Forces 13 101 12 [3,1,0,0,10,5,0,6,8,11,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step159434 : Forces 13 101 11 [3,1,0,0,10,5,0,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step243412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243413⟩, step243414⟩, True.intro⟩, True.intro⟩, step243415⟩, True.intro⟩, True.intro⟩, step243416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243417 : Forces 13 101 12 [3,1,0,0,0,5,10,6,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step243418 : Forces 13 101 12 [3,1,11,0,0,5,10,6,8,0,7,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step339300 : Forces 13 101 13 [3,1,0,11,0,5,10,6,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step339301 : Forces 13 101 13 [3,1,12,11,0,5,10,6,8,0,7,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step339302 : Forces 13 101 13 [3,1,0,11,12,5,10,6,8,0,7,2] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step339303 : Forces 13 101 13 [3,1,0,11,0,5,10,6,8,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step243419 : Forces 13 101 12 [3,1,0,11,0,5,10,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step339300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339301⟩, True.intro⟩, step339302⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243420 : Forces 13 101 12 [3,1,0,0,11,5,10,6,8,0,7,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step243421 : Forces 13 101 12 [3,1,0,0,0,5,10,6,8,11,7,2] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step159435 : Forces 13 101 11 [3,1,0,0,0,5,10,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step243417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243418⟩, step243419⟩, step243420⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159436 : Forces 13 101 11 [3,1,0,0,0,5,0,6,8,10,7,2] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step95061 : Forces 13 101 10 [3,1,0,0,0,5,0,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step159431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159432⟩, step159433⟩, step159434⟩, True.intro⟩, step159435⟩, True.intro⟩, True.intro⟩, step159436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46331 : Forces 13 101 9 [3,1,0,0,0,5,0,6,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step95061
  decide +kernel

theorem step159437 : Forces 13 101 11 [3,1,0,0,0,5,0,6,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step159438 : Forces 13 101 11 [3,1,10,0,0,5,0,6,0,8,7,2] [] Required := by
  refine priced 10000 [(435,p 0xc94941120e61a68841842082102),(435,p 0xa92941120e61a68841842082102),(434,p 0xa92941120e61a58841842082102),(1087,p 0xa9294111ce61a2108),(1522,p 0x4a521ce71a2108)] ?_
  decide +kernel

theorem step243422 : Forces 13 101 12 [3,1,0,10,0,5,0,6,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step243423 : Forces 13 101 12 [3,1,11,10,0,5,0,6,0,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step339304 : Forces 13 101 13 [3,1,0,10,11,5,0,6,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step339305 : Forces 13 101 13 [3,1,12,10,11,5,0,6,0,8,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step339306 : Forces 13 101 13 [3,1,0,10,11,5,12,6,0,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step339307 : Forces 13 101 13 [3,1,0,10,11,5,0,6,12,8,7,2] [] Required := by
  refine collision 3 6 7 10 26 ?_
  decide +kernel

theorem step243424 : Forces 13 101 12 [3,1,0,10,11,5,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step339304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339305⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339306⟩, True.intro⟩, step339307⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243425 : Forces 13 101 12 [3,1,0,10,0,5,11,6,0,8,7,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step243426 : Forces 13 101 12 [3,1,0,10,0,5,0,6,11,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step159439 : Forces 13 101 11 [3,1,0,10,0,5,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step243422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243423⟩, True.intro⟩, step243424⟩, True.intro⟩, step243425⟩, True.intro⟩, step243426⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159440 : Forces 13 101 11 [3,1,0,0,10,5,0,6,0,8,7,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step159441 : Forces 13 101 11 [3,1,0,0,0,5,10,6,0,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step159442 : Forces 13 101 11 [3,1,0,0,0,5,0,6,10,8,7,2] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step95062 : Forces 13 101 10 [3,1,0,0,0,5,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step159437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159438⟩, step159439⟩, step159440⟩, True.intro⟩, step159441⟩, True.intro⟩, step159442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46332 : Forces 13 101 9 [3,1,0,0,0,5,0,6,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step95062
  decide +kernel

theorem step20322 : Forces 13 101 8 [3,1,0,0,0,5,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step46326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46327⟩, step46328⟩, step46329⟩, True.intro⟩, step46330⟩, True.intro⟩, step46331⟩, step46332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20323 : Forces 13 101 8 [3,1,0,0,0,5,0,0,6,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca649cc44f2c518828c2),(1,p 0x1964c5249a641cc3cd24418820c2),(1,p 0x64c5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step20324 : Forces 13 101 8 [3,1,7,0,0,5,0,0,6,0,0,2] [] Required := by
  refine priced 2 [(1,p 0x32a94a4933c73986922106)] ?_
  decide +kernel

theorem step46333 : Forces 13 101 9 [3,1,0,7,0,5,0,0,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e62239482c518828c2),(1,p 0xcb262924d320e61e314824418820c2),(1,p 0x3262944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step46334 : Forces 13 101 9 [3,1,8,7,0,5,0,0,6,0,0,2] [] Required := by
  refine priced 10001 [(423,p 0x65931492aa92730f1ca40c51862882942),(140,p 0xcb2629255320e61e3148),(423,p 0xcb252925511ce61a2948),(141,p 0xcb252924d11ce61a2948),(774,p 0x3262944d11ce61a2948),(71,p 0xc94a513447398294a),(563,p 0xc94a5133c7398294a)] ?_
  decide +kernel

theorem step46335 : Forces 13 101 9 [3,1,0,7,8,5,0,0,6,0,0,2] [] Required := by
  refine priced 11 [(1,p 0x659314932a92730839439c834618828c2),(1,p 0x64a52839ce)] ?_
  decide +kernel

theorem step46336 : Forces 13 101 9 [3,1,0,7,0,5,8,0,6,0,0,2] [] Required := by
  refine priced 9998 [(90,p 0x659314932620e29062649483c718838c2),(541,p 0x65931492a4a0e25061e39482c518820c2),(360,p 0x65931492a4a0e25061e394824418820c2),(360,p 0x65931492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step46337 : Forces 13 101 9 [3,1,0,7,0,5,0,8,6,0,0,2] [] Required := by
  refine priced 17 [(1,p 0x659314918a41524e622394834618828c2),(1,p 0x659314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step46338 : Forces 13 101 9 [3,1,0,7,0,5,0,0,6,8,0,2] [] Required := by
  refine priced 10003 [(112,p 0x64c5a862d265528e622394834618830c2),(113,p 0x64c5a862d265524e622394834618828c2),(224,p 0x64c5a862d255320e61e394824418820c2),(1012,p 0x64c5a862d255320e61e314824418820c2),(786,p 0xb5ac294a)] ?_
  decide +kernel

theorem step95063 : Forces 13 101 10 [3,1,0,7,0,5,0,0,6,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step95064 : Forces 13 101 10 [3,1,9,7,0,5,0,0,6,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step243427 : Forces 13 101 12 [3,1,0,7,9,5,0,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step243428 : Forces 13 101 12 [3,1,11,7,9,5,0,0,6,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step243429 : Forces 13 101 12 [3,1,0,7,9,5,11,0,6,0,8,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step243430 : Forces 13 101 12 [3,1,0,7,9,5,0,11,6,0,8,2] [] Required := by
  refine priced 11 [(1,p 0xc98a48c520a92730939439c834618828c2)] ?_
  decide +kernel

theorem step243431 : Forces 13 101 12 [3,1,0,7,9,5,0,0,6,11,8,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step159443 : Forces 13 101 11 [3,1,0,7,9,5,0,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step243427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243428⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243429⟩, step243430⟩, True.intro⟩, step243431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95065 : Forces 13 101 10 [3,1,0,7,9,5,0,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step159443
  decide +kernel

theorem step243432 : Forces 13 101 12 [3,1,0,7,0,5,9,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step243433 : Forces 13 101 12 [3,1,11,7,0,5,9,0,6,0,8,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step339308 : Forces 13 101 13 [3,1,0,7,11,5,9,0,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step339309 : Forces 13 101 13 [3,1,12,7,11,5,9,0,6,0,8,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step339310 : Forces 13 101 13 [3,1,0,7,11,5,9,12,6,0,8,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step339311 : Forces 13 101 13 [3,1,0,7,11,5,9,0,6,12,8,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step243434 : Forces 13 101 12 [3,1,0,7,11,5,9,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step339308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339309⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339310⟩, True.intro⟩, step339311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339312 : Forces 13 101 13 [3,1,0,7,0,5,9,11,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step339313 : Forces 13 101 13 [3,1,12,7,0,5,9,11,6,0,8,2] [] Required := by
  refine collision 1 4 6 8 20 ?_
  decide +kernel

theorem step339314 : Forces 13 101 13 [3,1,0,7,12,5,9,11,6,0,8,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step339315 : Forces 13 101 13 [3,1,0,7,0,5,9,11,6,12,8,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step243435 : Forces 13 101 12 [3,1,0,7,0,5,9,11,6,0,8,2] [] Required := by
  refine splitGap ?_ step339312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339313⟩, True.intro⟩, step339314⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243436 : Forces 13 101 12 [3,1,0,7,0,5,9,0,6,11,8,2] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step159444 : Forces 13 101 11 [3,1,0,7,0,5,9,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step243432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243433⟩, True.intro⟩, step243434⟩, True.intro⟩, True.intro⟩, step243435⟩, True.intro⟩, step243436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95066 : Forces 13 101 10 [3,1,0,7,0,5,9,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step159444
  decide +kernel

theorem step243437 : Forces 13 101 12 [3,1,0,7,0,5,0,9,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step243438 : Forces 13 101 12 [3,1,11,7,0,5,0,9,6,0,8,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step243439 : Forces 13 101 12 [3,1,0,7,11,5,0,9,6,0,8,2] [] Required := by
  refine priced 23 [(1,p 0xc98a48c520a94730939441c834618830c2),(1,p 0xc98a48c520a92730839439c834618828c2)] ?_
  decide +kernel

theorem step339316 : Forces 13 101 13 [3,1,0,7,0,5,11,9,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step339317 : Forces 13 101 13 [3,1,12,7,0,5,11,9,6,0,8,2] [] Required := by
  refine collision 1 4 6 8 20 ?_
  decide +kernel

theorem step339318 : Forces 13 101 13 [3,1,0,7,12,5,11,9,6,0,8,2] [] Required := by
  refine priced 11 [(1,p 0xc98a48c520528e34618828c2)] ?_
  decide +kernel

theorem step339319 : Forces 13 101 13 [3,1,0,7,0,5,11,9,6,12,8,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step243440 : Forces 13 101 12 [3,1,0,7,0,5,11,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step339316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339317⟩, True.intro⟩, step339318⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243441 : Forces 13 101 12 [3,1,0,7,0,5,0,9,6,11,8,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step159445 : Forces 13 101 11 [3,1,0,7,0,5,0,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step243437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243438⟩, True.intro⟩, step243439⟩, True.intro⟩, step243440⟩, True.intro⟩, True.intro⟩, step243441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95067 : Forces 13 101 10 [3,1,0,7,0,5,0,9,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step159445
  decide +kernel

theorem step95068 : Forces 13 101 10 [3,1,0,7,0,5,0,0,6,9,8,2] [] Required := by
  refine priced 10002 [(1667,p 0x55320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step46339 : Forces 13 101 9 [3,1,0,7,0,5,0,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step95063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95064⟩, True.intro⟩, step95065⟩, True.intro⟩, step95066⟩, step95067⟩, True.intro⟩, step95068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20325 : Forces 13 101 8 [3,1,0,7,0,5,0,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step46333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46334⟩, True.intro⟩, step46335⟩, True.intro⟩, step46336⟩, step46337⟩, True.intro⟩, step46338⟩, step46339⟩, True.intro⟩
  decide +kernel

end Pure13L101
