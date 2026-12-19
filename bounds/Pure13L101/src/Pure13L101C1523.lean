import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step41750 : Forces 13 101 9 [1,6,0,0,0,5,0,4,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step86214 : Forces 13 101 10 [1,6,8,0,0,5,0,4,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step86215 : Forces 13 101 10 [1,6,8,9,0,5,0,4,0,3,0,2] [] Required := by
  refine priced 10000 [(556,p 0x64c5a8c94941120e61e3148),(1111,p 0x64c5a8a94941120e61e3148),(555,p 0x64c5a8a9494111ce61a2948)] ?_
  decide +kernel

theorem step86216 : Forces 13 101 10 [1,6,8,0,9,5,0,4,0,3,0,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step86217 : Forces 13 101 10 [1,6,8,0,0,5,9,4,0,3,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step86218 : Forces 13 101 10 [1,6,8,0,0,5,0,4,9,3,0,2] [] Required := by
  refine priced 10001 [(431,p 0x3262d4316918b41528e62268c41862083102),(86,p 0x19316a18b49528e62268a41842082102),(604,p 0x19316a18b49320e61e68841842082102),(603,p 0xc98b50f1ce61a2108)] ?_
  decide +kernel

theorem step86219 : Forces 13 101 10 [1,6,8,0,0,5,0,4,0,3,9,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step41751 : Forces 13 101 9 [1,6,8,0,0,5,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step86214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86215⟩, step86216⟩, True.intro⟩, step86217⟩, True.intro⟩, step86218⟩, True.intro⟩, step86219⟩, True.intro⟩
  decide +kernel

theorem step86220 : Forces 13 101 10 [1,6,0,8,0,5,0,4,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step86221 : Forces 13 101 10 [1,6,9,8,0,5,0,4,0,3,0,2] [] Required := by
  refine priced 10000 [(556,p 0x64c5a8c94941120e61e3148),(1111,p 0x64c5a8a94941120e61e3148),(555,p 0x64c5a8a9494111ce61a2948)] ?_
  decide +kernel

theorem step86222 : Forces 13 101 10 [1,6,0,8,9,5,0,4,0,3,0,2] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step147499 : Forces 13 101 11 [1,6,0,8,0,5,9,4,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step147500 : Forces 13 101 11 [1,6,10,8,0,5,9,4,0,3,0,2] [] Required := by
  refine collision 2 4 5 8 18 ?_
  decide +kernel

theorem step147501 : Forces 13 101 11 [1,6,0,8,10,5,9,4,0,3,0,2] [] Required := by
  refine collision 3 5 5 8 18 ?_
  decide +kernel

theorem step147502 : Forces 13 101 11 [1,6,0,8,0,5,9,4,10,3,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step147503 : Forces 13 101 11 [1,6,0,8,0,5,9,4,0,3,10,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step86223 : Forces 13 101 10 [1,6,0,8,0,5,9,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step147499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147500⟩, True.intro⟩, step147501⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147502⟩, True.intro⟩, step147503⟩, True.intro⟩
  decide +kernel

theorem step86224 : Forces 13 101 10 [1,6,0,8,0,5,0,4,9,3,0,2] [] Required := by
  refine priced 10002 [(417,p 0x3262d4316918b41528e622394834518828c2),(729,p 0x3262d4316918b41520e61e31482c418820c2),(104,p 0x3262d4316918b4111ce61a31482c418820c2)] ?_
  decide +kernel

theorem step147504 : Forces 13 101 11 [1,6,0,8,0,5,0,4,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step147505 : Forces 13 101 11 [1,6,10,8,0,5,0,4,0,3,9,2] [] Required := by
  refine priced 4 [(1,p 0xa94941120e61a3148)] ?_
  decide +kernel

theorem step387560 : Forces 13 101 14 [1,6,0,8,10,5,0,4,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step387561 : Forces 13 101 14 [1,6,13,8,10,5,0,4,0,3,9,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0a90730839441c8)] ?_
  decide +kernel

theorem step387562 : Forces 13 101 14 [1,6,0,8,10,5,13,4,0,3,9,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step387563 : Forces 13 101 14 [1,6,0,8,10,5,0,4,13,3,9,2] [] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step318583 : Forces 13 101 13 [1,6,0,8,10,5,0,4,0,3,9,2] [] Required := by
  refine splitGap ?_ step387560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387561⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387562⟩, True.intro⟩, step387563⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225423 : Forces 13 101 12 [1,6,0,8,10,5,0,4,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318583
  decide +kernel

theorem step147506 : Forces 13 101 11 [1,6,0,8,10,5,0,4,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step225423
  decide +kernel

theorem step147507 : Forces 13 101 11 [1,6,0,8,0,5,10,4,0,3,9,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step147508 : Forces 13 101 11 [1,6,0,8,0,5,0,4,10,3,9,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step86225 : Forces 13 101 10 [1,6,0,8,0,5,0,4,0,3,9,2] [] Required := by
  refine splitGap ?_ step147504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147505⟩, True.intro⟩, step147506⟩, True.intro⟩, step147507⟩, True.intro⟩, step147508⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41752 : Forces 13 101 9 [1,6,0,8,0,5,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step86220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86221⟩, True.intro⟩, step86222⟩, True.intro⟩, step86223⟩, True.intro⟩, step86224⟩, True.intro⟩, step86225⟩, True.intro⟩
  decide +kernel

theorem step86226 : Forces 13 101 10 [1,6,0,0,8,5,0,4,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step147509 : Forces 13 101 11 [1,6,9,0,8,5,0,4,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step147510 : Forces 13 101 11 [1,6,9,10,8,5,0,4,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step147511 : Forces 13 101 11 [1,6,9,0,8,5,10,4,0,3,0,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step147512 : Forces 13 101 11 [1,6,9,0,8,5,0,4,10,3,0,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step147513 : Forces 13 101 11 [1,6,9,0,8,5,0,4,0,3,10,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step86227 : Forces 13 101 10 [1,6,9,0,8,5,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step147509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147510⟩, True.intro⟩, True.intro⟩, step147511⟩, True.intro⟩, step147512⟩, True.intro⟩, step147513⟩, True.intro⟩
  decide +kernel

theorem step86228 : Forces 13 101 10 [1,6,0,9,8,5,0,4,0,3,0,2] [] Required := by
  refine priced 34 [(1,p 0x3262d464c4a0a94730839441c834618830c2),(1,p 0x3262d464c4a0a92730839441c834618830c2),(1,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step86229 : Forces 13 101 10 [1,6,0,0,8,5,9,4,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step86230 : Forces 13 101 10 [1,6,0,0,8,5,0,4,9,3,0,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step147514 : Forces 13 101 11 [1,6,0,0,8,5,0,4,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step441408 : Forces 13 101 16 [1,6,10,0,8,5,0,4,0,3,9,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step450801 : Forces 13 101 19 [1,6,10,15,8,5,0,4,0,3,9,2] [18] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step450802 : Forces 13 101 19 [1,6,10,15,8,5,18,4,0,3,9,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step450803 : Forces 13 101 19 [1,6,10,15,8,5,0,4,18,3,9,2] [] Required := by
  refine collision 0 4 8 12 32 ?_
  decide +kernel

theorem step450293 : Forces 13 101 18 [1,6,10,15,8,5,0,4,0,3,9,2] [] Required := by
  refine splitGap ?_ step450801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450802⟩, True.intro⟩, step450803⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step448307 : Forces 13 101 17 [1,6,10,15,8,5,0,4,0,3,9,2] [] Required := by
  refine advance 0 3 ?_ step450293
  decide +kernel

theorem step441409 : Forces 13 101 16 [1,6,10,15,8,5,0,4,0,3,9,2] [] Required := by
  refine advance 1 3 ?_ step448307
  decide +kernel

theorem step441410 : Forces 13 101 16 [1,6,10,0,8,5,15,4,0,3,9,2] [] Required := by
  refine priced 10000 [(3333,p 0xa4a42908),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step441411 : Forces 13 101 16 [1,6,10,0,8,5,0,4,15,3,9,2] [] Required := by
  refine priced 9999 [(769,p 0x990730839468c41852082902),(2308,p 0x839c2108)] ?_
  decide +kernel

theorem step424382 : Forces 13 101 15 [1,6,10,0,8,5,0,4,0,3,9,2] [] Required := by
  refine splitGap ?_ step441408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441409⟩, True.intro⟩, True.intro⟩, step441410⟩, True.intro⟩, step441411⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387564 : Forces 13 101 14 [1,6,10,0,8,5,0,4,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step424382
  decide +kernel

theorem step318584 : Forces 13 101 13 [1,6,10,0,8,5,0,4,0,3,9,2] [] Required := by
  refine advance 4 6 ?_ step387564
  decide +kernel

theorem step225424 : Forces 13 101 12 [1,6,10,0,8,5,0,4,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318584
  decide +kernel

theorem step147515 : Forces 13 101 11 [1,6,10,0,8,5,0,4,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step225424
  decide +kernel

theorem step441412 : Forces 13 101 16 [1,6,0,10,8,5,0,4,0,3,9,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step448308 : Forces 13 101 17 [1,6,15,10,8,5,0,4,0,3,9,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step448309 : Forces 13 101 17 [1,6,15,10,8,5,16,4,0,3,9,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step448310 : Forces 13 101 17 [1,6,15,10,8,5,0,4,16,3,9,2] [] Required := by
  refine collision 0 4 7 11 32 ?_
  decide +kernel

theorem step441413 : Forces 13 101 16 [1,6,15,10,8,5,0,4,0,3,9,2] [] Required := by
  refine splitGap ?_ step448308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448309⟩, True.intro⟩, step448310⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step448311 : Forces 13 101 17 [1,6,0,10,8,5,15,4,0,3,9,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448312 : Forces 13 101 17 [1,6,16,10,8,5,15,4,0,3,9,2] [] Required := by
  refine collision 1 4 4 8 32 ?_
  decide +kernel

theorem step448313 : Forces 13 101 17 [1,6,0,10,8,5,15,4,16,3,9,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step441414 : Forces 13 101 16 [1,6,0,10,8,5,15,4,0,3,9,2] [] Required := by
  refine splitGap ?_ step448311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448312⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448313⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441415 : Forces 13 101 16 [1,6,0,10,8,5,0,4,15,3,9,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step424383 : Forces 13 101 15 [1,6,0,10,8,5,0,4,0,3,9,2] [] Required := by
  refine splitGap ?_ step441412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441413⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441414⟩, True.intro⟩, step441415⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387565 : Forces 13 101 14 [1,6,0,10,8,5,0,4,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step424383
  decide +kernel

theorem step318585 : Forces 13 101 13 [1,6,0,10,8,5,0,4,0,3,9,2] [] Required := by
  refine advance 4 6 ?_ step387565
  decide +kernel

theorem step225425 : Forces 13 101 12 [1,6,0,10,8,5,0,4,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318585
  decide +kernel

theorem step147516 : Forces 13 101 11 [1,6,0,10,8,5,0,4,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step225425
  decide +kernel

theorem step147517 : Forces 13 101 11 [1,6,0,0,8,5,10,4,0,3,9,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step147518 : Forces 13 101 11 [1,6,0,0,8,5,0,4,10,3,9,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step86231 : Forces 13 101 10 [1,6,0,0,8,5,0,4,0,3,9,2] [] Required := by
  refine splitGap ?_ step147514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147515⟩, step147516⟩, True.intro⟩, True.intro⟩, step147517⟩, True.intro⟩, step147518⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41753 : Forces 13 101 9 [1,6,0,0,8,5,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step86226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86227⟩, step86228⟩, True.intro⟩, True.intro⟩, step86229⟩, True.intro⟩, step86230⟩, True.intro⟩, step86231⟩, True.intro⟩
  decide +kernel

theorem step86232 : Forces 13 101 10 [1,6,0,0,0,5,8,4,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step86233 : Forces 13 101 10 [1,6,9,0,0,5,8,4,0,3,0,2] [] Required := by
  refine priced 8 [(1,p 0xc98b51529281e58841842082102),(1,p 0x3262d454a4a07962106)] ?_
  decide +kernel

theorem step147519 : Forces 13 101 11 [1,6,0,9,0,5,8,4,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step147520 : Forces 13 101 11 [1,6,10,9,0,5,8,4,0,3,0,2] [] Required := by
  refine collision 0 3 5 8 17 ?_
  decide +kernel

theorem step147521 : Forces 13 101 11 [1,6,0,9,10,5,8,4,0,3,0,2] [] Required := by
  refine priced 16 [(1,p 0x64c5a8c98940a49c524c34518828c2),(1,p 0x19316a2a525024418820c2),(4,p 0x5ad6)] ?_
  decide +kernel

theorem step147522 : Forces 13 101 11 [1,6,0,9,0,5,8,4,10,3,0,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step147523 : Forces 13 101 11 [1,6,0,9,0,5,8,4,0,3,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step86234 : Forces 13 101 10 [1,6,0,9,0,5,8,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step147519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147520⟩, True.intro⟩, step147521⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147522⟩, True.intro⟩, step147523⟩, True.intro⟩
  decide +kernel

theorem step86235 : Forces 13 101 10 [1,6,0,0,9,5,8,4,0,3,0,2] [] Required := by
  refine priced 10006 [(455,p 0x3262d464c4a0624e29261492913c618830c2),(454,p 0x19316a14948d1c318818c2),(909,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step86236 : Forces 13 101 10 [1,6,0,0,0,5,8,4,9,3,0,2] [] Required := by
  refine collision 6 8 8 10 12 ?_
  decide +kernel

theorem step86237 : Forces 13 101 10 [1,6,0,0,0,5,8,4,0,3,9,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step41754 : Forces 13 101 9 [1,6,0,0,0,5,8,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step86232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86233⟩, step86234⟩, step86235⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86236⟩, True.intro⟩, step86237⟩, True.intro⟩
  decide +kernel

theorem step41755 : Forces 13 101 9 [1,6,0,0,0,5,0,4,8,3,0,2] [] Required := by
  refine priced 10001 [(455,p 0x64c5a862d231682a51cc44f34518828c2),(681,p 0x64c5a862d231682a41cc3cd2c418820c2),(228,p 0x64c5a839ce3491c318818c2)] ?_
  decide +kernel

theorem step86238 : Forces 13 101 10 [1,6,0,0,0,5,0,4,0,3,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step318586 : Forces 13 101 13 [1,6,9,0,0,5,0,4,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step318587 : Forces 13 101 13 [1,6,9,12,0,5,0,4,0,3,8,2] [] Required := by
  refine priced 10002 [(1667,p 0xc94941120e61a3148),(3333,p 0x739c294a)] ?_
  decide +kernel

theorem step318588 : Forces 13 101 13 [1,6,9,0,12,5,0,4,0,3,8,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step318589 : Forces 13 101 13 [1,6,9,0,0,5,12,4,0,3,8,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step318590 : Forces 13 101 13 [1,6,9,0,0,5,0,4,12,3,8,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step225426 : Forces 13 101 12 [1,6,9,0,0,5,0,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step318586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318587⟩, step318588⟩, True.intro⟩, step318589⟩, True.intro⟩, step318590⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147524 : Forces 13 101 11 [1,6,9,0,0,5,0,4,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step225426
  decide +kernel

theorem step86239 : Forces 13 101 10 [1,6,9,0,0,5,0,4,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step147524
  decide +kernel

theorem step318591 : Forces 13 101 13 [1,6,0,9,0,5,0,4,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step318592 : Forces 13 101 13 [1,6,12,9,0,5,0,4,0,3,8,2] [] Required := by
  refine priced 4 [(1,p 0xa94941120e61a3148)] ?_
  decide +kernel

theorem step424384 : Forces 13 101 15 [1,6,0,9,12,5,0,4,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step424385 : Forces 13 101 15 [1,6,14,9,12,5,0,4,0,3,8,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step441416 : Forces 13 101 16 [1,6,0,9,12,5,14,4,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441417 : Forces 13 101 16 [1,6,15,9,12,5,14,4,0,3,8,2] [] Required := by
  refine collision 0 4 4 7 31 ?_
  decide +kernel

theorem step441418 : Forces 13 101 16 [1,6,0,9,12,5,14,4,15,3,8,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step424386 : Forces 13 101 15 [1,6,0,9,12,5,14,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step441416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441417⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441418⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424387 : Forces 13 101 15 [1,6,0,9,12,5,0,4,14,3,8,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step387566 : Forces 13 101 14 [1,6,0,9,12,5,0,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step424384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424385⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424386⟩, True.intro⟩, step424387⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318593 : Forces 13 101 13 [1,6,0,9,12,5,0,4,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387566
  decide +kernel

theorem step424388 : Forces 13 101 15 [1,6,0,9,0,5,12,4,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step424389 : Forces 13 101 15 [1,6,14,9,0,5,12,4,0,3,8,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step441419 : Forces 13 101 16 [1,6,0,9,14,5,12,4,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441420 : Forces 13 101 16 [1,6,15,9,14,5,12,4,0,3,8,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step441421 : Forces 13 101 16 [1,6,0,9,14,5,12,4,15,3,8,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step424390 : Forces 13 101 15 [1,6,0,9,14,5,12,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step441419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441420⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441421⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424391 : Forces 13 101 15 [1,6,0,9,0,5,12,4,14,3,8,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step387567 : Forces 13 101 14 [1,6,0,9,0,5,12,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step424388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424389⟩, True.intro⟩, step424390⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424391⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318594 : Forces 13 101 13 [1,6,0,9,0,5,12,4,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387567
  decide +kernel

theorem step318595 : Forces 13 101 13 [1,6,0,9,0,5,0,4,12,3,8,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step225427 : Forces 13 101 12 [1,6,0,9,0,5,0,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step318591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318592⟩, True.intro⟩, step318593⟩, True.intro⟩, step318594⟩, True.intro⟩, step318595⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147525 : Forces 13 101 11 [1,6,0,9,0,5,0,4,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step225427
  decide +kernel

theorem step86240 : Forces 13 101 10 [1,6,0,9,0,5,0,4,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step147525
  decide +kernel

theorem step318596 : Forces 13 101 13 [1,6,0,0,9,5,0,4,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step441422 : Forces 13 101 16 [1,6,12,0,9,5,0,4,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step448314 : Forces 13 101 17 [1,6,12,15,9,5,0,4,0,3,8,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step448315 : Forces 13 101 17 [1,6,12,15,9,5,16,4,0,3,8,2] [] Required := by
  refine collision 0 4 4 8 34 ?_
  decide +kernel

theorem step448316 : Forces 13 101 17 [1,6,12,15,9,5,0,4,16,3,8,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step441423 : Forces 13 101 16 [1,6,12,15,9,5,0,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step448314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448315⟩, True.intro⟩, step448316⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441424 : Forces 13 101 16 [1,6,12,0,9,5,15,4,0,3,8,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step441425 : Forces 13 101 16 [1,6,12,0,9,5,0,4,15,3,8,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step424392 : Forces 13 101 15 [1,6,12,0,9,5,0,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step441422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441423⟩, True.intro⟩, True.intro⟩, step441424⟩, True.intro⟩, step441425⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387568 : Forces 13 101 14 [1,6,12,0,9,5,0,4,0,3,8,2] [] Required := by
  refine advance 4 6 ?_ step424392
  decide +kernel

theorem step318597 : Forces 13 101 13 [1,6,12,0,9,5,0,4,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387568
  decide +kernel

theorem step441426 : Forces 13 101 16 [1,6,0,12,9,5,0,4,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step441427 : Forces 13 101 16 [1,6,15,12,9,5,0,4,0,3,8,2] [] Required := by
  refine collision 1 3 3 5 21 ?_
  decide +kernel

theorem step448317 : Forces 13 101 17 [1,6,0,12,9,5,15,4,0,3,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450294 : Forces 13 101 18 [1,6,16,12,9,5,15,4,0,3,8,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step450295 : Forces 13 101 18 [1,6,16,12,9,5,15,4,17,3,8,2] [] Required := by
  refine collision 2 4 8 11 28 ?_
  decide +kernel

theorem step448318 : Forces 13 101 17 [1,6,16,12,9,5,15,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step450294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450295⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step448319 : Forces 13 101 17 [1,6,0,12,9,5,15,4,16,3,8,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step441428 : Forces 13 101 16 [1,6,0,12,9,5,15,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step448317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448318⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448319⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441429 : Forces 13 101 16 [1,6,0,12,9,5,0,4,15,3,8,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step424393 : Forces 13 101 15 [1,6,0,12,9,5,0,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step441426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441427⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441428⟩, True.intro⟩, step441429⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387569 : Forces 13 101 14 [1,6,0,12,9,5,0,4,0,3,8,2] [] Required := by
  refine advance 4 6 ?_ step424393
  decide +kernel

theorem step318598 : Forces 13 101 13 [1,6,0,12,9,5,0,4,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387569
  decide +kernel

theorem step318599 : Forces 13 101 13 [1,6,0,0,9,5,12,4,0,3,8,2] [] Required := by
  refine priced 4 [(1,p 0xa94940b1c318818c2),(1,p 0x1218c6),(1,p 0x2108)] ?_
  decide +kernel

theorem step318600 : Forces 13 101 13 [1,6,0,0,9,5,0,4,12,3,8,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step225428 : Forces 13 101 12 [1,6,0,0,9,5,0,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step318596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318597⟩, step318598⟩, True.intro⟩, True.intro⟩, step318599⟩, True.intro⟩, step318600⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147526 : Forces 13 101 11 [1,6,0,0,9,5,0,4,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step225428
  decide +kernel

theorem step86241 : Forces 13 101 10 [1,6,0,0,9,5,0,4,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step147526
  decide +kernel

theorem step86242 : Forces 13 101 10 [1,6,0,0,0,5,9,4,0,3,8,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step86243 : Forces 13 101 10 [1,6,0,0,0,5,0,4,9,3,8,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step41756 : Forces 13 101 9 [1,6,0,0,0,5,0,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step86238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86239⟩, step86240⟩, step86241⟩, True.intro⟩, step86242⟩, True.intro⟩, step86243⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18965 : Forces 13 101 8 [1,6,0,0,0,5,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step41750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41751⟩, step41752⟩, step41753⟩, True.intro⟩, step41754⟩, True.intro⟩, step41755⟩, True.intro⟩, step41756⟩, True.intro⟩
  decide +kernel

theorem step8734 : Forces 13 101 7 [1,6,0,0,0,5,0,4,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step18965
  decide +kernel

theorem step18966 : Forces 13 101 8 [1,0,6,0,0,5,0,4,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f1483162882),(1,p 0xc98b51925282641cc3cd1083122082),(1,p 0x3262d44c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step86244 : Forces 13 101 10 [1,7,6,0,0,5,0,4,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step86245 : Forces 13 101 10 [1,7,6,9,0,5,0,4,0,3,0,2] [] Required := by
  refine priced 10000 [(556,p 0x64c5a8c94941120e61e3148),(1111,p 0x64c5a8a94941120e61e3148),(555,p 0x64c5a8a9494111ce61a2948)] ?_
  decide +kernel

theorem step86246 : Forces 13 101 10 [1,7,6,0,9,5,0,4,0,3,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step86247 : Forces 13 101 10 [1,7,6,0,0,5,9,4,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step86248 : Forces 13 101 10 [1,7,6,0,0,5,0,4,9,3,0,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step86249 : Forces 13 101 10 [1,7,6,0,0,5,0,4,0,3,9,2] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step41757 : Forces 13 101 9 [1,7,6,0,0,5,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step86244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86245⟩, step86246⟩, True.intro⟩, step86247⟩, True.intro⟩, step86248⟩, True.intro⟩, step86249⟩, True.intro⟩
  decide +kernel

theorem step18967 : Forces 13 101 8 [1,7,6,0,0,5,0,4,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step41757
  decide +kernel

theorem step18968 : Forces 13 101 8 [1,0,6,7,0,5,0,4,0,3,0,2] [] Required := by
  refine priced 10002 [(204,p 0x64c5a8c98941930e622414820a31a3082),(102,p 0x64c5a8c98941524e622314818a3122082),(510,p 0x64c5a8b94941120e61e314814a3122082),(204,p 0x3262d45ca4a0890730d18a4122082),(511,p 0x3262d454a4a0890730d18a4122082)] ?_
  decide +kernel

theorem step41758 : Forces 13 101 9 [1,0,6,0,7,5,0,4,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step147527 : Forces 13 101 11 [1,8,6,0,7,5,0,4,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step147528 : Forces 13 101 11 [1,8,6,10,7,5,0,4,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step147529 : Forces 13 101 11 [1,8,6,0,7,5,10,4,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step147530 : Forces 13 101 11 [1,8,6,0,7,5,0,4,10,3,0,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step147531 : Forces 13 101 11 [1,8,6,0,7,5,0,4,0,3,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step86250 : Forces 13 101 10 [1,8,6,0,7,5,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step147527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147528⟩, True.intro⟩, True.intro⟩, step147529⟩, True.intro⟩, step147530⟩, True.intro⟩, step147531⟩, True.intro⟩
  decide +kernel

theorem step41759 : Forces 13 101 9 [1,8,6,0,7,5,0,4,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step86250
  decide +kernel

theorem step41760 : Forces 13 101 9 [1,0,6,8,7,5,0,4,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step41761 : Forces 13 101 9 [1,0,6,0,7,5,8,4,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 12 ?_
  decide +kernel

theorem step41762 : Forces 13 101 9 [1,0,6,0,7,5,0,4,8,3,0,2] [] Required := by
  refine collision 4 6 7 9 12 ?_
  decide +kernel

theorem step86251 : Forces 13 101 10 [1,0,6,0,7,5,0,4,0,3,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step86252 : Forces 13 101 10 [1,9,6,0,7,5,0,4,0,3,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step86253 : Forces 13 101 10 [1,0,6,9,7,5,0,4,0,3,8,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step86254 : Forces 13 101 10 [1,0,6,0,7,5,9,4,0,3,8,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step86255 : Forces 13 101 10 [1,0,6,0,7,5,0,4,9,3,8,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step41763 : Forces 13 101 9 [1,0,6,0,7,5,0,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step86251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86252⟩, True.intro⟩, step86253⟩, True.intro⟩, True.intro⟩, step86254⟩, True.intro⟩, step86255⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18969 : Forces 13 101 8 [1,0,6,0,7,5,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step41758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41759⟩, True.intro⟩, step41760⟩, True.intro⟩, True.intro⟩, step41761⟩, True.intro⟩, step41762⟩, True.intro⟩, step41763⟩, True.intro⟩
  decide +kernel

theorem step18970 : Forces 13 101 8 [1,0,6,0,0,5,7,4,0,3,0,2] [] Required := by
  refine priced 10000 [(147,p 0x64c5a8c98940c49c624c45120831e3882),(147,p 0x64c5a8c98940c49c624c45120831a3082),(147,p 0x64c5a8c98940a49c524c45120831a3082),(735,p 0x19316a2a525034910830e1882),(589,p 0x64c5a84a5234910830e1882)] ?_
  decide +kernel

theorem step18971 : Forces 13 101 8 [1,0,6,0,0,5,0,4,7,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f1483162882),(1,p 0x3262d431692641cc3cd1083122082),(1,p 0x64c5a888e730d14840e1882)] ?_
  decide +kernel

theorem step41764 : Forces 13 101 9 [1,0,6,0,0,5,0,4,0,3,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step41765 : Forces 13 101 9 [1,8,6,0,0,5,0,4,0,3,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step41766 : Forces 13 101 9 [1,0,6,8,0,5,0,4,0,3,7,2] [] Required := by
  refine priced 10002 [(747,p 0xc98941320e622314818a3122082),(173,p 0xc94941120e61e314818a3122082),(114,p 0xc94941120e61a314814a3122082),(173,p 0xb94941120e61a314814a3122082),(690,p 0x25292241cc18a50e1882)] ?_
  decide +kernel

theorem step41767 : Forces 13 101 9 [1,0,6,0,8,5,0,4,0,3,7,2] [] Required := by
  refine priced 10001 [(1000,p 0xc98941120e610728d1883122082),(667,p 0xa92941120e60e728b10830e1882),(666,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step41768 : Forces 13 101 9 [1,0,6,0,0,5,8,4,0,3,7,2] [] Required := by
  refine collision 6 8 9 12 12 ?_
  decide +kernel

theorem step41769 : Forces 13 101 9 [1,0,6,0,0,5,0,4,8,3,7,2] [] Required := by
  refine collision 7 9 9 12 12 ?_
  decide +kernel

theorem step18972 : Forces 13 101 8 [1,0,6,0,0,5,0,4,0,3,7,2] [] Required := by
  refine splitGap ?_ step41764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41765⟩, True.intro⟩, step41766⟩, step41767⟩, True.intro⟩, step41768⟩, True.intro⟩, step41769⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8735 : Forces 13 101 7 [1,0,6,0,0,5,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step18966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18967⟩, True.intro⟩, step18968⟩, step18969⟩, True.intro⟩, step18970⟩, True.intro⟩, step18971⟩, True.intro⟩, step18972⟩, True.intro⟩
  decide +kernel

theorem step18973 : Forces 13 101 8 [1,0,0,6,0,5,0,4,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc4472905962882),(1,p 0xc98b51925282641cc3c62904922082),(1,p 0xc98b51325282239cc34529038e1882)] ?_
  decide +kernel

theorem step86256 : Forces 13 101 10 [1,7,0,6,0,5,0,4,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step86257 : Forces 13 101 10 [1,7,9,6,0,5,0,4,0,3,0,2] [] Required := by
  refine priced 10000 [(556,p 0x64c5a8c94941120e61e3148),(1111,p 0x64c5a8a94941120e61e3148),(555,p 0x64c5a8a9494111ce61a2948)] ?_
  decide +kernel

theorem step86258 : Forces 13 101 10 [1,7,0,6,9,5,0,4,0,3,0,2] [] Required := by
  refine priced 34 [(1,p 0x3262d464c4a0a94730839441c834618830c2),(1,p 0x3262d464c4a0a92730839441c834618830c2),(1,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step147532 : Forces 13 101 11 [1,7,0,6,0,5,9,4,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step147533 : Forces 13 101 11 [1,7,10,6,0,5,9,4,0,3,0,2] [] Required := by
  refine collision 0 3 5 8 18 ?_
  decide +kernel

theorem step147534 : Forces 13 101 11 [1,7,0,6,10,5,9,4,0,3,0,2] [] Required := by
  refine priced 16 [(1,p 0x64c5a8c98940a49c524c34518828c2),(1,p 0x19316a2a525024418820c2),(4,p 0x5ad6)] ?_
  decide +kernel

theorem step147535 : Forces 13 101 11 [1,7,0,6,0,5,9,4,10,3,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step147536 : Forces 13 101 11 [1,7,0,6,0,5,9,4,0,3,10,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step86259 : Forces 13 101 10 [1,7,0,6,0,5,9,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step147532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147533⟩, True.intro⟩, step147534⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147535⟩, True.intro⟩, step147536⟩, True.intro⟩
  decide +kernel

theorem step86260 : Forces 13 101 10 [1,7,0,6,0,5,0,4,9,3,0,2] [] Required := by
  refine priced 10002 [(417,p 0x3262d4316918b41528e622394834518828c2),(729,p 0x3262d4316918b41520e61e31482c418820c2),(104,p 0x3262d4316918b4111ce61a31482c418820c2)] ?_
  decide +kernel

theorem step147537 : Forces 13 101 11 [1,7,0,6,0,5,0,4,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step147538 : Forces 13 101 11 [1,7,10,6,0,5,0,4,0,3,9,2] [] Required := by
  refine priced 4 [(1,p 0xa94941120e61a3148)] ?_
  decide +kernel

theorem step147539 : Forces 13 101 11 [1,7,0,6,10,5,0,4,0,3,9,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0a90730839441c834518828c2)] ?_
  decide +kernel

theorem step147540 : Forces 13 101 11 [1,7,0,6,0,5,10,4,0,3,9,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step147541 : Forces 13 101 11 [1,7,0,6,0,5,0,4,10,3,9,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step86261 : Forces 13 101 10 [1,7,0,6,0,5,0,4,0,3,9,2] [] Required := by
  refine splitGap ?_ step147537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147538⟩, True.intro⟩, step147539⟩, True.intro⟩, step147540⟩, True.intro⟩, step147541⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41770 : Forces 13 101 9 [1,7,0,6,0,5,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step86256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86257⟩, True.intro⟩, step86258⟩, True.intro⟩, step86259⟩, True.intro⟩, step86260⟩, True.intro⟩, step86261⟩, True.intro⟩
  decide +kernel

theorem step18974 : Forces 13 101 8 [1,7,0,6,0,5,0,4,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step41770
  decide +kernel

theorem step18975 : Forces 13 101 8 [1,0,7,6,0,5,0,4,0,3,0,2] [] Required := by
  refine priced 10002 [(204,p 0x64c5a8c98941930e622414820a31a3082),(102,p 0x64c5a8c98941524e622314818a3122082),(510,p 0x64c5a8b94941120e61e314814a3122082),(204,p 0x3262d45ca4a0890730d18a4122082),(511,p 0x3262d454a4a0890730d18a4122082)] ?_
  decide +kernel

theorem step18976 : Forces 13 101 8 [1,0,0,6,7,5,0,4,0,3,0,2] [] Required := by
  refine priced 9999 [(667,p 0x64c5a8c98941528e612728839069a3082),(166,p 0x64c5a8c98941120e610728839069a3082),(834,p 0x316b0a1082)] ?_
  decide +kernel

theorem step18977 : Forces 13 101 8 [1,0,0,6,0,5,7,4,0,3,0,2] [] Required := by
  refine priced 10001 [(635,p 0x64c5a8c98940b49c524c4482906962882),(198,p 0x19316a2a52503c62904922082),(119,p 0x19316a2a4a503c62904922082),(199,p 0x19316a2a4a503462904922082),(555,p 0x64c5a838a1082)] ?_
  decide +kernel

theorem step18978 : Forces 13 101 8 [1,0,0,6,0,5,0,4,7,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc4472905962882),(1,p 0x3262d431692641cc3c62904922082),(1,p 0x19316a2239cc34529038e1882)] ?_
  decide +kernel

theorem step41771 : Forces 13 101 9 [1,0,0,6,0,5,0,4,0,3,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step41772 : Forces 13 101 9 [1,8,0,6,0,5,0,4,0,3,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step41773 : Forces 13 101 9 [1,0,8,6,0,5,0,4,0,3,7,2] [] Required := by
  refine priced 10002 [(156,p 0xc9894192ce622414820a31a3082),(313,p 0xc98941520e622394818a3122082),(156,p 0xb94941120e61e314814a3122082),(938,p 0x54a4a0890730d18a4122082)] ?_
  decide +kernel

theorem step41774 : Forces 13 101 9 [1,0,0,6,8,5,0,4,0,3,7,2] [] Required := by
  refine priced 10000 [(909,p 0xc98941524e61072883906962882),(455,p 0x48a1082)] ?_
  decide +kernel

theorem step41775 : Forces 13 101 9 [1,0,0,6,0,5,8,4,0,3,7,2] [] Required := by
  refine collision 6 8 9 12 12 ?_
  decide +kernel

theorem step41776 : Forces 13 101 9 [1,0,0,6,0,5,0,4,8,3,7,2] [] Required := by
  refine collision 7 9 9 12 12 ?_
  decide +kernel

theorem step18979 : Forces 13 101 8 [1,0,0,6,0,5,0,4,0,3,7,2] [] Required := by
  refine splitGap ?_ step41771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41772⟩, step41773⟩, True.intro⟩, step41774⟩, True.intro⟩, step41775⟩, True.intro⟩, step41776⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8736 : Forces 13 101 7 [1,0,0,6,0,5,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step18973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18974⟩, step18975⟩, True.intro⟩, step18976⟩, True.intro⟩, step18977⟩, True.intro⟩, step18978⟩, True.intro⟩, step18979⟩, True.intro⟩
  decide +kernel

end Pure13L101
