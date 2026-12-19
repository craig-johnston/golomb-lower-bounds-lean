import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33424 : Forces 13 101 9 [1,3,0,0,6,7,0,0,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step71810 : Forces 13 101 10 [1,3,8,0,6,7,0,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839478a41852082902),(1,p 0x64c5a8ca6990730739468841842082102),(1,p 0x3262d44d34473982908)] ?_
  decide +kernel

theorem step71811 : Forces 13 101 10 [1,3,8,9,6,7,0,0,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c8),(1,p 0x3262d46534c839839ca),(1,p 0x19316a269a239cc)] ?_
  decide +kernel

theorem step130238 : Forces 13 101 11 [1,3,8,0,6,7,9,0,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4659250712830841478a41852082902),(1,p 0x19316a32992838841868841842082102),(1,p 0xc98b5134c841c2908)] ?_
  decide +kernel

theorem step130239 : Forces 13 101 11 [1,3,8,10,6,7,9,0,0,5,0,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step416399 : Forces 13 101 15 [1,3,8,0,6,7,9,10,0,5,0,2] [14] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step416400 : Forces 13 101 15 [1,3,8,14,6,7,9,10,0,5,0,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step416401 : Forces 13 101 15 [1,3,8,0,6,7,9,10,14,5,0,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step416402 : Forces 13 101 15 [1,3,8,0,6,7,9,10,0,5,14,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step373701 : Forces 13 101 14 [1,3,8,0,6,7,9,10,0,5,0,2] [] Required := by
  refine splitGap ?_ step416399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416400⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416401⟩, True.intro⟩, step416402⟩, True.intro⟩
  decide +kernel

theorem step296456 : Forces 13 101 13 [1,3,8,0,6,7,9,10,0,5,0,2] [] Required := by
  refine advance 4 6 ?_ step373701
  decide +kernel

theorem step205343 : Forces 13 101 12 [1,3,8,0,6,7,9,10,0,5,0,2] [] Required := by
  refine advance 0 3 ?_ step296456
  decide +kernel

theorem step130240 : Forces 13 101 11 [1,3,8,0,6,7,9,10,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step205343
  decide +kernel

theorem step130241 : Forces 13 101 11 [1,3,8,0,6,7,9,0,10,5,0,2] [] Required := by
  refine priced 10005 [(556,p 0x19316a18b499290714830941478c41862083102),(2777,p 0x18b5884202108)] ?_
  decide +kernel

theorem step130242 : Forces 13 101 11 [1,3,8,0,6,7,9,0,0,5,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step71812 : Forces 13 101 10 [1,3,8,0,6,7,9,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step130238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130239⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130240⟩, step130241⟩, True.intro⟩, step130242⟩, True.intro⟩
  decide +kernel

theorem step130243 : Forces 13 101 11 [1,3,8,0,6,7,0,9,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step130244 : Forces 13 101 11 [1,3,8,10,6,7,0,9,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step416403 : Forces 13 101 15 [1,3,8,0,6,7,10,9,0,5,0,2] [14] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step416404 : Forces 13 101 15 [1,3,8,14,6,7,10,9,0,5,0,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step416405 : Forces 13 101 15 [1,3,8,0,6,7,10,9,14,5,0,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step416406 : Forces 13 101 15 [1,3,8,0,6,7,10,9,0,5,14,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step373702 : Forces 13 101 14 [1,3,8,0,6,7,10,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step416403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416404⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416405⟩, True.intro⟩, step416406⟩, True.intro⟩
  decide +kernel

theorem step296457 : Forces 13 101 13 [1,3,8,0,6,7,10,9,0,5,0,2] [] Required := by
  refine advance 4 6 ?_ step373702
  decide +kernel

theorem step205344 : Forces 13 101 12 [1,3,8,0,6,7,10,9,0,5,0,2] [] Required := by
  refine advance 0 3 ?_ step296457
  decide +kernel

theorem step130245 : Forces 13 101 11 [1,3,8,0,6,7,10,9,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step205344
  decide +kernel

theorem step130246 : Forces 13 101 11 [1,3,8,0,6,7,0,9,10,5,0,2] [] Required := by
  refine priced 10000 [(714,p 0x19316a18b48c5a0a94730939478c41862083102),(715,p 0xc98b50739c2108),(714,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step130247 : Forces 13 101 11 [1,3,8,0,6,7,0,9,0,5,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step71813 : Forces 13 101 10 [1,3,8,0,6,7,0,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step130243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130244⟩, True.intro⟩, True.intro⟩, step130245⟩, True.intro⟩, step130246⟩, True.intro⟩, step130247⟩, True.intro⟩
  decide +kernel

theorem step130248 : Forces 13 101 11 [1,3,8,0,6,7,0,0,9,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839478a41852082902),(1,p 0x3262d4316926990730739468841842082102),(1,p 0xc98b5134473982908)] ?_
  decide +kernel

theorem step130249 : Forces 13 101 11 [1,3,8,10,6,7,0,0,9,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c8),(1,p 0x19316a18b4934c839839ca),(1,p 0x64c5a89a239cc)] ?_
  decide +kernel

theorem step130250 : Forces 13 101 11 [1,3,8,0,6,7,10,0,9,5,0,2] [] Required := by
  refine priced 10005 [(556,p 0x19316a18b499290714830941478c41862083102),(2777,p 0x18b5884202108)] ?_
  decide +kernel

theorem step130251 : Forces 13 101 11 [1,3,8,0,6,7,0,10,9,5,0,2] [] Required := by
  refine priced 10000 [(714,p 0x19316a18b48c5a0a94730939478c41862083102),(715,p 0xc98b50739c2108),(714,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step130252 : Forces 13 101 11 [1,3,8,0,6,7,0,0,9,5,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step71814 : Forces 13 101 10 [1,3,8,0,6,7,0,0,9,5,0,2] [] Required := by
  refine splitGap ?_ step130248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130249⟩, True.intro⟩, True.intro⟩, step130250⟩, step130251⟩, True.intro⟩, True.intro⟩, step130252⟩, True.intro⟩
  decide +kernel

theorem step71815 : Forces 13 101 10 [1,3,8,0,6,7,0,0,0,5,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step33425 : Forces 13 101 9 [1,3,8,0,6,7,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step71810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71811⟩, True.intro⟩, True.intro⟩, step71812⟩, step71813⟩, step71814⟩, True.intro⟩, step71815⟩, True.intro⟩
  decide +kernel

theorem step71816 : Forces 13 101 10 [1,3,0,8,6,7,0,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c82c518828c2),(1,p 0x3262d46534c839839ca24418820c2),(1,p 0x19316a269a239cc1c318818c2)] ?_
  decide +kernel

theorem step71817 : Forces 13 101 10 [1,3,9,8,6,7,0,0,0,5,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step130253 : Forces 13 101 11 [1,3,0,8,6,7,9,0,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step130254 : Forces 13 101 11 [1,3,10,8,6,7,9,0,0,5,0,2] [] Required := by
  refine collision 0 4 4 7 22 ?_
  decide +kernel

theorem step205345 : Forces 13 101 12 [1,3,0,8,6,7,9,10,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step205346 : Forces 13 101 12 [1,3,11,8,6,7,9,10,0,5,0,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step205347 : Forces 13 101 12 [1,3,0,8,6,7,9,10,11,5,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step205348 : Forces 13 101 12 [1,3,0,8,6,7,9,10,0,5,11,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step130255 : Forces 13 101 11 [1,3,0,8,6,7,9,10,0,5,0,2] [] Required := by
  refine splitGap ?_ step205345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205346⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205347⟩, True.intro⟩, step205348⟩, True.intro⟩
  decide +kernel

theorem step205349 : Forces 13 101 12 [1,3,0,8,6,7,9,0,10,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step205350 : Forces 13 101 12 [1,3,11,8,6,7,9,0,10,5,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step205351 : Forces 13 101 12 [1,3,0,8,6,7,9,11,10,5,0,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step205352 : Forces 13 101 12 [1,3,0,8,6,7,9,0,10,5,11,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step130256 : Forces 13 101 11 [1,3,0,8,6,7,9,0,10,5,0,2] [] Required := by
  refine splitGap ?_ step205349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205350⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205351⟩, True.intro⟩, True.intro⟩, step205352⟩, True.intro⟩
  decide +kernel

theorem step130257 : Forces 13 101 11 [1,3,0,8,6,7,9,0,0,5,10,2] [] Required := by
  refine priced 10000 [(3333,p 0xaa2420e1c318818c2),(3334,p 0x264210)] ?_
  decide +kernel

theorem step71818 : Forces 13 101 10 [1,3,0,8,6,7,9,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step130253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130254⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130255⟩, step130256⟩, True.intro⟩, step130257⟩, True.intro⟩
  decide +kernel

theorem step130258 : Forces 13 101 11 [1,3,0,8,6,7,0,9,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step130259 : Forces 13 101 11 [1,3,10,8,6,7,0,9,0,5,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step205353 : Forces 13 101 12 [1,3,0,8,6,7,10,9,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step205354 : Forces 13 101 12 [1,3,11,8,6,7,10,9,0,5,0,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step205355 : Forces 13 101 12 [1,3,0,8,6,7,10,9,11,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d02c518828c2),(1,p 0x64c5a862d224418820c2),(1,p 0x3262d41c318818c2)] ?_
  decide +kernel

theorem step205356 : Forces 13 101 12 [1,3,0,8,6,7,10,9,0,5,11,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step130260 : Forces 13 101 11 [1,3,0,8,6,7,10,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step205353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205354⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205355⟩, True.intro⟩, step205356⟩, True.intro⟩
  decide +kernel

theorem step205357 : Forces 13 101 12 [1,3,0,8,6,7,0,9,10,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0992730839439c82c518828c2),(1,p 0x64c5a862d24c839839ca24418820c2),(1,p 0x19316a2239cc1c318818c2)] ?_
  decide +kernel

theorem step205358 : Forces 13 101 12 [1,3,11,8,6,7,0,9,10,5,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step205359 : Forces 13 101 12 [1,3,0,8,6,7,11,9,10,5,0,2] [] Required := by
  refine collision 4 7 7 10 24 ?_
  decide +kernel

theorem step205360 : Forces 13 101 12 [1,3,0,8,6,7,0,9,10,5,11,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step130261 : Forces 13 101 11 [1,3,0,8,6,7,0,9,10,5,0,2] [] Required := by
  refine splitGap ?_ step205357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205358⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205359⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205360⟩, True.intro⟩
  decide +kernel

theorem step205361 : Forces 13 101 12 [1,3,0,8,6,7,0,9,0,5,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step205362 : Forces 13 101 12 [1,3,11,8,6,7,0,9,0,5,10,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step446171 : Forces 13 101 17 [1,3,0,8,6,7,11,9,0,5,10,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step446172 : Forces 13 101 17 [1,3,16,8,6,7,11,9,0,5,10,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step446173 : Forces 13 101 17 [1,3,0,8,6,7,11,9,16,5,10,2] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step437337 : Forces 13 101 16 [1,3,0,8,6,7,11,9,0,5,10,2] [] Required := by
  refine splitGap ?_ step446171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446172⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446173⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416407 : Forces 13 101 15 [1,3,0,8,6,7,11,9,0,5,10,2] [] Required := by
  refine advance 9 11 ?_ step437337
  decide +kernel

theorem step373703 : Forces 13 101 14 [1,3,0,8,6,7,11,9,0,5,10,2] [] Required := by
  refine advance 3 5 ?_ step416407
  decide +kernel

theorem step296458 : Forces 13 101 13 [1,3,0,8,6,7,11,9,0,5,10,2] [] Required := by
  refine advance 4 6 ?_ step373703
  decide +kernel

theorem step205363 : Forces 13 101 12 [1,3,0,8,6,7,11,9,0,5,10,2] [] Required := by
  refine advance 10 12 ?_ step296458
  decide +kernel

theorem step450619 : Forces 13 101 19 [1,3,0,8,6,7,0,9,11,5,10,2] [18] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step450620 : Forces 13 101 19 [1,3,18,8,6,7,0,9,11,5,10,2] [] Required := by
  refine collision 2 4 8 11 26 ?_
  decide +kernel

theorem step450621 : Forces 13 101 19 [1,3,0,8,6,7,18,9,11,5,10,2] [] Required := by
  refine collision 5 7 7 10 25 ?_
  decide +kernel

theorem step449725 : Forces 13 101 18 [1,3,0,8,6,7,0,9,11,5,10,2] [] Required := by
  refine splitGap ?_ step450619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450620⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step446174 : Forces 13 101 17 [1,3,0,8,6,7,0,9,11,5,10,2] [] Required := by
  refine advance 9 12 ?_ step449725
  decide +kernel

theorem step437338 : Forces 13 101 16 [1,3,0,8,6,7,0,9,11,5,10,2] [] Required := by
  refine advance 8 10 ?_ step446174
  decide +kernel

theorem step416408 : Forces 13 101 15 [1,3,0,8,6,7,0,9,11,5,10,2] [] Required := by
  refine advance 9 11 ?_ step437338
  decide +kernel

theorem step373704 : Forces 13 101 14 [1,3,0,8,6,7,0,9,11,5,10,2] [] Required := by
  refine advance 3 5 ?_ step416408
  decide +kernel

theorem step296459 : Forces 13 101 13 [1,3,0,8,6,7,0,9,11,5,10,2] [] Required := by
  refine advance 4 6 ?_ step373704
  decide +kernel

theorem step205364 : Forces 13 101 12 [1,3,0,8,6,7,0,9,11,5,10,2] [] Required := by
  refine advance 10 12 ?_ step296459
  decide +kernel

theorem step130262 : Forces 13 101 11 [1,3,0,8,6,7,0,9,0,5,10,2] [] Required := by
  refine splitGap ?_ step205361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205362⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205363⟩, True.intro⟩, step205364⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71819 : Forces 13 101 10 [1,3,0,8,6,7,0,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step130258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130259⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130260⟩, True.intro⟩, step130261⟩, True.intro⟩, step130262⟩, True.intro⟩
  decide +kernel

theorem step71820 : Forces 13 101 10 [1,3,0,8,6,7,0,0,9,5,0,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step71821 : Forces 13 101 10 [1,3,0,8,6,7,0,0,0,5,9,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step33426 : Forces 13 101 9 [1,3,0,8,6,7,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step71816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71817⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71818⟩, step71819⟩, step71820⟩, True.intro⟩, step71821⟩, True.intro⟩
  decide +kernel

theorem step71822 : Forces 13 101 10 [1,3,0,0,6,7,8,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e250610828f2c518828c2),(1,p 0x3262d4653250710830d24418820c2),(1,p 0x19316a26990838b1c318818c2)] ?_
  decide +kernel

theorem step71823 : Forces 13 101 10 [1,3,9,0,6,7,8,0,0,5,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step71824 : Forces 13 101 10 [1,3,0,9,6,7,8,0,0,5,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step130263 : Forces 13 101 11 [1,3,0,0,6,7,8,9,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step130264 : Forces 13 101 11 [1,3,10,0,6,7,8,9,0,5,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step130265 : Forces 13 101 11 [1,3,0,10,6,7,8,9,0,5,0,2] [] Required := by
  refine priced 10003 [(417,p 0xc98b519312814938a4984a4a34618830c2),(1250,p 0x19316a2a4a501c318818c2),(416,p 0x64c5a852521c318818c2)] ?_
  decide +kernel

theorem step130266 : Forces 13 101 11 [1,3,0,0,6,7,8,9,10,5,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step130267 : Forces 13 101 11 [1,3,0,0,6,7,8,9,0,5,10,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step71825 : Forces 13 101 10 [1,3,0,0,6,7,8,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step130263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130264⟩, step130265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130266⟩, True.intro⟩, step130267⟩, True.intro⟩
  decide +kernel

theorem step130268 : Forces 13 101 11 [1,3,0,0,6,7,8,0,9,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step130269 : Forces 13 101 11 [1,3,10,0,6,7,8,0,9,5,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step205365 : Forces 13 101 12 [1,3,0,10,6,7,8,0,9,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step205366 : Forces 13 101 12 [1,3,11,10,6,7,8,0,9,5,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step205367 : Forces 13 101 12 [1,3,0,10,6,7,8,11,9,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d02c518828c2),(1,p 0x64c5a862d224418820c2),(1,p 0x3262d41c318818c2)] ?_
  decide +kernel

theorem step205368 : Forces 13 101 12 [1,3,0,10,6,7,8,0,9,5,11,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step130270 : Forces 13 101 11 [1,3,0,10,6,7,8,0,9,5,0,2] [] Required := by
  refine splitGap ?_ step205365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205366⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205367⟩, True.intro⟩, True.intro⟩, step205368⟩, True.intro⟩
  decide +kernel

theorem step130271 : Forces 13 101 11 [1,3,0,0,6,7,8,10,9,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step130272 : Forces 13 101 11 [1,3,0,0,6,7,8,0,9,5,10,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step71826 : Forces 13 101 10 [1,3,0,0,6,7,8,0,9,5,0,2] [] Required := by
  refine splitGap ?_ step130268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130269⟩, step130270⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130271⟩, True.intro⟩, True.intro⟩, step130272⟩, True.intro⟩
  decide +kernel

theorem step71827 : Forces 13 101 10 [1,3,0,0,6,7,8,0,0,5,9,2] [] Required := by
  refine priced 4 [(1,p 0x2a890838b1c318818c2),(1,p 0x55121071618c6)] ?_
  decide +kernel

theorem step33427 : Forces 13 101 9 [1,3,0,0,6,7,8,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step71822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71823⟩, step71824⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71825⟩, step71826⟩, True.intro⟩, step71827⟩, True.intro⟩
  decide +kernel

theorem step71828 : Forces 13 101 10 [1,3,0,0,6,7,0,8,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step71829 : Forces 13 101 10 [1,3,9,0,6,7,0,8,0,5,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step130273 : Forces 13 101 11 [1,3,0,9,6,7,0,8,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step130274 : Forces 13 101 11 [1,3,10,9,6,7,0,8,0,5,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step205369 : Forces 13 101 12 [1,3,0,9,6,7,10,8,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step205370 : Forces 13 101 12 [1,3,11,9,6,7,10,8,0,5,0,2] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step205371 : Forces 13 101 12 [1,3,0,9,6,7,10,8,11,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d02c518828c2),(1,p 0x64c5a862d224418820c2),(1,p 0x3262d41c318818c2)] ?_
  decide +kernel

theorem step205372 : Forces 13 101 12 [1,3,0,9,6,7,10,8,0,5,11,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step130275 : Forces 13 101 11 [1,3,0,9,6,7,10,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step205369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205370⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205371⟩, True.intro⟩, step205372⟩, True.intro⟩
  decide +kernel

theorem step130276 : Forces 13 101 11 [1,3,0,9,6,7,0,8,10,5,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step130277 : Forces 13 101 11 [1,3,0,9,6,7,0,8,0,5,10,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step71830 : Forces 13 101 10 [1,3,0,9,6,7,0,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step130273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130274⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130275⟩, True.intro⟩, step130276⟩, True.intro⟩, step130277⟩, True.intro⟩
  decide +kernel

theorem step130278 : Forces 13 101 11 [1,3,0,0,6,7,9,8,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step130279 : Forces 13 101 11 [1,3,10,0,6,7,9,8,0,5,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step130280 : Forces 13 101 11 [1,3,0,10,6,7,9,8,0,5,0,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step130281 : Forces 13 101 11 [1,3,0,0,6,7,9,8,10,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step130282 : Forces 13 101 11 [1,3,0,0,6,7,9,8,0,5,10,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step71831 : Forces 13 101 10 [1,3,0,0,6,7,9,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step130278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130279⟩, step130280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130281⟩, True.intro⟩, step130282⟩, True.intro⟩
  decide +kernel

theorem step130283 : Forces 13 101 11 [1,3,0,0,6,7,0,8,9,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step130284 : Forces 13 101 11 [1,3,10,0,6,7,0,8,9,5,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step205373 : Forces 13 101 12 [1,3,0,10,6,7,0,8,9,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0992730839439c82c518828c2),(1,p 0x64c5a862d24c839839ca24418820c2),(1,p 0x19316a2239cc1c318818c2)] ?_
  decide +kernel

theorem step205374 : Forces 13 101 12 [1,3,11,10,6,7,0,8,9,5,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step205375 : Forces 13 101 12 [1,3,0,10,6,7,11,8,9,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d02c518828c2),(1,p 0x64c5a862d224418820c2),(1,p 0x3262d41c318818c2)] ?_
  decide +kernel

theorem step205376 : Forces 13 101 12 [1,3,0,10,6,7,0,8,9,5,11,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step130285 : Forces 13 101 11 [1,3,0,10,6,7,0,8,9,5,0,2] [] Required := by
  refine splitGap ?_ step205373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205374⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205375⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205376⟩, True.intro⟩
  decide +kernel

theorem step130286 : Forces 13 101 11 [1,3,0,0,6,7,10,8,9,5,0,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step130287 : Forces 13 101 11 [1,3,0,0,6,7,0,8,9,5,10,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step71832 : Forces 13 101 10 [1,3,0,0,6,7,0,8,9,5,0,2] [] Required := by
  refine splitGap ?_ step130283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130284⟩, step130285⟩, True.intro⟩, True.intro⟩, step130286⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130287⟩, True.intro⟩
  decide +kernel

theorem step130288 : Forces 13 101 11 [1,3,0,0,6,7,0,8,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step130289 : Forces 13 101 11 [1,3,10,0,6,7,0,8,0,5,9,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step130290 : Forces 13 101 11 [1,3,0,10,6,7,0,8,0,5,9,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step296460 : Forces 13 101 13 [1,3,0,0,6,7,10,8,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step296461 : Forces 13 101 13 [1,3,12,0,6,7,10,8,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step296462 : Forces 13 101 13 [1,3,0,12,6,7,10,8,0,5,9,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step296463 : Forces 13 101 13 [1,3,0,0,6,7,10,8,12,5,9,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step205377 : Forces 13 101 12 [1,3,0,0,6,7,10,8,0,5,9,2] [] Required := by
  refine splitGap ?_ step296460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296461⟩, step296462⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130291 : Forces 13 101 11 [1,3,0,0,6,7,10,8,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step205377
  decide +kernel

theorem step130292 : Forces 13 101 11 [1,3,0,0,6,7,0,8,10,5,9,2] [] Required := by
  refine priced 4 [(1,p 0x88e730b1c318818c2),(1,p 0x1ce71618c6)] ?_
  decide +kernel

theorem step71833 : Forces 13 101 10 [1,3,0,0,6,7,0,8,0,5,9,2] [] Required := by
  refine splitGap ?_ step130288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130289⟩, step130290⟩, True.intro⟩, True.intro⟩, step130291⟩, True.intro⟩, step130292⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33428 : Forces 13 101 9 [1,3,0,0,6,7,0,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step71828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71829⟩, step71830⟩, True.intro⟩, True.intro⟩, step71831⟩, True.intro⟩, step71832⟩, True.intro⟩, step71833⟩, True.intro⟩
  decide +kernel

theorem step33429 : Forces 13 101 9 [1,3,0,0,6,7,0,0,8,5,0,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step33430 : Forces 13 101 9 [1,3,0,0,6,7,0,0,0,5,8,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step14718 : Forces 13 101 8 [1,3,0,0,6,7,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step33424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33425⟩, step33426⟩, True.intro⟩, True.intro⟩, step33427⟩, step33428⟩, step33429⟩, True.intro⟩, step33430⟩, True.intro⟩
  decide +kernel

end Pure13L101
