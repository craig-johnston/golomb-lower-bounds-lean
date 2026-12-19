import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step149481 : Forces 13 101 11 [1,6,0,0,4,9,0,8,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step228050 : Forces 13 101 12 [1,6,10,0,4,9,0,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step228051 : Forces 13 101 12 [1,6,10,11,4,9,0,8,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x1964c4a0992730839439c8),(834,p 0x65325282239cc)] ?_
  decide +kernel

theorem step321413 : Forces 13 101 13 [1,6,10,0,4,9,11,8,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step321414 : Forces 13 101 13 [1,6,10,12,4,9,11,8,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step321415 : Forces 13 101 13 [1,6,10,0,4,9,11,8,12,0,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step321416 : Forces 13 101 13 [1,6,10,0,4,9,11,8,0,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step228052 : Forces 13 101 12 [1,6,10,0,4,9,11,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step321413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321414⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321415⟩, step321416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321417 : Forces 13 101 13 [1,6,10,0,4,9,0,8,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step321418 : Forces 13 101 13 [1,6,10,12,4,9,0,8,11,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step425488 : Forces 13 101 15 [1,6,10,0,4,9,12,8,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step425489 : Forces 13 101 15 [1,6,10,14,4,9,12,8,11,0,3,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step425490 : Forces 13 101 15 [1,6,10,0,4,9,12,8,11,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step389202 : Forces 13 101 14 [1,6,10,0,4,9,12,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step425488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step425489⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321419 : Forces 13 101 13 [1,6,10,0,4,9,12,8,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step389202
  decide +kernel

theorem step321420 : Forces 13 101 13 [1,6,10,0,4,9,0,8,11,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step228053 : Forces 13 101 12 [1,6,10,0,4,9,0,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step321417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321418⟩, True.intro⟩, True.intro⟩, step321419⟩, True.intro⟩, True.intro⟩, step321420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228054 : Forces 13 101 12 [1,6,10,0,4,9,0,8,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step149482 : Forces 13 101 11 [1,6,10,0,4,9,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step228050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228051⟩, True.intro⟩, True.intro⟩, step228052⟩, True.intro⟩, step228053⟩, step228054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228055 : Forces 13 101 12 [1,6,0,10,4,9,0,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step228056 : Forces 13 101 12 [1,6,11,10,4,9,0,8,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step321421 : Forces 13 101 13 [1,6,0,10,4,9,11,8,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step321422 : Forces 13 101 13 [1,6,12,10,4,9,11,8,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step321423 : Forces 13 101 13 [1,6,0,10,4,9,11,8,12,0,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step448515 : Forces 13 101 17 [1,6,0,10,4,9,11,8,0,12,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448516 : Forces 13 101 17 [1,6,16,10,4,9,11,8,0,12,3,2] [] Required := by
  refine collision 1 4 4 8 32 ?_
  decide +kernel

theorem step448517 : Forces 13 101 17 [1,6,0,10,4,9,11,8,16,12,3,2] [] Required := by
  refine collision 5 8 8 10 28 ?_
  decide +kernel

theorem step441961 : Forces 13 101 16 [1,6,0,10,4,9,11,8,0,12,3,2] [] Required := by
  refine splitGap ?_ step448515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448517⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425491 : Forces 13 101 15 [1,6,0,10,4,9,11,8,0,12,3,2] [] Required := by
  refine advance 9 11 ?_ step441961
  decide +kernel

theorem step389203 : Forces 13 101 14 [1,6,0,10,4,9,11,8,0,12,3,2] [] Required := by
  refine advance 3 5 ?_ step425491
  decide +kernel

theorem step321424 : Forces 13 101 13 [1,6,0,10,4,9,11,8,0,12,3,2] [] Required := by
  refine advance 4 6 ?_ step389203
  decide +kernel

theorem step228057 : Forces 13 101 12 [1,6,0,10,4,9,11,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step321421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321422⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321423⟩, step321424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321425 : Forces 13 101 13 [1,6,0,10,4,9,0,8,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step321426 : Forces 13 101 13 [1,6,12,10,4,9,0,8,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step441962 : Forces 13 101 16 [1,6,0,10,4,9,12,8,11,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step441963 : Forces 13 101 16 [1,6,15,10,4,9,12,8,11,0,3,2] [] Required := by
  refine collision 1 4 6 9 31 ?_
  decide +kernel

theorem step441964 : Forces 13 101 16 [1,6,0,10,4,9,12,8,11,15,3,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step425492 : Forces 13 101 15 [1,6,0,10,4,9,12,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step441962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441963⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389204 : Forces 13 101 14 [1,6,0,10,4,9,12,8,11,0,3,2] [] Required := by
  refine advance 3 5 ?_ step425492
  decide +kernel

theorem step321427 : Forces 13 101 13 [1,6,0,10,4,9,12,8,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step389204
  decide +kernel

theorem step321428 : Forces 13 101 13 [1,6,0,10,4,9,0,8,11,12,3,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step228058 : Forces 13 101 12 [1,6,0,10,4,9,0,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step321425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321426⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321427⟩, True.intro⟩, True.intro⟩, step321428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228059 : Forces 13 101 12 [1,6,0,10,4,9,0,8,0,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step149483 : Forces 13 101 11 [1,6,0,10,4,9,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step228055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228056⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228057⟩, True.intro⟩, step228058⟩, step228059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228060 : Forces 13 101 12 [1,6,0,0,4,9,10,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step228061 : Forces 13 101 12 [1,6,11,0,4,9,10,8,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step321429 : Forces 13 101 13 [1,6,0,11,4,9,10,8,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step321430 : Forces 13 101 13 [1,6,12,11,4,9,10,8,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step425493 : Forces 13 101 15 [1,6,0,11,4,9,10,8,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425494 : Forces 13 101 15 [1,6,14,11,4,9,10,8,12,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step425495 : Forces 13 101 15 [1,6,0,11,4,9,10,8,12,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step389205 : Forces 13 101 14 [1,6,0,11,4,9,10,8,12,0,3,2] [] Required := by
  refine splitGap ?_ step425493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425494⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321431 : Forces 13 101 13 [1,6,0,11,4,9,10,8,12,0,3,2] [] Required := by
  refine advance 4 6 ?_ step389205
  decide +kernel

theorem step321432 : Forces 13 101 13 [1,6,0,11,4,9,10,8,0,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step228062 : Forces 13 101 12 [1,6,0,11,4,9,10,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step321429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321430⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321431⟩, step321432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228063 : Forces 13 101 12 [1,6,0,0,4,9,10,8,11,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step321433 : Forces 13 101 13 [1,6,0,0,4,9,10,8,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step321434 : Forces 13 101 13 [1,6,12,0,4,9,10,8,0,11,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step321435 : Forces 13 101 13 [1,6,0,12,4,9,10,8,0,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step321436 : Forces 13 101 13 [1,6,0,0,4,9,10,8,12,11,3,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step228064 : Forces 13 101 12 [1,6,0,0,4,9,10,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step321433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321434⟩, step321435⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321436⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149484 : Forces 13 101 11 [1,6,0,0,4,9,10,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step228060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228061⟩, step228062⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228063⟩, step228064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228065 : Forces 13 101 12 [1,6,0,0,4,9,0,8,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step228066 : Forces 13 101 12 [1,6,11,0,4,9,0,8,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step321437 : Forces 13 101 13 [1,6,0,11,4,9,0,8,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step321438 : Forces 13 101 13 [1,6,12,11,4,9,0,8,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step425496 : Forces 13 101 15 [1,6,0,11,4,9,12,8,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425497 : Forces 13 101 15 [1,6,14,11,4,9,12,8,10,0,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step425498 : Forces 13 101 15 [1,6,0,11,4,9,12,8,10,14,3,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step389206 : Forces 13 101 14 [1,6,0,11,4,9,12,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step425496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425497⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321439 : Forces 13 101 13 [1,6,0,11,4,9,12,8,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step389206
  decide +kernel

theorem step321440 : Forces 13 101 13 [1,6,0,11,4,9,0,8,10,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step228067 : Forces 13 101 12 [1,6,0,11,4,9,0,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step321437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321438⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321439⟩, True.intro⟩, True.intro⟩, step321440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321441 : Forces 13 101 13 [1,6,0,0,4,9,11,8,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step321442 : Forces 13 101 13 [1,6,12,0,4,9,11,8,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step425499 : Forces 13 101 15 [1,6,0,12,4,9,11,8,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425500 : Forces 13 101 15 [1,6,14,12,4,9,11,8,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step425501 : Forces 13 101 15 [1,6,0,12,4,9,11,8,10,14,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step389207 : Forces 13 101 14 [1,6,0,12,4,9,11,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step425499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425500⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321443 : Forces 13 101 13 [1,6,0,12,4,9,11,8,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step389207
  decide +kernel

theorem step425502 : Forces 13 101 15 [1,6,0,0,4,9,11,8,10,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step425503 : Forces 13 101 15 [1,6,14,0,4,9,11,8,10,12,3,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step425504 : Forces 13 101 15 [1,6,0,14,4,9,11,8,10,12,3,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step389208 : Forces 13 101 14 [1,6,0,0,4,9,11,8,10,12,3,2] [] Required := by
  refine splitGap ?_ step425502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425503⟩, step425504⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321444 : Forces 13 101 13 [1,6,0,0,4,9,11,8,10,12,3,2] [] Required := by
  refine advance 4 6 ?_ step389208
  decide +kernel

theorem step228068 : Forces 13 101 12 [1,6,0,0,4,9,11,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step321441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321442⟩, step321443⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321445 : Forces 13 101 13 [1,6,0,0,4,9,0,8,10,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step321446 : Forces 13 101 13 [1,6,12,0,4,9,0,8,10,11,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step321447 : Forces 13 101 13 [1,6,0,12,4,9,0,8,10,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step321448 : Forces 13 101 13 [1,6,0,0,4,9,12,8,10,11,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step228069 : Forces 13 101 12 [1,6,0,0,4,9,0,8,10,11,3,2] [] Required := by
  refine splitGap ?_ step321445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321446⟩, step321447⟩, True.intro⟩, True.intro⟩, step321448⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149485 : Forces 13 101 11 [1,6,0,0,4,9,0,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step228065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228066⟩, step228067⟩, True.intro⟩, True.intro⟩, step228068⟩, True.intro⟩, True.intro⟩, step228069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149486 : Forces 13 101 11 [1,6,0,0,4,9,0,8,0,10,3,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step87511 : Forces 13 101 10 [1,6,0,0,4,9,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step149481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149482⟩, step149483⟩, True.intro⟩, True.intro⟩, step149484⟩, True.intro⟩, step149485⟩, step149486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149487 : Forces 13 101 11 [1,6,0,0,4,0,9,8,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step149488 : Forces 13 101 11 [1,6,10,0,4,0,9,8,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step228070 : Forces 13 101 12 [1,6,0,10,4,0,9,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step228071 : Forces 13 101 12 [1,6,11,10,4,0,9,8,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step321449 : Forces 13 101 13 [1,6,0,10,4,11,9,8,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step321450 : Forces 13 101 13 [1,6,12,10,4,11,9,8,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step321451 : Forces 13 101 13 [1,6,0,10,4,11,9,8,12,0,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step321452 : Forces 13 101 13 [1,6,0,10,4,11,9,8,0,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step228072 : Forces 13 101 12 [1,6,0,10,4,11,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step321449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321450⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321451⟩, step321452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321453 : Forces 13 101 13 [1,6,0,10,4,0,9,8,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step321454 : Forces 13 101 13 [1,6,12,10,4,0,9,8,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step389209 : Forces 13 101 14 [1,6,0,10,4,12,9,8,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step389210 : Forces 13 101 14 [1,6,13,10,4,12,9,8,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step389211 : Forces 13 101 14 [1,6,0,10,4,12,9,8,11,13,3,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step321455 : Forces 13 101 13 [1,6,0,10,4,12,9,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step389209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389210⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321456 : Forces 13 101 13 [1,6,0,10,4,0,9,8,11,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step228073 : Forces 13 101 12 [1,6,0,10,4,0,9,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step321453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321454⟩, True.intro⟩, True.intro⟩, step321455⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228074 : Forces 13 101 12 [1,6,0,10,4,0,9,8,0,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step149489 : Forces 13 101 11 [1,6,0,10,4,0,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step228070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228071⟩, True.intro⟩, True.intro⟩, step228072⟩, True.intro⟩, True.intro⟩, step228073⟩, step228074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228075 : Forces 13 101 12 [1,6,0,0,4,10,9,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step228076 : Forces 13 101 12 [1,6,11,0,4,10,9,8,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step321457 : Forces 13 101 13 [1,6,0,11,4,10,9,8,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step321458 : Forces 13 101 13 [1,6,12,11,4,10,9,8,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step389212 : Forces 13 101 14 [1,6,0,11,4,10,9,8,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step389213 : Forces 13 101 14 [1,6,13,11,4,10,9,8,12,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step389214 : Forces 13 101 14 [1,6,0,11,4,10,9,8,12,13,3,2] [] Required := by
  refine collision 3 6 8 10 25 ?_
  decide +kernel

theorem step321459 : Forces 13 101 13 [1,6,0,11,4,10,9,8,12,0,3,2] [] Required := by
  refine splitGap ?_ step389212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321460 : Forces 13 101 13 [1,6,0,11,4,10,9,8,0,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step228077 : Forces 13 101 12 [1,6,0,11,4,10,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step321457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321458⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321459⟩, step321460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228078 : Forces 13 101 12 [1,6,0,0,4,10,9,8,11,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step228079 : Forces 13 101 12 [1,6,0,0,4,10,9,8,0,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step149490 : Forces 13 101 11 [1,6,0,0,4,10,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step228075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228076⟩, step228077⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228078⟩, step228079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228080 : Forces 13 101 12 [1,6,0,0,4,0,9,8,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step228081 : Forces 13 101 12 [1,6,11,0,4,0,9,8,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step321461 : Forces 13 101 13 [1,6,0,11,4,0,9,8,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step321462 : Forces 13 101 13 [1,6,12,11,4,0,9,8,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step321463 : Forces 13 101 13 [1,6,0,11,4,12,9,8,10,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step321464 : Forces 13 101 13 [1,6,0,11,4,0,9,8,10,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step228082 : Forces 13 101 12 [1,6,0,11,4,0,9,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step321461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321462⟩, True.intro⟩, True.intro⟩, step321463⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321465 : Forces 13 101 13 [1,6,0,0,4,11,9,8,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step321466 : Forces 13 101 13 [1,6,12,0,4,11,9,8,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step321467 : Forces 13 101 13 [1,6,0,12,4,11,9,8,10,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step321468 : Forces 13 101 13 [1,6,0,0,4,11,9,8,10,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step228083 : Forces 13 101 12 [1,6,0,0,4,11,9,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step321465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321466⟩, step321467⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321469 : Forces 13 101 13 [1,6,0,0,4,0,9,8,10,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step321470 : Forces 13 101 13 [1,6,12,0,4,0,9,8,10,11,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step321471 : Forces 13 101 13 [1,6,0,12,4,0,9,8,10,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step321472 : Forces 13 101 13 [1,6,0,0,4,12,9,8,10,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step228084 : Forces 13 101 12 [1,6,0,0,4,0,9,8,10,11,3,2] [] Required := by
  refine splitGap ?_ step321469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321470⟩, step321471⟩, True.intro⟩, step321472⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149491 : Forces 13 101 11 [1,6,0,0,4,0,9,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step228080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228081⟩, step228082⟩, True.intro⟩, step228083⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228085 : Forces 13 101 12 [1,6,0,0,4,0,9,8,0,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step228086 : Forces 13 101 12 [1,6,11,0,4,0,9,8,0,10,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step228087 : Forces 13 101 12 [1,6,0,11,4,0,9,8,0,10,3,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step228088 : Forces 13 101 12 [1,6,0,0,4,11,9,8,0,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step321473 : Forces 13 101 13 [1,6,0,0,4,0,9,8,11,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step321474 : Forces 13 101 13 [1,6,12,0,4,0,9,8,11,10,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step425505 : Forces 13 101 15 [1,6,0,12,4,0,9,8,11,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step425506 : Forces 13 101 15 [1,6,14,12,4,0,9,8,11,10,3,2] [] Required := by
  refine collision 2 4 8 12 26 ?_
  decide +kernel

theorem step451010 : Forces 13 101 21 [1,6,0,12,4,14,9,8,11,10,3,2] [20] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step451011 : Forces 13 101 21 [1,6,20,12,4,14,9,8,11,10,3,2] [] Required := by
  refine collision 1 3 8 12 26 ?_
  decide +kernel

theorem step450980 : Forces 13 101 20 [1,6,0,12,4,14,9,8,11,10,3,2] [] Required := by
  refine splitGap ?_ step451010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step451011⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step450832 : Forces 13 101 19 [1,6,0,12,4,14,9,8,11,10,3,2] [] Required := by
  refine advance 7 9 ?_ step450980
  decide +kernel

theorem step450348 : Forces 13 101 18 [1,6,0,12,4,14,9,8,11,10,3,2] [] Required := by
  refine advance 4 6 ?_ step450832
  decide +kernel

theorem step448518 : Forces 13 101 17 [1,6,0,12,4,14,9,8,11,10,3,2] [] Required := by
  refine advance 6 8 ?_ step450348
  decide +kernel

theorem step441965 : Forces 13 101 16 [1,6,0,12,4,14,9,8,11,10,3,2] [] Required := by
  refine advance 3 5 ?_ step448518
  decide +kernel

theorem step425507 : Forces 13 101 15 [1,6,0,12,4,14,9,8,11,10,3,2] [] Required := by
  refine advance 9 12 ?_ step441965
  decide +kernel

theorem step389215 : Forces 13 101 14 [1,6,0,12,4,0,9,8,11,10,3,2] [] Required := by
  refine splitGap ?_ step425505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425506⟩, True.intro⟩, True.intro⟩, step425507⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321475 : Forces 13 101 13 [1,6,0,12,4,0,9,8,11,10,3,2] [] Required := by
  refine advance 9 11 ?_ step389215
  decide +kernel

theorem step321476 : Forces 13 101 13 [1,6,0,0,4,12,9,8,11,10,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step228089 : Forces 13 101 12 [1,6,0,0,4,0,9,8,11,10,3,2] [] Required := by
  refine splitGap ?_ step321473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321474⟩, step321475⟩, True.intro⟩, step321476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149492 : Forces 13 101 11 [1,6,0,0,4,0,9,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step228085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228086⟩, step228087⟩, True.intro⟩, step228088⟩, True.intro⟩, True.intro⟩, step228089⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87512 : Forces 13 101 10 [1,6,0,0,4,0,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step149487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149488⟩, step149489⟩, True.intro⟩, step149490⟩, True.intro⟩, True.intro⟩, step149491⟩, step149492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149493 : Forces 13 101 11 [1,6,0,0,4,0,0,8,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step149494 : Forces 13 101 11 [1,6,10,0,4,0,0,8,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step228090 : Forces 13 101 12 [1,6,0,10,4,0,0,8,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step228091 : Forces 13 101 12 [1,6,11,10,4,0,0,8,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step321477 : Forces 13 101 13 [1,6,0,10,4,11,0,8,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step321478 : Forces 13 101 13 [1,6,12,10,4,11,0,8,9,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step389216 : Forces 13 101 14 [1,6,0,10,4,11,12,8,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step389217 : Forces 13 101 14 [1,6,13,10,4,11,12,8,9,0,3,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step389218 : Forces 13 101 14 [1,6,0,10,4,11,12,8,9,13,3,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step321479 : Forces 13 101 13 [1,6,0,10,4,11,12,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step389216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389217⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321480 : Forces 13 101 13 [1,6,0,10,4,11,0,8,9,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step228092 : Forces 13 101 12 [1,6,0,10,4,11,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step321477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321478⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321479⟩, True.intro⟩, True.intro⟩, step321480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321481 : Forces 13 101 13 [1,6,0,10,4,0,11,8,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step321482 : Forces 13 101 13 [1,6,12,10,4,0,11,8,9,0,3,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step389219 : Forces 13 101 14 [1,6,0,10,4,12,11,8,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step389220 : Forces 13 101 14 [1,6,13,10,4,12,11,8,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step389221 : Forces 13 101 14 [1,6,0,10,4,12,11,8,9,13,3,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step321483 : Forces 13 101 13 [1,6,0,10,4,12,11,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step389219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389220⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321484 : Forces 13 101 13 [1,6,0,10,4,0,11,8,9,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step228093 : Forces 13 101 12 [1,6,0,10,4,0,11,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step321481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321482⟩, True.intro⟩, True.intro⟩, step321483⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228094 : Forces 13 101 12 [1,6,0,10,4,0,0,8,9,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step149495 : Forces 13 101 11 [1,6,0,10,4,0,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step228090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228091⟩, True.intro⟩, True.intro⟩, step228092⟩, step228093⟩, True.intro⟩, True.intro⟩, step228094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228095 : Forces 13 101 12 [1,6,0,0,4,10,0,8,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step228096 : Forces 13 101 12 [1,6,11,0,4,10,0,8,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step321485 : Forces 13 101 13 [1,6,0,11,4,10,0,8,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step389222 : Forces 13 101 14 [1,6,12,11,4,10,0,8,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step389223 : Forces 13 101 14 [1,6,12,11,4,10,13,8,9,0,3,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step389224 : Forces 13 101 14 [1,6,12,11,4,10,0,8,9,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step321486 : Forces 13 101 13 [1,6,12,11,4,10,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step389222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389223⟩, True.intro⟩, True.intro⟩, step389224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389225 : Forces 13 101 14 [1,6,0,11,4,10,12,8,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step389226 : Forces 13 101 14 [1,6,13,11,4,10,12,8,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step389227 : Forces 13 101 14 [1,6,0,11,4,10,12,8,9,13,3,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step321487 : Forces 13 101 13 [1,6,0,11,4,10,12,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step389225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389226⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321488 : Forces 13 101 13 [1,6,0,11,4,10,0,8,9,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step228097 : Forces 13 101 12 [1,6,0,11,4,10,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step321485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321486⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321487⟩, True.intro⟩, True.intro⟩, step321488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321489 : Forces 13 101 13 [1,6,0,0,4,10,11,8,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step321490 : Forces 13 101 13 [1,6,12,0,4,10,11,8,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step389228 : Forces 13 101 14 [1,6,0,12,4,10,11,8,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step389229 : Forces 13 101 14 [1,6,13,12,4,10,11,8,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step389230 : Forces 13 101 14 [1,6,0,12,4,10,11,8,9,13,3,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step321491 : Forces 13 101 13 [1,6,0,12,4,10,11,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step389228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389229⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321492 : Forces 13 101 13 [1,6,0,0,4,10,11,8,9,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step228098 : Forces 13 101 12 [1,6,0,0,4,10,11,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step321489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321490⟩, step321491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228099 : Forces 13 101 12 [1,6,0,0,4,10,0,8,9,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step149496 : Forces 13 101 11 [1,6,0,0,4,10,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step228095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228096⟩, step228097⟩, True.intro⟩, True.intro⟩, step228098⟩, True.intro⟩, True.intro⟩, step228099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228100 : Forces 13 101 12 [1,6,0,0,4,0,10,8,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step228101 : Forces 13 101 12 [1,6,11,0,4,0,10,8,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step321493 : Forces 13 101 13 [1,6,0,11,4,0,10,8,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step321494 : Forces 13 101 13 [1,6,12,11,4,0,10,8,9,0,3,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step321495 : Forces 13 101 13 [1,6,0,11,4,12,10,8,9,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step321496 : Forces 13 101 13 [1,6,0,11,4,0,10,8,9,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step228102 : Forces 13 101 12 [1,6,0,11,4,0,10,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step321493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321494⟩, True.intro⟩, True.intro⟩, step321495⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321497 : Forces 13 101 13 [1,6,0,0,4,11,10,8,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step321498 : Forces 13 101 13 [1,6,12,0,4,11,10,8,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step321499 : Forces 13 101 13 [1,6,0,12,4,11,10,8,9,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step321500 : Forces 13 101 13 [1,6,0,0,4,11,10,8,9,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step228103 : Forces 13 101 12 [1,6,0,0,4,11,10,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step321497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321498⟩, step321499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321501 : Forces 13 101 13 [1,6,0,0,4,0,10,8,9,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step321502 : Forces 13 101 13 [1,6,12,0,4,0,10,8,9,11,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step321503 : Forces 13 101 13 [1,6,0,12,4,0,10,8,9,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step321504 : Forces 13 101 13 [1,6,0,0,4,12,10,8,9,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step228104 : Forces 13 101 12 [1,6,0,0,4,0,10,8,9,11,3,2] [] Required := by
  refine splitGap ?_ step321501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321502⟩, step321503⟩, True.intro⟩, step321504⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149497 : Forces 13 101 11 [1,6,0,0,4,0,10,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step228100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228101⟩, step228102⟩, True.intro⟩, step228103⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228105 : Forces 13 101 12 [1,6,0,0,4,0,0,8,9,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step228106 : Forces 13 101 12 [1,6,11,0,4,0,0,8,9,10,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step228107 : Forces 13 101 12 [1,6,0,11,4,0,0,8,9,10,3,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step228108 : Forces 13 101 12 [1,6,0,0,4,11,0,8,9,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step228109 : Forces 13 101 12 [1,6,0,0,4,0,11,8,9,10,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step149498 : Forces 13 101 11 [1,6,0,0,4,0,0,8,9,10,3,2] [] Required := by
  refine splitGap ?_ step228105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228106⟩, step228107⟩, True.intro⟩, step228108⟩, step228109⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87513 : Forces 13 101 10 [1,6,0,0,4,0,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step149493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149494⟩, step149495⟩, True.intro⟩, step149496⟩, step149497⟩, True.intro⟩, True.intro⟩, step149498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149499 : Forces 13 101 11 [1,6,0,0,4,0,0,8,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step149500 : Forces 13 101 11 [1,6,10,0,4,0,0,8,0,9,3,2] [] Required := by
  refine priced 4 [(1,p 0xa9294113463142908),(1,p 0x1294913463142908)] ?_
  decide +kernel

theorem step149501 : Forces 13 101 11 [1,6,0,10,4,0,0,8,0,9,3,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step149502 : Forces 13 101 11 [1,6,0,0,4,10,0,8,0,9,3,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step228110 : Forces 13 101 12 [1,6,0,0,4,0,10,8,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step228111 : Forces 13 101 12 [1,6,11,0,4,0,10,8,0,9,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step389231 : Forces 13 101 14 [1,6,0,11,4,0,10,8,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step448519 : Forces 13 101 17 [1,6,13,11,4,0,10,8,0,9,3,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step448520 : Forces 13 101 17 [1,6,13,11,4,16,10,8,0,9,3,2] [] Required := by
  refine collision 1 5 5 8 34 ?_
  decide +kernel

theorem step448521 : Forces 13 101 17 [1,6,13,11,4,0,10,8,16,9,3,2] [] Required := by
  refine collision 1 4 8 12 30 ?_
  decide +kernel

theorem step441966 : Forces 13 101 16 [1,6,13,11,4,0,10,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step448519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448520⟩, True.intro⟩, True.intro⟩, step448521⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425508 : Forces 13 101 15 [1,6,13,11,4,0,10,8,0,9,3,2] [] Required := by
  refine advance 3 5 ?_ step441966
  decide +kernel

theorem step389232 : Forces 13 101 14 [1,6,13,11,4,0,10,8,0,9,3,2] [] Required := by
  refine advance 9 12 ?_ step425508
  decide +kernel

theorem step389233 : Forces 13 101 14 [1,6,0,11,4,13,10,8,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step448522 : Forces 13 101 17 [1,6,0,11,4,0,10,8,13,9,3,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step448523 : Forces 13 101 17 [1,6,16,11,4,0,10,8,13,9,3,2] [] Required := by
  refine collision 2 4 8 12 27 ?_
  decide +kernel

theorem step448524 : Forces 13 101 17 [1,6,0,11,4,16,10,8,13,9,3,2] [] Required := by
  refine collision 4 7 7 10 30 ?_
  decide +kernel

theorem step441967 : Forces 13 101 16 [1,6,0,11,4,0,10,8,13,9,3,2] [] Required := by
  refine splitGap ?_ step448522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448523⟩, True.intro⟩, True.intro⟩, step448524⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425509 : Forces 13 101 15 [1,6,0,11,4,0,10,8,13,9,3,2] [] Required := by
  refine advance 3 5 ?_ step441967
  decide +kernel

theorem step389234 : Forces 13 101 14 [1,6,0,11,4,0,10,8,13,9,3,2] [] Required := by
  refine advance 9 12 ?_ step425509
  decide +kernel

theorem step321505 : Forces 13 101 13 [1,6,0,11,4,0,10,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step389231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389232⟩, True.intro⟩, True.intro⟩, step389233⟩, True.intro⟩, True.intro⟩, step389234⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228112 : Forces 13 101 12 [1,6,0,11,4,0,10,8,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step321505
  decide +kernel

theorem step389235 : Forces 13 101 14 [1,6,0,0,4,11,10,8,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step389236 : Forces 13 101 14 [1,6,13,0,4,11,10,8,0,9,3,2] [] Required := by
  refine priced 2 [(1,p 0x94a42908),(1,p 0x4a52)] ?_
  decide +kernel

theorem step389237 : Forces 13 101 14 [1,6,0,13,4,11,10,8,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step389238 : Forces 13 101 14 [1,6,0,0,4,11,10,8,13,9,3,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step321506 : Forces 13 101 13 [1,6,0,0,4,11,10,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step389235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389236⟩, step389237⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389238⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228113 : Forces 13 101 12 [1,6,0,0,4,11,10,8,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step321506
  decide +kernel

theorem step389239 : Forces 13 101 14 [1,6,0,0,4,0,10,8,11,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step389240 : Forces 13 101 14 [1,6,13,0,4,0,10,8,11,9,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step441968 : Forces 13 101 16 [1,6,0,13,4,0,10,8,11,9,3,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step441969 : Forces 13 101 16 [1,6,15,13,4,0,10,8,11,9,3,2] [] Required := by
  refine collision 2 4 7 10 28 ?_
  decide +kernel

theorem step441970 : Forces 13 101 16 [1,6,0,13,4,15,10,8,11,9,3,2] [] Required := by
  refine collision 5 7 8 12 25 ?_
  decide +kernel

theorem step425510 : Forces 13 101 15 [1,6,0,13,4,0,10,8,11,9,3,2] [] Required := by
  refine splitGap ?_ step441968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441969⟩, True.intro⟩, True.intro⟩, step441970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389241 : Forces 13 101 14 [1,6,0,13,4,0,10,8,11,9,3,2] [] Required := by
  refine advance 9 12 ?_ step425510
  decide +kernel

theorem step389242 : Forces 13 101 14 [1,6,0,0,4,13,10,8,11,9,3,2] [] Required := by
  refine collision 5 7 8 11 23 ?_
  decide +kernel

theorem step321507 : Forces 13 101 13 [1,6,0,0,4,0,10,8,11,9,3,2] [] Required := by
  refine splitGap ?_ step389239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389240⟩, step389241⟩, True.intro⟩, step389242⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228114 : Forces 13 101 12 [1,6,0,0,4,0,10,8,11,9,3,2] [] Required := by
  refine advance 9 11 ?_ step321507
  decide +kernel

theorem step149503 : Forces 13 101 11 [1,6,0,0,4,0,10,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step228110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228111⟩, step228112⟩, True.intro⟩, step228113⟩, True.intro⟩, True.intro⟩, step228114⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149504 : Forces 13 101 11 [1,6,0,0,4,0,0,8,10,9,3,2] [] Required := by
  refine priced 4 [(1,p 0x2268c628b1c318818c2),(1,p 0x44d18c51618c6)] ?_
  decide +kernel

theorem step87514 : Forces 13 101 10 [1,6,0,0,4,0,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step149499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149500⟩, step149501⟩, True.intro⟩, step149502⟩, step149503⟩, True.intro⟩, step149504⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87515 : Forces 13 101 10 [1,6,0,0,4,0,0,0,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step149505 : Forces 13 101 11 [1,6,9,0,4,0,0,0,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step149506 : Forces 13 101 11 [1,6,9,10,4,0,0,0,8,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x3262924d34473143188)] ?_
  decide +kernel

theorem step228115 : Forces 13 101 12 [1,6,9,0,4,10,0,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step228116 : Forces 13 101 12 [1,6,9,11,4,10,0,0,8,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step321508 : Forces 13 101 13 [1,6,9,0,4,10,11,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step321509 : Forces 13 101 13 [1,6,9,12,4,10,11,0,8,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step389243 : Forces 13 101 14 [1,6,9,0,4,10,11,12,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step389244 : Forces 13 101 14 [1,6,9,13,4,10,11,12,8,0,3,2] [] Required := by
  refine collision 0 5 5 8 33 ?_
  decide +kernel

theorem step389245 : Forces 13 101 14 [1,6,9,0,4,10,11,12,8,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step321510 : Forces 13 101 13 [1,6,9,0,4,10,11,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step389243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389244⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321511 : Forces 13 101 13 [1,6,9,0,4,10,11,0,8,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step228117 : Forces 13 101 12 [1,6,9,0,4,10,11,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step321508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321509⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321510⟩, True.intro⟩, step321511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321512 : Forces 13 101 13 [1,6,9,0,4,10,0,11,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step321513 : Forces 13 101 13 [1,6,9,12,4,10,0,11,8,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step389246 : Forces 13 101 14 [1,6,9,0,4,10,12,11,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step389247 : Forces 13 101 14 [1,6,9,13,4,10,12,11,8,0,3,2] [] Required := by
  refine collision 0 5 5 8 33 ?_
  decide +kernel

theorem step389248 : Forces 13 101 14 [1,6,9,0,4,10,12,11,8,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step321514 : Forces 13 101 13 [1,6,9,0,4,10,12,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step389246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321515 : Forces 13 101 13 [1,6,9,0,4,10,0,11,8,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step228118 : Forces 13 101 12 [1,6,9,0,4,10,0,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step321512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321513⟩, True.intro⟩, True.intro⟩, step321514⟩, True.intro⟩, True.intro⟩, step321515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228119 : Forces 13 101 12 [1,6,9,0,4,10,0,0,8,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step149507 : Forces 13 101 11 [1,6,9,0,4,10,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step228115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228116⟩, True.intro⟩, True.intro⟩, step228117⟩, step228118⟩, True.intro⟩, step228119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228120 : Forces 13 101 12 [1,6,9,0,4,0,10,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step228121 : Forces 13 101 12 [1,6,9,11,4,0,10,0,8,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step228122 : Forces 13 101 12 [1,6,9,0,4,11,10,0,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step321516 : Forces 13 101 13 [1,6,9,0,4,0,10,11,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step321517 : Forces 13 101 13 [1,6,9,12,4,0,10,11,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step321518 : Forces 13 101 13 [1,6,9,0,4,12,10,11,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step321519 : Forces 13 101 13 [1,6,9,0,4,0,10,11,8,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step228123 : Forces 13 101 12 [1,6,9,0,4,0,10,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step321516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321517⟩, True.intro⟩, step321518⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228124 : Forces 13 101 12 [1,6,9,0,4,0,10,0,8,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step149508 : Forces 13 101 11 [1,6,9,0,4,0,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step228120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228121⟩, True.intro⟩, step228122⟩, True.intro⟩, step228123⟩, True.intro⟩, step228124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228125 : Forces 13 101 12 [1,6,9,0,4,0,0,10,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step228126 : Forces 13 101 12 [1,6,9,11,4,0,0,10,8,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step228127 : Forces 13 101 12 [1,6,9,0,4,11,0,10,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step321520 : Forces 13 101 13 [1,6,9,0,4,0,11,10,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step321521 : Forces 13 101 13 [1,6,9,12,4,0,11,10,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step321522 : Forces 13 101 13 [1,6,9,0,4,12,11,10,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step321523 : Forces 13 101 13 [1,6,9,0,4,0,11,10,8,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step228128 : Forces 13 101 12 [1,6,9,0,4,0,11,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step321520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321521⟩, True.intro⟩, step321522⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228129 : Forces 13 101 12 [1,6,9,0,4,0,0,10,8,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step149509 : Forces 13 101 11 [1,6,9,0,4,0,0,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step228125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228126⟩, True.intro⟩, step228127⟩, step228128⟩, True.intro⟩, True.intro⟩, step228129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149510 : Forces 13 101 11 [1,6,9,0,4,0,0,0,8,10,3,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step87516 : Forces 13 101 10 [1,6,9,0,4,0,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step149505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149506⟩, True.intro⟩, step149507⟩, step149508⟩, step149509⟩, True.intro⟩, step149510⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
