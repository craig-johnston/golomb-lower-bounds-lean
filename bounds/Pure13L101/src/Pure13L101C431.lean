import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28080 : Forces 13 101 9 [1,4,0,0,7,0,0,2,0,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step112784 : Forces 13 101 11 [1,4,8,0,7,0,0,2,0,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step112785 : Forces 13 101 11 [1,4,8,10,7,0,0,2,0,0,6,3] [] Required := by
  refine priced 7 [(1,p 0x32b9694134483143188)] ?_
  decide +kernel

theorem step180351 : Forces 13 101 12 [1,4,8,0,7,10,0,2,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step180352 : Forces 13 101 12 [1,4,8,11,7,10,0,2,0,0,6,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step180353 : Forces 13 101 12 [1,4,8,0,7,10,11,2,0,0,6,3] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step180354 : Forces 13 101 12 [1,4,8,0,7,10,0,2,11,0,6,3] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step180355 : Forces 13 101 12 [1,4,8,0,7,10,0,2,0,11,6,3] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step112786 : Forces 13 101 11 [1,4,8,0,7,10,0,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step180351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180352⟩, True.intro⟩, True.intro⟩, step180353⟩, True.intro⟩, step180354⟩, step180355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112787 : Forces 13 101 11 [1,4,8,0,7,0,10,2,0,0,6,3] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step112788 : Forces 13 101 11 [1,4,8,0,7,0,0,2,10,0,6,3] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step112789 : Forces 13 101 11 [1,4,8,0,7,0,0,2,0,10,6,3] [] Required := by
  refine priced 9 [(1,p 0x2a4a5044f18c5162106),(1,p 0x264a5044d18c5162106),(1,p 0x99294113463142908),(1,p 0x99294113463142108)] ?_
  decide +kernel

theorem step60244 : Forces 13 101 10 [1,4,8,0,7,0,0,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step112784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112785⟩, True.intro⟩, step112786⟩, step112787⟩, True.intro⟩, step112788⟩, step112789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28081 : Forces 13 101 9 [1,4,8,0,7,0,0,2,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step60244
  decide +kernel

theorem step112790 : Forces 13 101 11 [1,4,0,8,7,0,0,2,0,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step112791 : Forces 13 101 11 [1,4,10,8,7,0,0,2,0,0,6,3] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step180356 : Forces 13 101 12 [1,4,0,8,7,10,0,2,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step180357 : Forces 13 101 12 [1,4,11,8,7,10,0,2,0,0,6,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step180358 : Forces 13 101 12 [1,4,0,8,7,10,11,2,0,0,6,3] [] Required := by
  refine priced 10000 [(455,p 0x32c98940a49c4a4c34618830c2),(454,p 0x32c98940a49c4a4c34518828c2),(909,p 0x5294)] ?_
  decide +kernel

theorem step180359 : Forces 13 101 12 [1,4,0,8,7,10,0,2,11,0,6,3] [] Required := by
  refine priced 28 [(1,p 0xc98a48c520a92730939441c834518828c2),(2,p 0x64c52462904c939841ca2c518828c2)] ?_
  decide +kernel

theorem step180360 : Forces 13 101 12 [1,4,0,8,7,10,0,2,0,11,6,3] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step112792 : Forces 13 101 11 [1,4,0,8,7,10,0,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step180356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180357⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180358⟩, True.intro⟩, step180359⟩, step180360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180361 : Forces 13 101 12 [1,4,0,8,7,0,10,2,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step180362 : Forces 13 101 12 [1,4,11,8,7,0,10,2,0,0,6,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step180363 : Forces 13 101 12 [1,4,0,8,7,11,10,2,0,0,6,3] [] Required := by
  refine priced 10000 [(455,p 0x32c98940a49c4a4c34618830c2),(454,p 0x32c98940a49c4a4c34518828c2),(909,p 0x5294)] ?_
  decide +kernel

theorem step180364 : Forces 13 101 12 [1,4,0,8,7,0,10,2,11,0,6,3] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step357808 : Forces 13 101 14 [1,4,0,8,7,0,10,2,0,11,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step357809 : Forces 13 101 14 [1,4,13,8,7,0,10,2,0,11,6,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step357810 : Forces 13 101 14 [1,4,0,8,7,13,10,2,0,11,6,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step357811 : Forces 13 101 14 [1,4,0,8,7,0,10,2,13,11,6,3] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step268302 : Forces 13 101 13 [1,4,0,8,7,0,10,2,0,11,6,3] [] Required := by
  refine splitGap ?_ step357808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357809⟩, True.intro⟩, True.intro⟩, step357810⟩, True.intro⟩, True.intro⟩, step357811⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180365 : Forces 13 101 12 [1,4,0,8,7,0,10,2,0,11,6,3] [] Required := by
  refine advance 6 8 ?_ step268302
  decide +kernel

theorem step112793 : Forces 13 101 11 [1,4,0,8,7,0,10,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step180361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180362⟩, True.intro⟩, True.intro⟩, step180363⟩, True.intro⟩, True.intro⟩, step180364⟩, step180365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112794 : Forces 13 101 11 [1,4,0,8,7,0,0,2,10,0,6,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step180366 : Forces 13 101 12 [1,4,0,8,7,0,0,2,0,10,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step180367 : Forces 13 101 12 [1,4,11,8,7,0,0,2,0,10,6,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step268303 : Forces 13 101 13 [1,4,0,8,7,11,0,2,0,10,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step268304 : Forces 13 101 13 [1,4,12,8,7,11,0,2,0,10,6,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step357812 : Forces 13 101 14 [1,4,0,8,7,11,12,2,0,10,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step357813 : Forces 13 101 14 [1,4,13,8,7,11,12,2,0,10,6,3] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step357814 : Forces 13 101 14 [1,4,0,8,7,11,12,2,13,10,6,3] [] Required := by
  refine collision 4 8 8 12 32 ?_
  decide +kernel

theorem step268305 : Forces 13 101 13 [1,4,0,8,7,11,12,2,0,10,6,3] [] Required := by
  refine splitGap ?_ step357812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357814⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268306 : Forces 13 101 13 [1,4,0,8,7,11,0,2,12,10,6,3] [] Required := by
  refine priced 10000 [(741,p 0xa92730839439c82c518828c2),(370,p 0x4c839841ca2c518828c2)] ?_
  decide +kernel

theorem step180368 : Forces 13 101 12 [1,4,0,8,7,11,0,2,0,10,6,3] [] Required := by
  refine splitGap ?_ step268303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268304⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268305⟩, True.intro⟩, step268306⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268307 : Forces 13 101 13 [1,4,0,8,7,0,11,2,0,10,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step268308 : Forces 13 101 13 [1,4,12,8,7,0,11,2,0,10,6,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step268309 : Forces 13 101 13 [1,4,0,8,7,12,11,2,0,10,6,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step268310 : Forces 13 101 13 [1,4,0,8,7,0,11,2,12,10,6,3] [] Required := by
  refine priced 10 [(1,p 0x4c831441882c518828c2)] ?_
  decide +kernel

theorem step180369 : Forces 13 101 12 [1,4,0,8,7,0,11,2,0,10,6,3] [] Required := by
  refine splitGap ?_ step268307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268308⟩, True.intro⟩, True.intro⟩, step268309⟩, True.intro⟩, True.intro⟩, step268310⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180370 : Forces 13 101 12 [1,4,0,8,7,0,0,2,11,10,6,3] [] Required := by
  refine priced 9999 [(667,p 0x134c831439882c518828c2),(666,p 0x13447314318824418820c2)] ?_
  decide +kernel

theorem step112795 : Forces 13 101 11 [1,4,0,8,7,0,0,2,0,10,6,3] [] Required := by
  refine splitGap ?_ step180366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180367⟩, True.intro⟩, True.intro⟩, step180368⟩, step180369⟩, True.intro⟩, step180370⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60245 : Forces 13 101 10 [1,4,0,8,7,0,0,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step112790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112791⟩, True.intro⟩, True.intro⟩, step112792⟩, step112793⟩, True.intro⟩, step112794⟩, step112795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28082 : Forces 13 101 9 [1,4,0,8,7,0,0,2,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step60245
  decide +kernel

theorem step112796 : Forces 13 101 11 [1,4,0,0,7,8,0,2,0,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step112797 : Forces 13 101 11 [1,4,10,0,7,8,0,2,0,0,6,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step180371 : Forces 13 101 12 [1,4,0,10,7,8,0,2,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step180372 : Forces 13 101 12 [1,4,11,10,7,8,0,2,0,0,6,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step268311 : Forces 13 101 13 [1,4,0,10,7,8,11,2,0,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step268312 : Forces 13 101 13 [1,4,12,10,7,8,11,2,0,0,6,3] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step268313 : Forces 13 101 13 [1,4,0,10,7,8,11,2,12,0,6,3] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step268314 : Forces 13 101 13 [1,4,0,10,7,8,11,2,0,12,6,3] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step180373 : Forces 13 101 12 [1,4,0,10,7,8,11,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step268311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268312⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268313⟩, step268314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268315 : Forces 13 101 13 [1,4,0,10,7,8,0,2,11,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step268316 : Forces 13 101 13 [1,4,12,10,7,8,0,2,11,0,6,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step268317 : Forces 13 101 13 [1,4,0,10,7,8,12,2,11,0,6,3] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step268318 : Forces 13 101 13 [1,4,0,10,7,8,0,2,11,12,6,3] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step180374 : Forces 13 101 12 [1,4,0,10,7,8,0,2,11,0,6,3] [] Required := by
  refine splitGap ?_ step268315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268316⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268317⟩, True.intro⟩, True.intro⟩, step268318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180375 : Forces 13 101 12 [1,4,0,10,7,8,0,2,0,11,6,3] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step112798 : Forces 13 101 11 [1,4,0,10,7,8,0,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step180371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180372⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180373⟩, True.intro⟩, step180374⟩, step180375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180376 : Forces 13 101 12 [1,4,0,0,7,8,10,2,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step180377 : Forces 13 101 12 [1,4,11,0,7,8,10,2,0,0,6,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step180378 : Forces 13 101 12 [1,4,0,11,7,8,10,2,0,0,6,3] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step180379 : Forces 13 101 12 [1,4,0,0,7,8,10,2,11,0,6,3] [] Required := by
  refine priced 9997 [(833,p 0x326292314818a39134518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step180380 : Forces 13 101 12 [1,4,0,0,7,8,10,2,0,11,6,3] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step112799 : Forces 13 101 11 [1,4,0,0,7,8,10,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step180376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180377⟩, step180378⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180379⟩, step180380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180381 : Forces 13 101 12 [1,4,0,0,7,8,0,2,10,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step180382 : Forces 13 101 12 [1,4,11,0,7,8,0,2,10,0,6,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step180383 : Forces 13 101 12 [1,4,0,11,7,8,0,2,10,0,6,3] [] Required := by
  refine priced 28 [(1,p 0xc98a48c520a92730939441c834518828c2),(2,p 0x64c52462904c939841ca2c518828c2)] ?_
  decide +kernel

theorem step180384 : Forces 13 101 12 [1,4,0,0,7,8,11,2,10,0,6,3] [] Required := by
  refine priced 9997 [(833,p 0x326292314818a39134518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step180385 : Forces 13 101 12 [1,4,0,0,7,8,0,2,10,11,6,3] [] Required := by
  refine priced 7 [(1,p 0x1320e610728d2c418820c2)] ?_
  decide +kernel

theorem step112800 : Forces 13 101 11 [1,4,0,0,7,8,0,2,10,0,6,3] [] Required := by
  refine splitGap ?_ step180381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180382⟩, step180383⟩, True.intro⟩, True.intro⟩, step180384⟩, True.intro⟩, True.intro⟩, step180385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180386 : Forces 13 101 12 [1,4,0,0,7,8,0,2,0,10,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step180387 : Forces 13 101 12 [1,4,11,0,7,8,0,2,0,10,6,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step268319 : Forces 13 101 13 [1,4,0,11,7,8,0,2,0,10,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step268320 : Forces 13 101 13 [1,4,12,11,7,8,0,2,0,10,6,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step357815 : Forces 13 101 14 [1,4,0,11,7,8,12,2,0,10,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step357816 : Forces 13 101 14 [1,4,13,11,7,8,12,2,0,10,6,3] [] Required := by
  refine collision 0 4 4 8 29 ?_
  decide +kernel

theorem step357817 : Forces 13 101 14 [1,4,0,11,7,8,12,2,13,10,6,3] [] Required := by
  refine collision 4 8 8 11 29 ?_
  decide +kernel

theorem step268321 : Forces 13 101 13 [1,4,0,11,7,8,12,2,0,10,6,3] [] Required := by
  refine splitGap ?_ step357815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357817⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357818 : Forces 13 101 14 [1,4,0,11,7,8,0,2,12,10,6,3] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step357819 : Forces 13 101 14 [1,4,13,11,7,8,0,2,12,10,6,3] [] Required := by
  refine collision 2 5 8 12 31 ?_
  decide +kernel

theorem step357820 : Forces 13 101 14 [1,4,0,11,7,8,13,2,12,10,6,3] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step268322 : Forces 13 101 13 [1,4,0,11,7,8,0,2,12,10,6,3] [] Required := by
  refine splitGap ?_ step357818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357819⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357820⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180388 : Forces 13 101 12 [1,4,0,11,7,8,0,2,0,10,6,3] [] Required := by
  refine splitGap ?_ step268319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268320⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268321⟩, True.intro⟩, step268322⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180389 : Forces 13 101 12 [1,4,0,0,7,8,11,2,0,10,6,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step180390 : Forces 13 101 12 [1,4,0,0,7,8,0,2,11,10,6,3] [] Required := by
  refine priced 7 [(1,p 0x1320e610728d2c418820c2)] ?_
  decide +kernel

theorem step112801 : Forces 13 101 11 [1,4,0,0,7,8,0,2,0,10,6,3] [] Required := by
  refine splitGap ?_ step180386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180387⟩, step180388⟩, True.intro⟩, True.intro⟩, step180389⟩, True.intro⟩, step180390⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60246 : Forces 13 101 10 [1,4,0,0,7,8,0,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step112796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112797⟩, step112798⟩, True.intro⟩, True.intro⟩, step112799⟩, True.intro⟩, step112800⟩, step112801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28083 : Forces 13 101 9 [1,4,0,0,7,8,0,2,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step60246
  decide +kernel

theorem step180391 : Forces 13 101 12 [1,4,0,0,7,0,8,2,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step268323 : Forces 13 101 13 [1,4,11,0,7,0,8,2,0,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step357821 : Forces 13 101 14 [1,4,11,12,7,0,8,2,0,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step357822 : Forces 13 101 14 [1,4,11,12,7,13,8,2,0,0,6,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step357823 : Forces 13 101 14 [1,4,11,12,7,0,8,2,13,0,6,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step357824 : Forces 13 101 14 [1,4,11,12,7,0,8,2,0,13,6,3] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step268324 : Forces 13 101 13 [1,4,11,12,7,0,8,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step357821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357822⟩, True.intro⟩, True.intro⟩, step357823⟩, step357824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357825 : Forces 13 101 14 [1,4,11,0,7,12,8,2,0,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step357826 : Forces 13 101 14 [1,4,11,13,7,12,8,2,0,0,6,3] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step357827 : Forces 13 101 14 [1,4,11,0,7,12,8,2,13,0,6,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step357828 : Forces 13 101 14 [1,4,11,0,7,12,8,2,0,13,6,3] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step268325 : Forces 13 101 13 [1,4,11,0,7,12,8,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step357825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step357826⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357827⟩, step357828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268326 : Forces 13 101 13 [1,4,11,0,7,0,8,2,12,0,6,3] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step357829 : Forces 13 101 14 [1,4,11,0,7,0,8,2,0,12,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step408284 : Forces 13 101 15 [1,4,11,13,7,0,8,2,0,12,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step408285 : Forces 13 101 15 [1,4,11,13,7,14,8,2,0,12,6,3] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step408286 : Forces 13 101 15 [1,4,11,13,7,0,8,2,14,12,6,3] [] Required := by
  refine collision 1 5 8 12 35 ?_
  decide +kernel

theorem step357830 : Forces 13 101 14 [1,4,11,13,7,0,8,2,0,12,6,3] [] Required := by
  refine splitGap ?_ step408284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408285⟩, True.intro⟩, True.intro⟩, step408286⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357831 : Forces 13 101 14 [1,4,11,0,7,13,8,2,0,12,6,3] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step357832 : Forces 13 101 14 [1,4,11,0,7,0,8,2,13,12,6,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step268327 : Forces 13 101 13 [1,4,11,0,7,0,8,2,0,12,6,3] [] Required := by
  refine splitGap ?_ step357829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step357830⟩, True.intro⟩, step357831⟩, True.intro⟩, True.intro⟩, step357832⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180392 : Forces 13 101 12 [1,4,11,0,7,0,8,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step268323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step268324⟩, True.intro⟩, step268325⟩, True.intro⟩, True.intro⟩, step268326⟩, step268327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268328 : Forces 13 101 13 [1,4,0,11,7,0,8,2,0,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step357833 : Forces 13 101 14 [1,4,12,11,7,0,8,2,0,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step357834 : Forces 13 101 14 [1,4,12,11,7,13,8,2,0,0,6,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step357835 : Forces 13 101 14 [1,4,12,11,7,0,8,2,13,0,6,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step408287 : Forces 13 101 15 [1,4,12,11,7,0,8,2,0,13,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step408288 : Forces 13 101 15 [1,4,12,11,7,14,8,2,0,13,6,3] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step408289 : Forces 13 101 15 [1,4,12,11,7,0,8,2,14,13,6,3] [] Required := by
  refine collision 1 4 8 10 27 ?_
  decide +kernel

theorem step357836 : Forces 13 101 14 [1,4,12,11,7,0,8,2,0,13,6,3] [] Required := by
  refine splitGap ?_ step408287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408288⟩, True.intro⟩, True.intro⟩, step408289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268329 : Forces 13 101 13 [1,4,12,11,7,0,8,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step357833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357834⟩, True.intro⟩, True.intro⟩, step357835⟩, step357836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357837 : Forces 13 101 14 [1,4,0,11,7,12,8,2,0,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step357838 : Forces 13 101 14 [1,4,13,11,7,12,8,2,0,0,6,3] [] Required := by
  refine collision 0 4 4 8 29 ?_
  decide +kernel

theorem step357839 : Forces 13 101 14 [1,4,0,11,7,12,8,2,13,0,6,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e2c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step357840 : Forces 13 101 14 [1,4,0,11,7,12,8,2,0,13,6,3] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step268330 : Forces 13 101 13 [1,4,0,11,7,12,8,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step357837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357838⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357839⟩, step357840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268331 : Forces 13 101 13 [1,4,0,11,7,0,8,2,12,0,6,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e4c831441882c518828c2)] ?_
  decide +kernel

theorem step268332 : Forces 13 101 13 [1,4,0,11,7,0,8,2,0,12,6,3] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step180393 : Forces 13 101 12 [1,4,0,11,7,0,8,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step268328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268329⟩, True.intro⟩, True.intro⟩, step268330⟩, True.intro⟩, True.intro⟩, step268331⟩, step268332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268333 : Forces 13 101 13 [1,4,0,0,7,11,8,2,0,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step357841 : Forces 13 101 14 [1,4,12,0,7,11,8,2,0,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step408290 : Forces 13 101 15 [1,4,12,13,7,11,8,2,0,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c),(1,p 0x196494a04a4e),(1,p 0xca64a50)] ?_
  decide +kernel

theorem step408291 : Forces 13 101 15 [1,4,12,13,7,11,8,2,14,0,6,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step408292 : Forces 13 101 15 [1,4,12,13,7,11,8,2,0,14,6,3] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step357842 : Forces 13 101 14 [1,4,12,13,7,11,8,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step408290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408291⟩, step408292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357843 : Forces 13 101 14 [1,4,12,0,7,11,8,2,13,0,6,3] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step357844 : Forces 13 101 14 [1,4,12,0,7,11,8,2,0,13,6,3] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step268334 : Forces 13 101 13 [1,4,12,0,7,11,8,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step357841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step357842⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357843⟩, step357844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268335 : Forces 13 101 13 [1,4,0,12,7,11,8,2,0,0,6,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step268336 : Forces 13 101 13 [1,4,0,0,7,11,8,2,12,0,6,3] [] Required := by
  refine priced 10005 [(556,p 0x326292314818a39134518828c2),(1111,p 0x18a50b1c318818c2),(1111,p 0x1218c6)] ?_
  decide +kernel

theorem step268337 : Forces 13 101 13 [1,4,0,0,7,11,8,2,0,12,6,3] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step180394 : Forces 13 101 12 [1,4,0,0,7,11,8,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step268333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268334⟩, step268335⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268336⟩, step268337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180395 : Forces 13 101 12 [1,4,0,0,7,0,8,2,11,0,6,3] [] Required := by
  refine priced 68 [(1,p 0x19314918a40c51ca92629134518828c2),(3,p 0x19314918a40b51c992629134518828c2),(1,p 0x19314918a40b51c99262912c518828c2),(1,p 0x19314918a40b51c990628d2c518828c2)] ?_
  decide +kernel

theorem step268338 : Forces 13 101 13 [1,4,0,0,7,0,8,2,0,11,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step268339 : Forces 13 101 13 [1,4,12,0,7,0,8,2,0,11,6,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step357845 : Forces 13 101 14 [1,4,0,12,7,0,8,2,0,11,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step357846 : Forces 13 101 14 [1,4,13,12,7,0,8,2,0,11,6,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step357847 : Forces 13 101 14 [1,4,0,12,7,13,8,2,0,11,6,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step357848 : Forces 13 101 14 [1,4,0,12,7,0,8,2,13,11,6,3] [] Required := by
  refine priced 4999 [(345,p 0x4c8314418834518828c2),(172,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step268340 : Forces 13 101 13 [1,4,0,12,7,0,8,2,0,11,6,3] [] Required := by
  refine splitGap ?_ step357845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357846⟩, True.intro⟩, True.intro⟩, step357847⟩, True.intro⟩, True.intro⟩, step357848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268341 : Forces 13 101 13 [1,4,0,0,7,12,8,2,0,11,6,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step268342 : Forces 13 101 13 [1,4,0,0,7,0,8,2,12,11,6,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step180396 : Forces 13 101 12 [1,4,0,0,7,0,8,2,0,11,6,3] [] Required := by
  refine splitGap ?_ step268338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268339⟩, step268340⟩, True.intro⟩, step268341⟩, True.intro⟩, True.intro⟩, step268342⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112802 : Forces 13 101 11 [1,4,0,0,7,0,8,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step180391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180392⟩, step180393⟩, True.intro⟩, step180394⟩, True.intro⟩, True.intro⟩, step180395⟩, step180396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60247 : Forces 13 101 10 [1,4,0,0,7,0,8,2,0,0,6,3] [] Required := by
  refine advance 6 8 ?_ step112802
  decide +kernel

theorem step28084 : Forces 13 101 9 [1,4,0,0,7,0,8,2,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step60247
  decide +kernel

theorem step28085 : Forces 13 101 9 [1,4,0,0,7,0,0,2,8,0,6,3] [] Required := by
  refine priced 10003 [(256,p 0x32629231482a992628f34518828c2),(257,p 0x32629231482a992628d34518828c2),(256,p 0x32629231482a992628d2c518828c2),(257,p 0x326292314826990628d2c518828c2),(256,p 0x631818c6)] ?_
  decide +kernel

theorem step112803 : Forces 13 101 11 [1,4,0,0,7,0,0,2,0,8,6,3] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step112804 : Forces 13 101 11 [1,4,10,0,7,0,0,2,0,8,6,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step112805 : Forces 13 101 11 [1,4,0,10,7,0,0,2,0,8,6,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step112806 : Forces 13 101 11 [1,4,0,0,7,10,0,2,0,8,6,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step180397 : Forces 13 101 12 [1,4,0,0,7,0,10,2,0,8,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step180398 : Forces 13 101 12 [1,4,11,0,7,0,10,2,0,8,6,3] [] Required := by
  refine priced 2 [(1,p 0x99294063182108),(1,p 0x63182108)] ?_
  decide +kernel

theorem step357849 : Forces 13 101 14 [1,4,0,11,7,0,10,2,0,8,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step357850 : Forces 13 101 14 [1,4,13,11,7,0,10,2,0,8,6,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step433926 : Forces 13 101 16 [1,4,0,11,7,13,10,2,0,8,6,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433927 : Forces 13 101 16 [1,4,15,11,7,13,10,2,0,8,6,3] [] Required := by
  refine collision 1 4 4 7 30 ?_
  decide +kernel

theorem step433928 : Forces 13 101 16 [1,4,0,11,7,13,10,2,15,8,6,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step408293 : Forces 13 101 15 [1,4,0,11,7,13,10,2,0,8,6,3] [] Required := by
  refine splitGap ?_ step433926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433927⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433928⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357851 : Forces 13 101 14 [1,4,0,11,7,13,10,2,0,8,6,3] [] Required := by
  refine advance 9 11 ?_ step408293
  decide +kernel

theorem step357852 : Forces 13 101 14 [1,4,0,11,7,0,10,2,13,8,6,3] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step268343 : Forces 13 101 13 [1,4,0,11,7,0,10,2,0,8,6,3] [] Required := by
  refine splitGap ?_ step357849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357850⟩, True.intro⟩, True.intro⟩, step357851⟩, True.intro⟩, True.intro⟩, step357852⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180399 : Forces 13 101 12 [1,4,0,11,7,0,10,2,0,8,6,3] [] Required := by
  refine advance 6 8 ?_ step268343
  decide +kernel

theorem step357853 : Forces 13 101 14 [1,4,0,0,7,11,10,2,0,8,6,3] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step357854 : Forces 13 101 14 [1,4,13,0,7,11,10,2,0,8,6,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step433929 : Forces 13 101 16 [1,4,0,13,7,11,10,2,0,8,6,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433930 : Forces 13 101 16 [1,4,15,13,7,11,10,2,0,8,6,3] [] Required := by
  refine collision 2 4 4 7 28 ?_
  decide +kernel

theorem step433931 : Forces 13 101 16 [1,4,0,13,7,11,10,2,15,8,6,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step408294 : Forces 13 101 15 [1,4,0,13,7,11,10,2,0,8,6,3] [] Required := by
  refine splitGap ?_ step433929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433930⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433931⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357855 : Forces 13 101 14 [1,4,0,13,7,11,10,2,0,8,6,3] [] Required := by
  refine advance 9 11 ?_ step408294
  decide +kernel

theorem step357856 : Forces 13 101 14 [1,4,0,0,7,11,10,2,13,8,6,3] [] Required := by
  refine collision 4 8 8 12 30 ?_
  decide +kernel

theorem step268344 : Forces 13 101 13 [1,4,0,0,7,11,10,2,0,8,6,3] [] Required := by
  refine splitGap ?_ step357853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357854⟩, step357855⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357856⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180400 : Forces 13 101 12 [1,4,0,0,7,11,10,2,0,8,6,3] [] Required := by
  refine advance 6 8 ?_ step268344
  decide +kernel

theorem step180401 : Forces 13 101 12 [1,4,0,0,7,0,10,2,11,8,6,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step112807 : Forces 13 101 11 [1,4,0,0,7,0,10,2,0,8,6,3] [] Required := by
  refine splitGap ?_ step180397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180398⟩, step180399⟩, True.intro⟩, step180400⟩, True.intro⟩, True.intro⟩, step180401⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112808 : Forces 13 101 11 [1,4,0,0,7,0,0,2,10,8,6,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step60248 : Forces 13 101 10 [1,4,0,0,7,0,0,2,0,8,6,3] [] Required := by
  refine splitGap ?_ step112803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112804⟩, step112805⟩, True.intro⟩, step112806⟩, step112807⟩, True.intro⟩, step112808⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28086 : Forces 13 101 9 [1,4,0,0,7,0,0,2,0,8,6,3] [] Required := by
  refine advance 10 12 ?_ step60248
  decide +kernel

theorem step12795 : Forces 13 101 8 [1,4,0,0,7,0,0,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step28080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28081⟩, step28082⟩, True.intro⟩, step28083⟩, step28084⟩, True.intro⟩, step28085⟩, step28086⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
