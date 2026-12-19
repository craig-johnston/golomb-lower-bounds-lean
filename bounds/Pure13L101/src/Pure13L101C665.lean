import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step119573 : Forces 13 101 11 [1,6,0,0,4,0,9,8,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step119574 : Forces 13 101 11 [1,6,10,0,4,0,9,8,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step190357 : Forces 13 101 12 [1,6,0,10,4,0,9,8,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step190358 : Forces 13 101 12 [1,6,11,10,4,0,9,8,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step278082 : Forces 13 101 13 [1,6,0,10,4,11,9,8,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step278083 : Forces 13 101 13 [1,6,12,10,4,11,9,8,0,0,2,3] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step278084 : Forces 13 101 13 [1,6,0,10,4,11,9,8,12,0,2,3] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step278085 : Forces 13 101 13 [1,6,0,10,4,11,9,8,0,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step190359 : Forces 13 101 12 [1,6,0,10,4,11,9,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step278082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278083⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278084⟩, step278085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278086 : Forces 13 101 13 [1,6,0,10,4,0,9,8,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step278087 : Forces 13 101 13 [1,6,12,10,4,0,9,8,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step362525 : Forces 13 101 14 [1,6,0,10,4,12,9,8,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step362526 : Forces 13 101 14 [1,6,13,10,4,12,9,8,11,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step362527 : Forces 13 101 14 [1,6,0,10,4,12,9,8,11,13,2,3] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step278088 : Forces 13 101 13 [1,6,0,10,4,12,9,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step362525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278089 : Forces 13 101 13 [1,6,0,10,4,0,9,8,11,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step190360 : Forces 13 101 12 [1,6,0,10,4,0,9,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step278086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278087⟩, True.intro⟩, True.intro⟩, step278088⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278090 : Forces 13 101 13 [1,6,0,10,4,0,9,8,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step278091 : Forces 13 101 13 [1,6,12,10,4,0,9,8,0,11,2,3] [] Required := by
  refine priced 1 [(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step278092 : Forces 13 101 13 [1,6,0,10,4,12,9,8,0,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step435283 : Forces 13 101 16 [1,6,0,10,4,0,9,8,12,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step435284 : Forces 13 101 16 [1,6,15,10,4,0,9,8,12,11,2,3] [] Required := by
  refine collision 2 4 8 11 25 ?_
  decide +kernel

theorem step435285 : Forces 13 101 16 [1,6,0,10,4,15,9,8,12,11,2,3] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step410888 : Forces 13 101 15 [1,6,0,10,4,0,9,8,12,11,2,3] [] Required := by
  refine splitGap ?_ step435283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435284⟩, True.intro⟩, True.intro⟩, step435285⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362528 : Forces 13 101 14 [1,6,0,10,4,0,9,8,12,11,2,3] [] Required := by
  refine advance 3 5 ?_ step410888
  decide +kernel

theorem step278093 : Forces 13 101 13 [1,6,0,10,4,0,9,8,12,11,2,3] [] Required := by
  refine advance 9 11 ?_ step362528
  decide +kernel

theorem step190361 : Forces 13 101 12 [1,6,0,10,4,0,9,8,0,11,2,3] [] Required := by
  refine splitGap ?_ step278090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278091⟩, True.intro⟩, True.intro⟩, step278092⟩, True.intro⟩, True.intro⟩, step278093⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119575 : Forces 13 101 11 [1,6,0,10,4,0,9,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step190357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190358⟩, True.intro⟩, True.intro⟩, step190359⟩, True.intro⟩, True.intro⟩, step190360⟩, step190361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190362 : Forces 13 101 12 [1,6,0,0,4,10,9,8,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step190363 : Forces 13 101 12 [1,6,11,0,4,10,9,8,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step278094 : Forces 13 101 13 [1,6,0,11,4,10,9,8,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step278095 : Forces 13 101 13 [1,6,12,11,4,10,9,8,0,0,2,3] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step362529 : Forces 13 101 14 [1,6,0,11,4,10,9,8,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step362530 : Forces 13 101 14 [1,6,13,11,4,10,9,8,12,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step362531 : Forces 13 101 14 [1,6,0,11,4,10,9,8,12,13,2,3] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step278096 : Forces 13 101 13 [1,6,0,11,4,10,9,8,12,0,2,3] [] Required := by
  refine splitGap ?_ step362529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278097 : Forces 13 101 13 [1,6,0,11,4,10,9,8,0,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step190364 : Forces 13 101 12 [1,6,0,11,4,10,9,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step278094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278095⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278096⟩, step278097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190365 : Forces 13 101 12 [1,6,0,0,4,10,9,8,11,0,2,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step278098 : Forces 13 101 13 [1,6,0,0,4,10,9,8,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step278099 : Forces 13 101 13 [1,6,12,0,4,10,9,8,0,11,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step278100 : Forces 13 101 13 [1,6,0,12,4,10,9,8,0,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step278101 : Forces 13 101 13 [1,6,0,0,4,10,9,8,12,11,2,3] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step190366 : Forces 13 101 12 [1,6,0,0,4,10,9,8,0,11,2,3] [] Required := by
  refine splitGap ?_ step278098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278099⟩, step278100⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278101⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119576 : Forces 13 101 11 [1,6,0,0,4,10,9,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step190362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190363⟩, step190364⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190365⟩, step190366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190367 : Forces 13 101 12 [1,6,0,0,4,0,9,8,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step190368 : Forces 13 101 12 [1,6,11,0,4,0,9,8,10,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step278102 : Forces 13 101 13 [1,6,0,11,4,0,9,8,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step278103 : Forces 13 101 13 [1,6,12,11,4,0,9,8,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step278104 : Forces 13 101 13 [1,6,0,11,4,12,9,8,10,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step278105 : Forces 13 101 13 [1,6,0,11,4,0,9,8,10,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step190369 : Forces 13 101 12 [1,6,0,11,4,0,9,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step278102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278103⟩, True.intro⟩, True.intro⟩, step278104⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278106 : Forces 13 101 13 [1,6,0,0,4,11,9,8,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step278107 : Forces 13 101 13 [1,6,12,0,4,11,9,8,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step278108 : Forces 13 101 13 [1,6,0,12,4,11,9,8,10,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step278109 : Forces 13 101 13 [1,6,0,0,4,11,9,8,10,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step190370 : Forces 13 101 12 [1,6,0,0,4,11,9,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step278106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278107⟩, step278108⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278110 : Forces 13 101 13 [1,6,0,0,4,0,9,8,10,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step278111 : Forces 13 101 13 [1,6,12,0,4,0,9,8,10,11,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step278112 : Forces 13 101 13 [1,6,0,12,4,0,9,8,10,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step278113 : Forces 13 101 13 [1,6,0,0,4,12,9,8,10,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step190371 : Forces 13 101 12 [1,6,0,0,4,0,9,8,10,11,2,3] [] Required := by
  refine splitGap ?_ step278110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278111⟩, step278112⟩, True.intro⟩, step278113⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119577 : Forces 13 101 11 [1,6,0,0,4,0,9,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step190367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190368⟩, step190369⟩, True.intro⟩, step190370⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190372 : Forces 13 101 12 [1,6,0,0,4,0,9,8,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step190373 : Forces 13 101 12 [1,6,11,0,4,0,9,8,0,10,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step190374 : Forces 13 101 12 [1,6,0,11,4,0,9,8,0,10,2,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step190375 : Forces 13 101 12 [1,6,0,0,4,11,9,8,0,10,2,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step362532 : Forces 13 101 14 [1,6,0,0,4,0,9,8,11,10,2,3] [13] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step362533 : Forces 13 101 14 [1,6,13,0,4,0,9,8,11,10,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step362534 : Forces 13 101 14 [1,6,0,13,4,0,9,8,11,10,2,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step362535 : Forces 13 101 14 [1,6,0,0,4,13,9,8,11,10,2,3] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step278114 : Forces 13 101 13 [1,6,0,0,4,0,9,8,11,10,2,3] [] Required := by
  refine splitGap ?_ step362532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362533⟩, step362534⟩, True.intro⟩, step362535⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190376 : Forces 13 101 12 [1,6,0,0,4,0,9,8,11,10,2,3] [] Required := by
  refine advance 9 11 ?_ step278114
  decide +kernel

theorem step119578 : Forces 13 101 11 [1,6,0,0,4,0,9,8,0,10,2,3] [] Required := by
  refine splitGap ?_ step190372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190373⟩, step190374⟩, True.intro⟩, step190375⟩, True.intro⟩, True.intro⟩, step190376⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64948 : Forces 13 101 10 [1,6,0,0,4,0,9,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step119573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119574⟩, step119575⟩, True.intro⟩, step119576⟩, True.intro⟩, True.intro⟩, step119577⟩, step119578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119579 : Forces 13 101 11 [1,6,0,0,4,0,0,8,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step119580 : Forces 13 101 11 [1,6,10,0,4,0,0,8,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step190377 : Forces 13 101 12 [1,6,0,10,4,0,0,8,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step190378 : Forces 13 101 12 [1,6,11,10,4,0,0,8,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step278115 : Forces 13 101 13 [1,6,0,10,4,11,0,8,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step278116 : Forces 13 101 13 [1,6,12,10,4,11,0,8,9,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step362536 : Forces 13 101 14 [1,6,0,10,4,11,12,8,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step362537 : Forces 13 101 14 [1,6,13,10,4,11,12,8,9,0,2,3] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step362538 : Forces 13 101 14 [1,6,0,10,4,11,12,8,9,13,2,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step278117 : Forces 13 101 13 [1,6,0,10,4,11,12,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step362536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362537⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278118 : Forces 13 101 13 [1,6,0,10,4,11,0,8,9,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step190379 : Forces 13 101 12 [1,6,0,10,4,11,0,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step278115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278116⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278117⟩, True.intro⟩, True.intro⟩, step278118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278119 : Forces 13 101 13 [1,6,0,10,4,0,11,8,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step278120 : Forces 13 101 13 [1,6,12,10,4,0,11,8,9,0,2,3] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step362539 : Forces 13 101 14 [1,6,0,10,4,12,11,8,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step362540 : Forces 13 101 14 [1,6,13,10,4,12,11,8,9,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step362541 : Forces 13 101 14 [1,6,0,10,4,12,11,8,9,13,2,3] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step278121 : Forces 13 101 13 [1,6,0,10,4,12,11,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step362539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362540⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278122 : Forces 13 101 13 [1,6,0,10,4,0,11,8,9,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step190380 : Forces 13 101 12 [1,6,0,10,4,0,11,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step278119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278120⟩, True.intro⟩, True.intro⟩, step278121⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278123 : Forces 13 101 13 [1,6,0,10,4,0,0,8,9,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step278124 : Forces 13 101 13 [1,6,12,10,4,0,0,8,9,11,2,3] [] Required := by
  refine collision 2 4 8 11 22 ?_
  decide +kernel

theorem step278125 : Forces 13 101 13 [1,6,0,10,4,12,0,8,9,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step278126 : Forces 13 101 13 [1,6,0,10,4,0,12,8,9,11,2,3] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step190381 : Forces 13 101 12 [1,6,0,10,4,0,0,8,9,11,2,3] [] Required := by
  refine splitGap ?_ step278123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278124⟩, True.intro⟩, True.intro⟩, step278125⟩, step278126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119581 : Forces 13 101 11 [1,6,0,10,4,0,0,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step190377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190378⟩, True.intro⟩, True.intro⟩, step190379⟩, step190380⟩, True.intro⟩, True.intro⟩, step190381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190382 : Forces 13 101 12 [1,6,0,0,4,10,0,8,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step190383 : Forces 13 101 12 [1,6,11,0,4,10,0,8,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step278127 : Forces 13 101 13 [1,6,0,11,4,10,0,8,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step278128 : Forces 13 101 13 [1,6,12,11,4,10,0,8,9,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step362542 : Forces 13 101 14 [1,6,0,11,4,10,12,8,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step362543 : Forces 13 101 14 [1,6,13,11,4,10,12,8,9,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step362544 : Forces 13 101 14 [1,6,0,11,4,10,12,8,9,13,2,3] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step278129 : Forces 13 101 13 [1,6,0,11,4,10,12,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step362542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362543⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278130 : Forces 13 101 13 [1,6,0,11,4,10,0,8,9,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step190384 : Forces 13 101 12 [1,6,0,11,4,10,0,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step278127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278128⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278129⟩, True.intro⟩, True.intro⟩, step278130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278131 : Forces 13 101 13 [1,6,0,0,4,10,11,8,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step278132 : Forces 13 101 13 [1,6,12,0,4,10,11,8,9,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step362545 : Forces 13 101 14 [1,6,0,12,4,10,11,8,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step362546 : Forces 13 101 14 [1,6,13,12,4,10,11,8,9,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step362547 : Forces 13 101 14 [1,6,0,12,4,10,11,8,9,13,2,3] [] Required := by
  refine priced 10 [(1,p 0x34518828c2)] ?_
  decide +kernel

theorem step278133 : Forces 13 101 13 [1,6,0,12,4,10,11,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step362545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362546⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278134 : Forces 13 101 13 [1,6,0,0,4,10,11,8,9,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step190385 : Forces 13 101 12 [1,6,0,0,4,10,11,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step278131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278132⟩, step278133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278135 : Forces 13 101 13 [1,6,0,0,4,10,0,8,9,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step278136 : Forces 13 101 13 [1,6,12,0,4,10,0,8,9,11,2,3] [] Required := by
  refine priced 2 [(1,p 0x839c2908)] ?_
  decide +kernel

theorem step278137 : Forces 13 101 13 [1,6,0,12,4,10,0,8,9,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step278138 : Forces 13 101 13 [1,6,0,0,4,10,12,8,9,11,2,3] [] Required := by
  refine collision 5 7 8 11 22 ?_
  decide +kernel

theorem step190386 : Forces 13 101 12 [1,6,0,0,4,10,0,8,9,11,2,3] [] Required := by
  refine splitGap ?_ step278135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278136⟩, step278137⟩, True.intro⟩, True.intro⟩, step278138⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119582 : Forces 13 101 11 [1,6,0,0,4,10,0,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step190382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190383⟩, step190384⟩, True.intro⟩, True.intro⟩, step190385⟩, True.intro⟩, True.intro⟩, step190386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190387 : Forces 13 101 12 [1,6,0,0,4,0,10,8,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step190388 : Forces 13 101 12 [1,6,11,0,4,0,10,8,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step278139 : Forces 13 101 13 [1,6,0,11,4,0,10,8,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step278140 : Forces 13 101 13 [1,6,12,11,4,0,10,8,9,0,2,3] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step278141 : Forces 13 101 13 [1,6,0,11,4,12,10,8,9,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step278142 : Forces 13 101 13 [1,6,0,11,4,0,10,8,9,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step190389 : Forces 13 101 12 [1,6,0,11,4,0,10,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step278139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278140⟩, True.intro⟩, True.intro⟩, step278141⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278143 : Forces 13 101 13 [1,6,0,0,4,11,10,8,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step278144 : Forces 13 101 13 [1,6,12,0,4,11,10,8,9,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step278145 : Forces 13 101 13 [1,6,0,12,4,11,10,8,9,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step278146 : Forces 13 101 13 [1,6,0,0,4,11,10,8,9,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step190390 : Forces 13 101 12 [1,6,0,0,4,11,10,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step278143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278144⟩, step278145⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278146⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190391 : Forces 13 101 12 [1,6,0,0,4,0,10,8,9,11,2,3] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step119583 : Forces 13 101 11 [1,6,0,0,4,0,10,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step190387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190388⟩, step190389⟩, True.intro⟩, step190390⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119584 : Forces 13 101 11 [1,6,0,0,4,0,0,8,9,10,2,3] [] Required := by
  refine priced 11 [(1,p 0x2688e628d2c418820c2),(1,p 0x2278c628b1c318818c2),(1,p 0x44d18c51618c6)] ?_
  decide +kernel

theorem step64949 : Forces 13 101 10 [1,6,0,0,4,0,0,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step119579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119580⟩, step119581⟩, True.intro⟩, step119582⟩, step119583⟩, True.intro⟩, True.intro⟩, step119584⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119585 : Forces 13 101 11 [1,6,0,0,4,0,0,8,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step119586 : Forces 13 101 11 [1,6,10,0,4,0,0,8,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0x4a523c63182108)] ?_
  decide +kernel

theorem step119587 : Forces 13 101 11 [1,6,0,10,4,0,0,8,0,9,2,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step119588 : Forces 13 101 11 [1,6,0,0,4,10,0,8,0,9,2,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step278147 : Forces 13 101 13 [1,6,0,0,4,0,10,8,0,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step278148 : Forces 13 101 13 [1,6,12,0,4,0,10,8,0,9,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step362548 : Forces 13 101 14 [1,6,0,12,4,0,10,8,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step435286 : Forces 13 101 16 [1,6,13,12,4,0,10,8,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step435287 : Forces 13 101 16 [1,6,13,12,4,15,10,8,0,9,2,3] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step435288 : Forces 13 101 16 [1,6,13,12,4,0,10,8,15,9,2,3] [] Required := by
  refine collision 2 5 8 12 29 ?_
  decide +kernel

theorem step410889 : Forces 13 101 15 [1,6,13,12,4,0,10,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step435286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435287⟩, True.intro⟩, True.intro⟩, step435288⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362549 : Forces 13 101 14 [1,6,13,12,4,0,10,8,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step410889
  decide +kernel

theorem step362550 : Forces 13 101 14 [1,6,0,12,4,13,10,8,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step435289 : Forces 13 101 16 [1,6,0,12,4,0,10,8,13,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step435290 : Forces 13 101 16 [1,6,15,12,4,0,10,8,13,9,2,3] [] Required := by
  refine collision 2 4 8 12 27 ?_
  decide +kernel

theorem step435291 : Forces 13 101 16 [1,6,0,12,4,15,10,8,13,9,2,3] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step410890 : Forces 13 101 15 [1,6,0,12,4,0,10,8,13,9,2,3] [] Required := by
  refine splitGap ?_ step435289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435290⟩, True.intro⟩, True.intro⟩, step435291⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362551 : Forces 13 101 14 [1,6,0,12,4,0,10,8,13,9,2,3] [] Required := by
  refine advance 9 12 ?_ step410890
  decide +kernel

theorem step278149 : Forces 13 101 13 [1,6,0,12,4,0,10,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step362548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362549⟩, True.intro⟩, True.intro⟩, step362550⟩, True.intro⟩, True.intro⟩, step362551⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362552 : Forces 13 101 14 [1,6,0,0,4,12,10,8,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step435292 : Forces 13 101 16 [1,6,13,0,4,12,10,8,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step435293 : Forces 13 101 16 [1,6,13,15,4,12,10,8,0,9,2,3] [] Required := by
  refine collision 1 4 4 8 34 ?_
  decide +kernel

theorem step435294 : Forces 13 101 16 [1,6,13,0,4,12,10,8,15,9,2,3] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step410891 : Forces 13 101 15 [1,6,13,0,4,12,10,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step435292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step435293⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362553 : Forces 13 101 14 [1,6,13,0,4,12,10,8,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step410891
  decide +kernel

theorem step362554 : Forces 13 101 14 [1,6,0,13,4,12,10,8,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step362555 : Forces 13 101 14 [1,6,0,0,4,12,10,8,13,9,2,3] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step278150 : Forces 13 101 13 [1,6,0,0,4,12,10,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step362552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362553⟩, step362554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362555⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362556 : Forces 13 101 14 [1,6,0,0,4,0,10,8,12,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step362557 : Forces 13 101 14 [1,6,13,0,4,0,10,8,12,9,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step435295 : Forces 13 101 16 [1,6,0,13,4,0,10,8,12,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step435296 : Forces 13 101 16 [1,6,15,13,4,0,10,8,12,9,2,3] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step435297 : Forces 13 101 16 [1,6,0,13,4,15,10,8,12,9,2,3] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step410892 : Forces 13 101 15 [1,6,0,13,4,0,10,8,12,9,2,3] [] Required := by
  refine splitGap ?_ step435295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435296⟩, True.intro⟩, True.intro⟩, step435297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362558 : Forces 13 101 14 [1,6,0,13,4,0,10,8,12,9,2,3] [] Required := by
  refine advance 9 12 ?_ step410892
  decide +kernel

theorem step362559 : Forces 13 101 14 [1,6,0,0,4,13,10,8,12,9,2,3] [] Required := by
  refine collision 5 7 8 11 23 ?_
  decide +kernel

theorem step278151 : Forces 13 101 13 [1,6,0,0,4,0,10,8,12,9,2,3] [] Required := by
  refine splitGap ?_ step362556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362557⟩, step362558⟩, True.intro⟩, step362559⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190392 : Forces 13 101 12 [1,6,0,0,4,0,10,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step278147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278148⟩, step278149⟩, True.intro⟩, step278150⟩, True.intro⟩, True.intro⟩, step278151⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119589 : Forces 13 101 11 [1,6,0,0,4,0,10,8,0,9,2,3] [] Required := by
  refine advance 9 11 ?_ step190392
  decide +kernel

theorem step119590 : Forces 13 101 11 [1,6,0,0,4,0,0,8,10,9,2,3] [] Required := by
  refine priced 11 [(1,p 0x2688e628d2c418820c2),(1,p 0x2278c628b1c318818c2),(1,p 0x44d18c51618c6)] ?_
  decide +kernel

theorem step64950 : Forces 13 101 10 [1,6,0,0,4,0,0,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step119585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119586⟩, step119587⟩, True.intro⟩, step119588⟩, step119589⟩, True.intro⟩, step119590⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64951 : Forces 13 101 10 [1,6,0,0,4,0,0,0,8,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step119591 : Forces 13 101 11 [1,6,9,0,4,0,0,0,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step119592 : Forces 13 101 11 [1,6,9,10,4,0,0,0,8,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x3262926534c83143988),(666,p 0x3262924d34473143188)] ?_
  decide +kernel

theorem step190393 : Forces 13 101 12 [1,6,9,0,4,10,0,0,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step190394 : Forces 13 101 12 [1,6,9,11,4,10,0,0,8,0,2,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step278152 : Forces 13 101 13 [1,6,9,0,4,10,11,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step278153 : Forces 13 101 13 [1,6,9,12,4,10,11,0,8,0,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step362560 : Forces 13 101 14 [1,6,9,0,4,10,11,12,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step362561 : Forces 13 101 14 [1,6,9,13,4,10,11,12,8,0,2,3] [] Required := by
  refine collision 0 5 5 8 33 ?_
  decide +kernel

theorem step362562 : Forces 13 101 14 [1,6,9,0,4,10,11,12,8,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step278154 : Forces 13 101 13 [1,6,9,0,4,10,11,12,8,0,2,3] [] Required := by
  refine splitGap ?_ step362560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362561⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278155 : Forces 13 101 13 [1,6,9,0,4,10,11,0,8,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step190395 : Forces 13 101 12 [1,6,9,0,4,10,11,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step278152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278153⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278154⟩, True.intro⟩, step278155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278156 : Forces 13 101 13 [1,6,9,0,4,10,0,11,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step278157 : Forces 13 101 13 [1,6,9,12,4,10,0,11,8,0,2,3] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step362563 : Forces 13 101 14 [1,6,9,0,4,10,12,11,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step362564 : Forces 13 101 14 [1,6,9,13,4,10,12,11,8,0,2,3] [] Required := by
  refine collision 0 5 5 8 33 ?_
  decide +kernel

theorem step362565 : Forces 13 101 14 [1,6,9,0,4,10,12,11,8,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step278158 : Forces 13 101 13 [1,6,9,0,4,10,12,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step362563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278159 : Forces 13 101 13 [1,6,9,0,4,10,0,11,8,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step190396 : Forces 13 101 12 [1,6,9,0,4,10,0,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step278156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278157⟩, True.intro⟩, True.intro⟩, step278158⟩, True.intro⟩, True.intro⟩, step278159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190397 : Forces 13 101 12 [1,6,9,0,4,10,0,0,8,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step119593 : Forces 13 101 11 [1,6,9,0,4,10,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step190393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190394⟩, True.intro⟩, True.intro⟩, step190395⟩, step190396⟩, True.intro⟩, step190397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190398 : Forces 13 101 12 [1,6,9,0,4,0,10,0,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step190399 : Forces 13 101 12 [1,6,9,11,4,0,10,0,8,0,2,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step190400 : Forces 13 101 12 [1,6,9,0,4,11,10,0,8,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step278160 : Forces 13 101 13 [1,6,9,0,4,0,10,11,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step278161 : Forces 13 101 13 [1,6,9,12,4,0,10,11,8,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step278162 : Forces 13 101 13 [1,6,9,0,4,12,10,11,8,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step278163 : Forces 13 101 13 [1,6,9,0,4,0,10,11,8,12,2,3] [] Required := by
  refine priced 2 [(1,p 0x3463142908)] ?_
  decide +kernel

theorem step190401 : Forces 13 101 12 [1,6,9,0,4,0,10,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step278160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278161⟩, True.intro⟩, step278162⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190402 : Forces 13 101 12 [1,6,9,0,4,0,10,0,8,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step119594 : Forces 13 101 11 [1,6,9,0,4,0,10,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step190398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190399⟩, True.intro⟩, step190400⟩, True.intro⟩, step190401⟩, True.intro⟩, step190402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190403 : Forces 13 101 12 [1,6,9,0,4,0,0,10,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step190404 : Forces 13 101 12 [1,6,9,11,4,0,0,10,8,0,2,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step190405 : Forces 13 101 12 [1,6,9,0,4,11,0,10,8,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step278164 : Forces 13 101 13 [1,6,9,0,4,0,11,10,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step278165 : Forces 13 101 13 [1,6,9,12,4,0,11,10,8,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step278166 : Forces 13 101 13 [1,6,9,0,4,12,11,10,8,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step278167 : Forces 13 101 13 [1,6,9,0,4,0,11,10,8,12,2,3] [] Required := by
  refine priced 2 [(1,p 0x3463142908)] ?_
  decide +kernel

theorem step190406 : Forces 13 101 12 [1,6,9,0,4,0,11,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step278164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278165⟩, True.intro⟩, step278166⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190407 : Forces 13 101 12 [1,6,9,0,4,0,0,10,8,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step119595 : Forces 13 101 11 [1,6,9,0,4,0,0,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step190403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190404⟩, True.intro⟩, step190405⟩, step190406⟩, True.intro⟩, True.intro⟩, step190407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119596 : Forces 13 101 11 [1,6,9,0,4,0,0,0,8,10,2,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step64952 : Forces 13 101 10 [1,6,9,0,4,0,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step119591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119592⟩, True.intro⟩, step119593⟩, step119594⟩, step119595⟩, True.intro⟩, step119596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119597 : Forces 13 101 11 [1,6,0,9,4,0,0,0,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step119598 : Forces 13 101 11 [1,6,10,9,4,0,0,0,8,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x3262926534c83143988),(666,p 0x3262924d34473143188)] ?_
  decide +kernel

theorem step190408 : Forces 13 101 12 [1,6,0,9,4,10,0,0,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step190409 : Forces 13 101 12 [1,6,11,9,4,10,0,0,8,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step278168 : Forces 13 101 13 [1,6,0,9,4,10,11,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step278169 : Forces 13 101 13 [1,6,12,9,4,10,11,0,8,0,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step278170 : Forces 13 101 13 [1,6,0,9,4,10,11,12,8,0,2,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step278171 : Forces 13 101 13 [1,6,0,9,4,10,11,0,8,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step190410 : Forces 13 101 12 [1,6,0,9,4,10,11,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step278168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278169⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278170⟩, True.intro⟩, step278171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278172 : Forces 13 101 13 [1,6,0,9,4,10,0,11,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step278173 : Forces 13 101 13 [1,6,12,9,4,10,0,11,8,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step278174 : Forces 13 101 13 [1,6,0,9,4,10,12,11,8,0,2,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step278175 : Forces 13 101 13 [1,6,0,9,4,10,0,11,8,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step190411 : Forces 13 101 12 [1,6,0,9,4,10,0,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step278172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278173⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278174⟩, True.intro⟩, True.intro⟩, step278175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190412 : Forces 13 101 12 [1,6,0,9,4,10,0,0,8,11,2,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step119599 : Forces 13 101 11 [1,6,0,9,4,10,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step190408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190409⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190410⟩, step190411⟩, True.intro⟩, step190412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190413 : Forces 13 101 12 [1,6,0,9,4,0,10,0,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step190414 : Forces 13 101 12 [1,6,11,9,4,0,10,0,8,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step278176 : Forces 13 101 13 [1,6,0,9,4,11,10,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step278177 : Forces 13 101 13 [1,6,12,9,4,11,10,0,8,0,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step410893 : Forces 13 101 15 [1,6,0,9,4,11,10,12,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410894 : Forces 13 101 15 [1,6,14,9,4,11,10,12,8,0,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step410895 : Forces 13 101 15 [1,6,0,9,4,11,10,12,8,14,2,3] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step362566 : Forces 13 101 14 [1,6,0,9,4,11,10,12,8,0,2,3] [] Required := by
  refine splitGap ?_ step410893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410894⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278178 : Forces 13 101 13 [1,6,0,9,4,11,10,12,8,0,2,3] [] Required := by
  refine advance 3 5 ?_ step362566
  decide +kernel

theorem step278179 : Forces 13 101 13 [1,6,0,9,4,11,10,0,8,12,2,3] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step190415 : Forces 13 101 12 [1,6,0,9,4,11,10,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step278176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278177⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278178⟩, True.intro⟩, step278179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278180 : Forces 13 101 13 [1,6,0,9,4,0,10,11,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step278181 : Forces 13 101 13 [1,6,12,9,4,0,10,11,8,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step410896 : Forces 13 101 15 [1,6,0,9,4,12,10,11,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410897 : Forces 13 101 15 [1,6,14,9,4,12,10,11,8,0,2,3] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step410898 : Forces 13 101 15 [1,6,0,9,4,12,10,11,8,14,2,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step362567 : Forces 13 101 14 [1,6,0,9,4,12,10,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step410896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410897⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278182 : Forces 13 101 13 [1,6,0,9,4,12,10,11,8,0,2,3] [] Required := by
  refine advance 3 5 ?_ step362567
  decide +kernel

theorem step435298 : Forces 13 101 16 [1,6,0,9,4,0,10,11,8,12,2,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step435299 : Forces 13 101 16 [1,6,15,9,4,0,10,11,8,12,2,3] [] Required := by
  refine collision 0 3 8 11 22 ?_
  decide +kernel

theorem step435300 : Forces 13 101 16 [1,6,0,9,4,15,10,11,8,12,2,3] [] Required := by
  refine collision 5 7 8 12 25 ?_
  decide +kernel

theorem step410899 : Forces 13 101 15 [1,6,0,9,4,0,10,11,8,12,2,3] [] Required := by
  refine splitGap ?_ step435298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435299⟩, True.intro⟩, True.intro⟩, step435300⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362568 : Forces 13 101 14 [1,6,0,9,4,0,10,11,8,12,2,3] [] Required := by
  refine advance 9 11 ?_ step410899
  decide +kernel

theorem step278183 : Forces 13 101 13 [1,6,0,9,4,0,10,11,8,12,2,3] [] Required := by
  refine advance 3 5 ?_ step362568
  decide +kernel

theorem step190416 : Forces 13 101 12 [1,6,0,9,4,0,10,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step278180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278181⟩, True.intro⟩, True.intro⟩, step278182⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190417 : Forces 13 101 12 [1,6,0,9,4,0,10,0,8,11,2,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step119600 : Forces 13 101 11 [1,6,0,9,4,0,10,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step190413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190414⟩, True.intro⟩, True.intro⟩, step190415⟩, True.intro⟩, step190416⟩, True.intro⟩, step190417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190418 : Forces 13 101 12 [1,6,0,9,4,0,0,10,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step190419 : Forces 13 101 12 [1,6,11,9,4,0,0,10,8,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step278184 : Forces 13 101 13 [1,6,0,9,4,11,0,10,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step278185 : Forces 13 101 13 [1,6,12,9,4,11,0,10,8,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step410900 : Forces 13 101 15 [1,6,0,9,4,11,12,10,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410901 : Forces 13 101 15 [1,6,14,9,4,11,12,10,8,0,2,3] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step410902 : Forces 13 101 15 [1,6,0,9,4,11,12,10,8,14,2,3] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step362569 : Forces 13 101 14 [1,6,0,9,4,11,12,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step410900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410901⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278186 : Forces 13 101 13 [1,6,0,9,4,11,12,10,8,0,2,3] [] Required := by
  refine advance 3 5 ?_ step362569
  decide +kernel

theorem step278187 : Forces 13 101 13 [1,6,0,9,4,11,0,10,8,12,2,3] [] Required := by
  refine priced 1 [(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step190420 : Forces 13 101 12 [1,6,0,9,4,11,0,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step278184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278185⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278186⟩, True.intro⟩, True.intro⟩, step278187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278188 : Forces 13 101 13 [1,6,0,9,4,0,11,10,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step278189 : Forces 13 101 13 [1,6,12,9,4,0,11,10,8,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step410903 : Forces 13 101 15 [1,6,0,9,4,12,11,10,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410904 : Forces 13 101 15 [1,6,14,9,4,12,11,10,8,0,2,3] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step410905 : Forces 13 101 15 [1,6,0,9,4,12,11,10,8,14,2,3] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step362570 : Forces 13 101 14 [1,6,0,9,4,12,11,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step410903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278190 : Forces 13 101 13 [1,6,0,9,4,12,11,10,8,0,2,3] [] Required := by
  refine advance 3 5 ?_ step362570
  decide +kernel

theorem step435301 : Forces 13 101 16 [1,6,0,9,4,0,11,10,8,12,2,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step435302 : Forces 13 101 16 [1,6,15,9,4,0,11,10,8,12,2,3] [] Required := by
  refine collision 0 3 8 11 22 ?_
  decide +kernel

theorem step435303 : Forces 13 101 16 [1,6,0,9,4,15,11,10,8,12,2,3] [] Required := by
  refine collision 4 7 7 10 30 ?_
  decide +kernel

theorem step410906 : Forces 13 101 15 [1,6,0,9,4,0,11,10,8,12,2,3] [] Required := by
  refine splitGap ?_ step435301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435302⟩, True.intro⟩, True.intro⟩, step435303⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362571 : Forces 13 101 14 [1,6,0,9,4,0,11,10,8,12,2,3] [] Required := by
  refine advance 9 11 ?_ step410906
  decide +kernel

theorem step278191 : Forces 13 101 13 [1,6,0,9,4,0,11,10,8,12,2,3] [] Required := by
  refine advance 3 5 ?_ step362571
  decide +kernel

theorem step190421 : Forces 13 101 12 [1,6,0,9,4,0,11,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step278188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278189⟩, True.intro⟩, True.intro⟩, step278190⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190422 : Forces 13 101 12 [1,6,0,9,4,0,0,10,8,11,2,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step119601 : Forces 13 101 11 [1,6,0,9,4,0,0,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step190418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190419⟩, True.intro⟩, True.intro⟩, step190420⟩, step190421⟩, True.intro⟩, True.intro⟩, step190422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119602 : Forces 13 101 11 [1,6,0,9,4,0,0,0,8,10,2,3] [] Required := by
  refine priced 10 [(1,p 0x65344731439882c518828c2),(1,p 0x44f34631418c6),(1,p 0x89e318c)] ?_
  decide +kernel

theorem step64953 : Forces 13 101 10 [1,6,0,9,4,0,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step119597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119598⟩, True.intro⟩, True.intro⟩, step119599⟩, step119600⟩, step119601⟩, True.intro⟩, step119602⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
