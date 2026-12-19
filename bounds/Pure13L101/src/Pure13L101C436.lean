import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5892 : Forces 13 101 7 [1,0,0,4,0,0,0,2,0,0,5,3] [6] Required := by
  refine priced 18 [(1,p 0xcb262504d34472905962882),(1,p 0xcb24a504d13c62904922082),(1,p 0xca64a5044f34529038e1882)] ?_
  decide +kernel

theorem step60292 : Forces 13 101 10 [1,6,0,4,0,0,0,2,0,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step60293 : Forces 13 101 10 [1,6,9,4,0,0,0,2,0,0,5,3] [] Required := by
  refine priced 10002 [(426,p 0x32c9894134d118a40c51852882942),(212,p 0xcae5a504d13462902946),(1277,p 0x65325282279a2948),(851,p 0x154c94a089a294a)] ?_
  decide +kernel

theorem step60294 : Forces 13 101 10 [1,6,0,4,9,0,0,2,0,0,5,3] [] Required := by
  refine priced 9996 [(345,p 0x32c989417448314418834518828c2),(345,p 0x32c989413448314418834518828c2),(344,p 0x32c98941344831441882c518828c2)] ?_
  decide +kernel

theorem step112891 : Forces 13 101 11 [1,6,0,4,0,9,0,2,0,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step112892 : Forces 13 101 11 [1,6,10,4,0,9,0,2,0,0,5,3] [] Required := by
  refine priced 5 [(1,p 0x65529282641cc3462902946)] ?_
  decide +kernel

theorem step112893 : Forces 13 101 11 [1,6,0,4,10,9,0,2,0,0,5,3] [] Required := by
  refine priced 12 [(1,p 0x1964c4a0b92730839441c834618830c2)] ?_
  decide +kernel

theorem step180549 : Forces 13 101 12 [1,6,0,4,0,9,10,2,0,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step180550 : Forces 13 101 12 [1,6,11,4,0,9,10,2,0,0,5,3] [] Required := by
  refine collision 1 4 5 8 21 ?_
  decide +kernel

theorem step180551 : Forces 13 101 12 [1,6,0,4,11,9,10,2,0,0,5,3] [] Required := by
  refine priced 10000 [(455,p 0x32c98940a49c4a4c34618830c2),(454,p 0x32c98940a49c4a4c34518828c2),(909,p 0x5294)] ?_
  decide +kernel

theorem step408358 : Forces 13 101 15 [1,6,0,4,0,9,10,2,11,0,5,3] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step408359 : Forces 13 101 15 [1,6,14,4,0,9,10,2,11,0,5,3] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step408360 : Forces 13 101 15 [1,6,0,4,14,9,10,2,11,0,5,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step408361 : Forces 13 101 15 [1,6,0,4,0,9,10,2,11,14,5,3] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step357939 : Forces 13 101 14 [1,6,0,4,0,9,10,2,11,0,5,3] [] Required := by
  refine splitGap ?_ step408358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408359⟩, True.intro⟩, step408360⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268465 : Forces 13 101 13 [1,6,0,4,0,9,10,2,11,0,5,3] [] Required := by
  refine advance 7 9 ?_ step357939
  decide +kernel

theorem step180552 : Forces 13 101 12 [1,6,0,4,0,9,10,2,11,0,5,3] [] Required := by
  refine advance 6 8 ?_ step268465
  decide +kernel

theorem step180553 : Forces 13 101 12 [1,6,0,4,0,9,10,2,0,11,5,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step112894 : Forces 13 101 11 [1,6,0,4,0,9,10,2,0,0,5,3] [] Required := by
  refine splitGap ?_ step180549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180550⟩, True.intro⟩, step180551⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180552⟩, step180553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180554 : Forces 13 101 12 [1,6,0,4,0,9,0,2,10,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step180555 : Forces 13 101 12 [1,6,11,4,0,9,0,2,10,0,5,3] [] Required := by
  refine priced 5 [(1,p 0x32529229482641cc3462902946)] ?_
  decide +kernel

theorem step180556 : Forces 13 101 12 [1,6,0,4,11,9,0,2,10,0,5,3] [] Required := by
  refine priced 28 [(1,p 0xc98a48c520a92730939441c834518828c2),(2,p 0x64c52462904c939841ca2c518828c2)] ?_
  decide +kernel

theorem step180557 : Forces 13 101 12 [1,6,0,4,0,9,11,2,10,0,5,3] [] Required := by
  refine priced 9997 [(714,p 0x64c52462902d4722414834518828c2),(357,p 0x325a9229481a314824418820c2),(715,p 0x18c6)] ?_
  decide +kernel

theorem step180558 : Forces 13 101 12 [1,6,0,4,0,9,0,2,10,11,5,3] [] Required := by
  refine priced 7 [(1,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step112895 : Forces 13 101 11 [1,6,0,4,0,9,0,2,10,0,5,3] [] Required := by
  refine splitGap ?_ step180554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180555⟩, True.intro⟩, step180556⟩, True.intro⟩, step180557⟩, True.intro⟩, True.intro⟩, step180558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180559 : Forces 13 101 12 [1,6,0,4,0,9,0,2,0,10,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step180560 : Forces 13 101 12 [1,6,11,4,0,9,0,2,0,10,5,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step180561 : Forces 13 101 12 [1,6,0,4,11,9,0,2,0,10,5,3] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step268466 : Forces 13 101 13 [1,6,0,4,0,9,11,2,0,10,5,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step268467 : Forces 13 101 13 [1,6,12,4,0,9,11,2,0,10,5,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step408362 : Forces 13 101 15 [1,6,0,4,12,9,11,2,0,10,5,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step408363 : Forces 13 101 15 [1,6,14,4,12,9,11,2,0,10,5,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step408364 : Forces 13 101 15 [1,6,0,4,12,9,11,2,14,10,5,3] [] Required := by
  refine collision 4 7 8 12 32 ?_
  decide +kernel

theorem step357940 : Forces 13 101 14 [1,6,0,4,12,9,11,2,0,10,5,3] [] Required := by
  refine splitGap ?_ step408362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408363⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408364⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268468 : Forces 13 101 13 [1,6,0,4,12,9,11,2,0,10,5,3] [] Required := by
  refine advance 6 8 ?_ step357940
  decide +kernel

theorem step268469 : Forces 13 101 13 [1,6,0,4,0,9,11,2,12,10,5,3] [] Required := by
  refine collision 5 8 8 10 22 ?_
  decide +kernel

theorem step180562 : Forces 13 101 12 [1,6,0,4,0,9,11,2,0,10,5,3] [] Required := by
  refine splitGap ?_ step268466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268467⟩, True.intro⟩, step268468⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268469⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180563 : Forces 13 101 12 [1,6,0,4,0,9,0,2,11,10,5,3] [] Required := by
  refine priced 7 [(1,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step112896 : Forces 13 101 11 [1,6,0,4,0,9,0,2,0,10,5,3] [] Required := by
  refine splitGap ?_ step180559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180560⟩, True.intro⟩, step180561⟩, True.intro⟩, step180562⟩, True.intro⟩, step180563⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60295 : Forces 13 101 10 [1,6,0,4,0,9,0,2,0,0,5,3] [] Required := by
  refine splitGap ?_ step112891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112892⟩, True.intro⟩, step112893⟩, True.intro⟩, step112894⟩, True.intro⟩, step112895⟩, step112896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112897 : Forces 13 101 11 [1,6,0,4,0,0,9,2,0,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step112898 : Forces 13 101 11 [1,6,10,4,0,0,9,2,0,0,5,3] [] Required := by
  refine priced 3 [(1,p 0x32992940949c8962948)] ?_
  decide +kernel

theorem step112899 : Forces 13 101 11 [1,6,0,4,10,0,9,2,0,0,5,3] [] Required := by
  refine priced 11 [(1,p 0x1964c4a0524e4c8314418834518828c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step268470 : Forces 13 101 13 [1,6,0,4,0,10,9,2,0,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step268471 : Forces 13 101 13 [1,6,12,4,0,10,9,2,0,0,5,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step268472 : Forces 13 101 13 [1,6,0,4,12,10,9,2,0,0,5,3] [] Required := by
  refine priced 10001 [(851,p 0x32c98940a49c4a4c34518828c2),(213,p 0x194c94a04a4e2c418820c2)] ?_
  decide +kernel

theorem step268473 : Forces 13 101 13 [1,6,0,4,0,10,9,2,12,0,5,3] [] Required := by
  refine priced 84 [(1,p 0xc98a48c520628e294622414834518828c2),(5,p 0x64c52462902d4722414834518828c2),(4,p 0x1929491a294824418820c2)] ?_
  decide +kernel

theorem step357941 : Forces 13 101 14 [1,6,0,4,0,10,9,2,0,12,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step357942 : Forces 13 101 14 [1,6,13,4,0,10,9,2,0,12,5,3] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step357943 : Forces 13 101 14 [1,6,0,4,13,10,9,2,0,12,5,3] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step357944 : Forces 13 101 14 [1,6,0,4,0,10,9,2,13,12,5,3] [] Required := by
  refine priced 10002 [(556,p 0x22394824418820c2),(555,p 0x1e394824418820c2),(556,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step268474 : Forces 13 101 13 [1,6,0,4,0,10,9,2,0,12,5,3] [] Required := by
  refine splitGap ?_ step357941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357942⟩, True.intro⟩, step357943⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357944⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180564 : Forces 13 101 12 [1,6,0,4,0,10,9,2,0,0,5,3] [] Required := by
  refine splitGap ?_ step268470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268471⟩, True.intro⟩, step268472⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268473⟩, step268474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112900 : Forces 13 101 11 [1,6,0,4,0,10,9,2,0,0,5,3] [] Required := by
  refine advance 6 8 ?_ step180564
  decide +kernel

theorem step112901 : Forces 13 101 11 [1,6,0,4,0,0,9,2,10,0,5,3] [] Required := by
  refine priced 10003 [(698,p 0x19314918a40b51c9a2414834518828c2),(465,p 0xc94a48a52089a294824418820c2),(232,p 0x34529418c6),(233,p 0x318c)] ?_
  decide +kernel

theorem step268475 : Forces 13 101 13 [1,6,0,4,0,0,9,2,0,10,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step268476 : Forces 13 101 13 [1,6,12,4,0,0,9,2,0,10,5,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step357945 : Forces 13 101 14 [1,6,0,4,12,0,9,2,0,10,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step357946 : Forces 13 101 14 [1,6,13,4,12,0,9,2,0,10,5,3] [] Required := by
  refine priced 2 [(1,p 0x4c94a0398c)] ?_
  decide +kernel

theorem step408365 : Forces 13 101 15 [1,6,0,4,12,13,9,2,0,10,5,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step408366 : Forces 13 101 15 [1,6,14,4,12,13,9,2,0,10,5,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step408367 : Forces 13 101 15 [1,6,0,4,12,13,9,2,14,10,5,3] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step357947 : Forces 13 101 14 [1,6,0,4,12,13,9,2,0,10,5,3] [] Required := by
  refine splitGap ?_ step408365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408366⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408367⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357948 : Forces 13 101 14 [1,6,0,4,12,0,9,2,13,10,5,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step268477 : Forces 13 101 13 [1,6,0,4,12,0,9,2,0,10,5,3] [] Required := by
  refine splitGap ?_ step357945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357946⟩, True.intro⟩, True.intro⟩, step357947⟩, True.intro⟩, True.intro⟩, step357948⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357949 : Forces 13 101 14 [1,6,0,4,0,12,9,2,0,10,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step357950 : Forces 13 101 14 [1,6,13,4,0,12,9,2,0,10,5,3] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step408368 : Forces 13 101 15 [1,6,0,4,13,12,9,2,0,10,5,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step408369 : Forces 13 101 15 [1,6,14,4,13,12,9,2,0,10,5,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step408370 : Forces 13 101 15 [1,6,0,4,13,12,9,2,14,10,5,3] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step357951 : Forces 13 101 14 [1,6,0,4,13,12,9,2,0,10,5,3] [] Required := by
  refine splitGap ?_ step408368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408369⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408370⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357952 : Forces 13 101 14 [1,6,0,4,0,12,9,2,13,10,5,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step268478 : Forces 13 101 13 [1,6,0,4,0,12,9,2,0,10,5,3] [] Required := by
  refine splitGap ?_ step357949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357950⟩, True.intro⟩, step357951⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357952⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268479 : Forces 13 101 13 [1,6,0,4,0,0,9,2,12,10,5,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step180565 : Forces 13 101 12 [1,6,0,4,0,0,9,2,0,10,5,3] [] Required := by
  refine splitGap ?_ step268475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268476⟩, True.intro⟩, step268477⟩, step268478⟩, True.intro⟩, True.intro⟩, step268479⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112902 : Forces 13 101 11 [1,6,0,4,0,0,9,2,0,10,5,3] [] Required := by
  refine advance 6 8 ?_ step180565
  decide +kernel

theorem step60296 : Forces 13 101 10 [1,6,0,4,0,0,9,2,0,0,5,3] [] Required := by
  refine splitGap ?_ step112897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112898⟩, True.intro⟩, step112899⟩, step112900⟩, True.intro⟩, True.intro⟩, step112901⟩, step112902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60297 : Forces 13 101 10 [1,6,0,4,0,0,0,2,9,0,5,3] [] Required := by
  refine priced 10002 [(789,p 0x32629231482a9a2394834518828c2),(264,p 0x3262922d482699a31482c418820c2),(263,p 0x44631818c6)] ?_
  decide +kernel

theorem step112903 : Forces 13 101 11 [1,6,0,4,0,0,0,2,0,9,5,3] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step112904 : Forces 13 101 11 [1,6,10,4,0,0,0,2,0,9,5,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step112905 : Forces 13 101 11 [1,6,0,4,10,0,0,2,0,9,5,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step180566 : Forces 13 101 12 [1,6,0,4,0,10,0,2,0,9,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step180567 : Forces 13 101 12 [1,6,11,4,0,10,0,2,0,9,5,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step268480 : Forces 13 101 13 [1,6,0,4,11,10,0,2,0,9,5,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step268481 : Forces 13 101 13 [1,6,12,4,11,10,0,2,0,9,5,3] [] Required := by
  refine priced 4 [(1,p 0x1529282241cc)] ?_
  decide +kernel

theorem step268482 : Forces 13 101 13 [1,6,0,4,11,10,12,2,0,9,5,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step268483 : Forces 13 101 13 [1,6,0,4,11,10,0,2,12,9,5,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step180568 : Forces 13 101 12 [1,6,0,4,11,10,0,2,0,9,5,3] [] Required := by
  refine splitGap ?_ step268480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268481⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268482⟩, True.intro⟩, step268483⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268484 : Forces 13 101 13 [1,6,0,4,0,10,11,2,0,9,5,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step268485 : Forces 13 101 13 [1,6,12,4,0,10,11,2,0,9,5,3] [] Required := by
  refine collision 0 4 5 8 23 ?_
  decide +kernel

theorem step433972 : Forces 13 101 16 [1,6,0,4,12,10,11,2,0,9,5,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433973 : Forces 13 101 16 [1,6,15,4,12,10,11,2,0,9,5,3] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step433974 : Forces 13 101 16 [1,6,0,4,12,10,11,2,15,9,5,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step408371 : Forces 13 101 15 [1,6,0,4,12,10,11,2,0,9,5,3] [] Required := by
  refine splitGap ?_ step433972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357953 : Forces 13 101 14 [1,6,0,4,12,10,11,2,0,9,5,3] [] Required := by
  refine advance 9 11 ?_ step408371
  decide +kernel

theorem step268486 : Forces 13 101 13 [1,6,0,4,12,10,11,2,0,9,5,3] [] Required := by
  refine advance 6 8 ?_ step357953
  decide +kernel

theorem step268487 : Forces 13 101 13 [1,6,0,4,0,10,11,2,12,9,5,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step180569 : Forces 13 101 12 [1,6,0,4,0,10,11,2,0,9,5,3] [] Required := by
  refine splitGap ?_ step268484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268485⟩, True.intro⟩, step268486⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268487⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180570 : Forces 13 101 12 [1,6,0,4,0,10,0,2,11,9,5,3] [] Required := by
  refine priced 7 [(1,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step112906 : Forces 13 101 11 [1,6,0,4,0,10,0,2,0,9,5,3] [] Required := by
  refine splitGap ?_ step180566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180567⟩, True.intro⟩, step180568⟩, True.intro⟩, step180569⟩, True.intro⟩, step180570⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180571 : Forces 13 101 12 [1,6,0,4,0,0,10,2,0,9,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step180572 : Forces 13 101 12 [1,6,11,4,0,0,10,2,0,9,5,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step357954 : Forces 13 101 14 [1,6,0,4,11,0,10,2,0,9,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step357955 : Forces 13 101 14 [1,6,13,4,11,0,10,2,0,9,5,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step445105 : Forces 13 101 17 [1,6,0,4,11,13,10,2,0,9,5,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445106 : Forces 13 101 17 [1,6,16,4,11,13,10,2,0,9,5,3] [] Required := by
  refine collision 0 3 5 7 23 ?_
  decide +kernel

theorem step445107 : Forces 13 101 17 [1,6,0,4,11,13,10,2,16,9,5,3] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step433975 : Forces 13 101 16 [1,6,0,4,11,13,10,2,0,9,5,3] [] Required := by
  refine splitGap ?_ step445105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445106⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445107⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408372 : Forces 13 101 15 [1,6,0,4,11,13,10,2,0,9,5,3] [] Required := by
  refine advance 3 5 ?_ step433975
  decide +kernel

theorem step357956 : Forces 13 101 14 [1,6,0,4,11,13,10,2,0,9,5,3] [] Required := by
  refine advance 9 11 ?_ step408372
  decide +kernel

theorem step357957 : Forces 13 101 14 [1,6,0,4,11,0,10,2,13,9,5,3] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step268488 : Forces 13 101 13 [1,6,0,4,11,0,10,2,0,9,5,3] [] Required := by
  refine splitGap ?_ step357954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357955⟩, True.intro⟩, True.intro⟩, step357956⟩, True.intro⟩, True.intro⟩, step357957⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180573 : Forces 13 101 12 [1,6,0,4,11,0,10,2,0,9,5,3] [] Required := by
  refine advance 6 8 ?_ step268488
  decide +kernel

theorem step357958 : Forces 13 101 14 [1,6,0,4,0,11,10,2,0,9,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step357959 : Forces 13 101 14 [1,6,13,4,0,11,10,2,0,9,5,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step357960 : Forces 13 101 14 [1,6,0,4,13,11,10,2,0,9,5,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step357961 : Forces 13 101 14 [1,6,0,4,0,11,10,2,13,9,5,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step268489 : Forces 13 101 13 [1,6,0,4,0,11,10,2,0,9,5,3] [] Required := by
  refine splitGap ?_ step357958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357959⟩, True.intro⟩, step357960⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357961⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180574 : Forces 13 101 12 [1,6,0,4,0,11,10,2,0,9,5,3] [] Required := by
  refine advance 6 8 ?_ step268489
  decide +kernel

theorem step180575 : Forces 13 101 12 [1,6,0,4,0,0,10,2,11,9,5,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step112907 : Forces 13 101 11 [1,6,0,4,0,0,10,2,0,9,5,3] [] Required := by
  refine splitGap ?_ step180571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180572⟩, True.intro⟩, step180573⟩, step180574⟩, True.intro⟩, True.intro⟩, step180575⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112908 : Forces 13 101 11 [1,6,0,4,0,0,0,2,10,9,5,3] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step60298 : Forces 13 101 10 [1,6,0,4,0,0,0,2,0,9,5,3] [] Required := by
  refine splitGap ?_ step112903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112904⟩, True.intro⟩, step112905⟩, step112906⟩, step112907⟩, True.intro⟩, step112908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28133 : Forces 13 101 9 [1,6,0,4,0,0,0,2,0,0,5,3] [] Required := by
  refine splitGap ?_ step60292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60293⟩, True.intro⟩, step60294⟩, step60295⟩, step60296⟩, True.intro⟩, step60297⟩, step60298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12836 : Forces 13 101 8 [1,6,0,4,0,0,0,2,0,0,5,3] [] Required := by
  refine advance 10 12 ?_ step28133
  decide +kernel

theorem step5893 : Forces 13 101 7 [1,6,0,4,0,0,0,2,0,0,5,3] [] Required := by
  refine advance 0 2 ?_ step12836
  decide +kernel

theorem step5894 : Forces 13 101 7 [1,0,6,4,0,0,0,2,0,0,5,3] [] Required := by
  refine priced 10001 [(114,p 0x659312832ba2414820a31a3082),(113,p 0x6593128269a2394818a3162882),(228,p 0x6593128269a2394814a3162882),(113,p 0x6593128269a2314814a3122082),(114,p 0x6572d282699a314814a3122082),(113,p 0x6572d282689a314814a3122082),(682,p 0x65525282289a294814a3122082)] ?_
  decide +kernel

theorem step5895 : Forces 13 101 7 [1,0,0,4,6,0,0,2,0,0,5,3] [] Required := by
  refine priced 10003 [(526,p 0x65931282699062883106962882),(527,p 0x65931282689062873105962882)] ?_
  decide +kernel

theorem step12837 : Forces 13 101 8 [1,0,0,4,0,6,0,2,0,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step12838 : Forces 13 101 8 [1,7,0,4,0,6,0,2,0,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step12839 : Forces 13 101 8 [1,0,7,4,0,6,0,2,0,0,5,3] [] Required := by
  refine priced 10003 [(667,p 0x32c98941324e622394818a3122082),(1000,p 0x195494a0890730d18a4122082)] ?_
  decide +kernel

theorem step12840 : Forces 13 101 8 [1,0,0,4,7,6,0,2,0,0,5,3] [] Required := by
  refine priced 10004 [(192,p 0x32c98941524e610728839069a3082),(577,p 0x32c98941524e61072883906962882),(193,p 0x32c98941120e61072883906962882)] ?_
  decide +kernel

theorem step12841 : Forces 13 101 8 [1,0,0,4,0,6,7,2,0,0,5,3] [] Required := by
  refine priced 10000 [(500,p 0x32c98940c49c624c4c829089a3082),(667,p 0xca64a502c529048e1882),(166,p 0xc92948529448a1082)] ?_
  decide +kernel

theorem step12842 : Forces 13 101 8 [1,0,0,4,0,6,0,2,7,0,5,3] [] Required := by
  refine priced 9999 [(370,p 0x32629231482a51cc4c829079a3082),(371,p 0x32629231482649cc3c62906922082),(370,p 0x32629229482649cc3462904922082),(926,p 0xa1082)] ?_
  decide +kernel

theorem step60299 : Forces 13 101 10 [1,0,0,4,0,6,0,2,0,7,5,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step180576 : Forces 13 101 12 [1,9,0,4,0,6,0,2,0,7,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step180577 : Forces 13 101 12 [1,9,11,4,0,6,0,2,0,7,5,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step180578 : Forces 13 101 12 [1,9,0,4,11,6,0,2,0,7,5,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step408373 : Forces 13 101 15 [1,9,0,4,0,6,11,2,0,7,5,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step445108 : Forces 13 101 17 [1,9,14,4,0,6,11,2,0,7,5,3] [16] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step451012 : Forces 13 101 22 [1,9,14,4,16,6,11,2,0,7,5,3] [21] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step451013 : Forces 13 101 22 [1,9,14,4,16,6,11,2,21,7,5,3] [] Required := by
  refine collision 4 7 8 11 33 ?_
  decide +kernel

theorem step450993 : Forces 13 101 21 [1,9,14,4,16,6,11,2,0,7,5,3] [] Required := by
  refine splitGap ?_ step451012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step451013⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step450893 : Forces 13 101 20 [1,9,14,4,16,6,11,2,0,7,5,3] [] Required := by
  refine advance 3 5 ?_ step450993
  decide +kernel

theorem step450528 : Forces 13 101 19 [1,9,14,4,16,6,11,2,0,7,5,3] [] Required := by
  refine advance 5 8 ?_ step450893
  decide +kernel

theorem step449389 : Forces 13 101 18 [1,9,14,4,16,6,11,2,0,7,5,3] [] Required := by
  refine advance 2 4 ?_ step450528
  decide +kernel

theorem step445109 : Forces 13 101 17 [1,9,14,4,16,6,11,2,0,7,5,3] [] Required := by
  refine advance 5 7 ?_ step449389
  decide +kernel

theorem step445110 : Forces 13 101 17 [1,9,14,4,0,6,11,2,16,7,5,3] [] Required := by
  refine collision 0 4 8 11 28 ?_
  decide +kernel

theorem step433976 : Forces 13 101 16 [1,9,14,4,0,6,11,2,0,7,5,3] [] Required := by
  refine splitGap ?_ step445108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445109⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445110⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408374 : Forces 13 101 15 [1,9,14,4,0,6,11,2,0,7,5,3] [] Required := by
  refine advance 9 12 ?_ step433976
  decide +kernel

theorem step408375 : Forces 13 101 15 [1,9,0,4,14,6,11,2,0,7,5,3] [] Required := by
  refine priced 9997 [(833,p 0xc98940a49c524c34518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step408376 : Forces 13 101 15 [1,9,0,4,0,6,11,2,14,7,5,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step357962 : Forces 13 101 14 [1,9,0,4,0,6,11,2,0,7,5,3] [] Required := by
  refine splitGap ?_ step408373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408374⟩, True.intro⟩, step408375⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408376⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268490 : Forces 13 101 13 [1,9,0,4,0,6,11,2,0,7,5,3] [] Required := by
  refine advance 6 8 ?_ step357962
  decide +kernel

theorem step180579 : Forces 13 101 12 [1,9,0,4,0,6,11,2,0,7,5,3] [] Required := by
  refine advance 9 11 ?_ step268490
  decide +kernel

theorem step180580 : Forces 13 101 12 [1,9,0,4,0,6,0,2,11,7,5,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step112909 : Forces 13 101 11 [1,9,0,4,0,6,0,2,0,7,5,3] [] Required := by
  refine splitGap ?_ step180576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180577⟩, True.intro⟩, step180578⟩, True.intro⟩, step180579⟩, True.intro⟩, step180580⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60300 : Forces 13 101 10 [1,9,0,4,0,6,0,2,0,7,5,3] [] Required := by
  refine advance 0 2 ?_ step112909
  decide +kernel

theorem step60301 : Forces 13 101 10 [1,0,9,4,0,6,0,2,0,7,5,3] [] Required := by
  refine priced 10000 [(526,p 0xc98941524e622394818a3122082),(1053,p 0xa94941120e61a314814a3122082),(263,p 0x20e70a1082)] ?_
  decide +kernel

theorem step60302 : Forces 13 101 10 [1,0,0,4,9,6,0,2,0,7,5,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step60303 : Forces 13 101 10 [1,0,0,4,0,6,9,2,0,7,5,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step60304 : Forces 13 101 10 [1,0,0,4,0,6,0,2,9,7,5,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step28134 : Forces 13 101 9 [1,0,0,4,0,6,0,2,0,7,5,3] [] Required := by
  refine splitGap ?_ step60299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step60300⟩, step60301⟩, True.intro⟩, step60302⟩, True.intro⟩, step60303⟩, True.intro⟩, step60304⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12843 : Forces 13 101 8 [1,0,0,4,0,6,0,2,0,7,5,3] [] Required := by
  refine advance 10 12 ?_ step28134
  decide +kernel

theorem step5896 : Forces 13 101 7 [1,0,0,4,0,6,0,2,0,0,5,3] [] Required := by
  refine splitGap ?_ step12837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12838⟩, step12839⟩, True.intro⟩, step12840⟩, True.intro⟩, step12841⟩, True.intro⟩, step12842⟩, step12843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5897 : Forces 13 101 7 [1,0,0,4,0,0,6,2,0,0,5,3] [] Required := by
  refine collision 6 8 10 12 8 ?_
  decide +kernel

theorem step5898 : Forces 13 101 7 [1,0,0,4,0,0,0,2,6,0,5,3] [] Required := by
  refine collision 7 9 10 12 8 ?_
  decide +kernel

theorem step12844 : Forces 13 101 8 [1,0,0,4,0,0,0,2,0,6,5,3] [7] Required := by
  refine priced 18 [(1,p 0x3262504d34472905962882),(1,p 0x324a504d13c62904922082),(1,p 0x264a5044f34529038e1882)] ?_
  decide +kernel

theorem step12845 : Forces 13 101 8 [1,7,0,4,0,0,0,2,0,6,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step12846 : Forces 13 101 8 [1,0,7,4,0,0,0,2,0,6,5,3] [] Required := by
  refine collision 2 4 9 11 11 ?_
  decide +kernel

theorem step12847 : Forces 13 101 8 [1,0,0,4,7,0,0,2,0,6,5,3] [] Required := by
  refine collision 3 5 9 11 11 ?_
  decide +kernel

theorem step60305 : Forces 13 101 10 [1,0,0,4,0,7,0,2,0,6,5,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step268491 : Forces 13 101 13 [1,9,0,4,0,7,0,2,0,6,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step268492 : Forces 13 101 13 [1,9,12,4,0,7,0,2,0,6,5,3] [] Required := by
  refine priced 10001 [(1667,p 0xb94941120e61a3148),(833,p 0x992941120e61a3148)] ?_
  decide +kernel

theorem step268493 : Forces 13 101 13 [1,9,0,4,12,7,0,2,0,6,5,3] [] Required := by
  refine priced 10002 [(208,p 0x64c4a0b92730839441c834518828c2),(625,p 0x64c4a0990730839441c834518828c2),(209,p 0x64c4a0990730839441c834418820c2)] ?_
  decide +kernel

theorem step268494 : Forces 13 101 13 [1,9,0,4,0,7,12,2,0,6,5,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step268495 : Forces 13 101 13 [1,9,0,4,0,7,0,2,12,6,5,3] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step180581 : Forces 13 101 12 [1,9,0,4,0,7,0,2,0,6,5,3] [] Required := by
  refine splitGap ?_ step268491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268492⟩, True.intro⟩, step268493⟩, True.intro⟩, step268494⟩, True.intro⟩, step268495⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112910 : Forces 13 101 11 [1,9,0,4,0,7,0,2,0,6,5,3] [] Required := by
  refine advance 9 11 ?_ step180581
  decide +kernel

theorem step60306 : Forces 13 101 10 [1,9,0,4,0,7,0,2,0,6,5,3] [] Required := by
  refine advance 0 2 ?_ step112910
  decide +kernel

theorem step60307 : Forces 13 101 10 [1,0,9,4,0,7,0,2,0,6,5,3] [] Required := by
  refine priced 10000 [(526,p 0xc98941524e622394818a3122082),(1053,p 0xa94941120e61a314814a3122082),(263,p 0x20e70a1082)] ?_
  decide +kernel

theorem step60308 : Forces 13 101 10 [1,0,0,4,9,7,0,2,0,6,5,3] [] Required := by
  refine priced 61 [(1,p 0xc98941524e610728839069a3082),(3,p 0xc98941524e61072883906962882),(1,p 0xc98941324e61072883906962882),(1,p 0xc96941120e61072873905962882)] ?_
  decide +kernel

theorem step60309 : Forces 13 101 10 [1,0,0,4,0,7,9,2,0,6,5,3] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step60310 : Forces 13 101 10 [1,0,0,4,0,7,0,2,9,6,5,3] [] Required := by
  refine collision 7 9 9 11 11 ?_
  decide +kernel

theorem step28135 : Forces 13 101 9 [1,0,0,4,0,7,0,2,0,6,5,3] [] Required := by
  refine splitGap ?_ step60305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step60306⟩, step60307⟩, True.intro⟩, step60308⟩, True.intro⟩, step60309⟩, True.intro⟩, step60310⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12848 : Forces 13 101 8 [1,0,0,4,0,7,0,2,0,6,5,3] [] Required := by
  refine advance 10 12 ?_ step28135
  decide +kernel

theorem step12849 : Forces 13 101 8 [1,0,0,4,0,0,7,2,0,6,5,3] [] Required := by
  refine priced 10006 [(152,p 0x1931281893954482906962882),(454,p 0x1931281893934482906962882),(152,p 0x1931281893934482905922082),(151,p 0x3c529448a1082),(1212,p 0x34529448a1082),(152,p 0x631838a1082)] ?_
  decide +kernel

theorem step12850 : Forces 13 101 8 [1,0,0,4,0,0,0,2,7,6,5,3] [] Required := by
  refine priced 18 [(1,p 0x4d34472905962882),(1,p 0x4d13c62904922082),(1,p 0x44f34529038e1882)] ?_
  decide +kernel

theorem step5899 : Forces 13 101 7 [1,0,0,4,0,0,0,2,0,6,5,3] [] Required := by
  refine splitGap ?_ step12844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12845⟩, step12846⟩, True.intro⟩, step12847⟩, step12848⟩, step12849⟩, True.intro⟩, step12850⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2254 : Forces 13 101 6 [1,0,0,4,0,0,0,2,0,0,5,3] [] Required := by
  refine splitGap ?_ step5892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5893⟩, step5894⟩, True.intro⟩, step5895⟩, step5896⟩, step5897⟩, True.intro⟩, step5898⟩, step5899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2255 : Forces 13 101 6 [1,0,0,0,4,0,0,2,0,0,0,3] [5] Required := by
  refine priced 18 [(1,p 0x32cb262504d320c51e5962882),(1,p 0x32cb24a504d11cc51a4922082),(1,p 0x32ca64a5044f18c51638e1882)] ?_
  decide +kernel

theorem step12851 : Forces 13 101 8 [1,5,0,0,4,0,0,2,0,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x19659312826990628f2c518828c2),(1,p 0x1965925282688e628d24418820c2),(1,p 0x1965325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step28136 : Forces 13 101 9 [1,5,7,0,4,0,0,2,0,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2c9894134c831478a41852082902),(1,p 0xcb2c92941344731468841842082102),(1,p 0xcb299294113c63142908)] ?_
  decide +kernel

theorem step28137 : Forces 13 101 9 [1,5,7,8,4,0,0,2,0,0,0,3] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step28138 : Forces 13 101 9 [1,5,7,0,4,8,0,2,0,0,0,3] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step28139 : Forces 13 101 9 [1,5,7,0,4,0,8,2,0,0,0,3] [] Required := by
  refine priced 33 [(1,p 0x65964c4a0524e4c831468a41852082902),(4,p 0x65954a4a04a4e44831458a41842082102),(1,p 0x6554c94a0318c),(2,p 0x325294)] ?_
  decide +kernel

theorem step28140 : Forces 13 101 9 [1,5,7,0,4,0,0,2,8,0,0,3] [] Required := by
  refine priced 20 [(2,p 0x659314918a4154c831468c41852082902),(1,p 0xc5ac89a318a)] ?_
  decide +kernel

theorem step60311 : Forces 13 101 10 [1,5,7,0,4,0,0,2,0,8,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step60312 : Forces 13 101 10 [1,5,7,9,4,0,0,2,0,8,0,3] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step60313 : Forces 13 101 10 [1,5,7,0,4,9,0,2,0,8,0,3] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step60314 : Forces 13 101 10 [1,5,7,0,4,0,9,2,0,8,0,3] [] Required := by
  refine priced 10001 [(290,p 0x3262d464c4a0524e4c831468a41852082902),(435,p 0x3262d464b4a0524e44831468a41852082902),(579,p 0x3262d454a4a04a4e44831458a41842082102),(1160,p 0xc5ac318c)] ?_
  decide +kernel

theorem step60315 : Forces 13 101 10 [1,5,7,0,4,0,0,2,9,8,0,3] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41754931489041862083102),(104,p 0x3262d4316918b41754931478e41862083102),(48,p 0x3262d4316918b41754831478e41862083102),(19,p 0x3262d4316918b41744831478e41852082902),(200,p 0x3262d4316918b41744831468c41852082902),(200,p 0x3262d4316918b41544831468c41852082902),(19,p 0x3262d4316916b41544831468c41852082902),(19,p 0x3262d4316916b41144731468a41852082902),(57,p 0x3262d4316916b41144731458a41842082102),(38,p 0x19316a18b49144731458a41842082102),(19,p 0xc98b51144631458a41842082102),(915,p 0x3262d444f18c5122106)] ?_
  decide +kernel

theorem step60316 : Forces 13 101 10 [1,5,7,0,4,0,0,2,0,8,9,3] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step28141 : Forces 13 101 9 [1,5,7,0,4,0,0,2,0,8,0,3] [] Required := by
  refine splitGap ?_ step60311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step60312⟩, True.intro⟩, step60313⟩, step60314⟩, True.intro⟩, step60315⟩, True.intro⟩, step60316⟩, True.intro⟩
  decide +kernel

theorem step60317 : Forces 13 101 10 [1,5,7,0,4,0,0,2,0,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step60318 : Forces 13 101 10 [1,5,7,9,4,0,0,2,0,0,8,3] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step60319 : Forces 13 101 10 [1,5,7,0,4,9,0,2,0,0,8,3] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step60320 : Forces 13 101 10 [1,5,7,0,4,0,9,2,0,0,8,3] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step60321 : Forces 13 101 10 [1,5,7,0,4,0,0,2,9,0,8,3] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step60322 : Forces 13 101 10 [1,5,7,0,4,0,0,2,0,9,8,3] [] Required := by
  refine priced 2 [(1,p 0x99294113463142908)] ?_
  decide +kernel

theorem step28142 : Forces 13 101 9 [1,5,7,0,4,0,0,2,0,0,8,3] [] Required := by
  refine splitGap ?_ step60317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step60318⟩, True.intro⟩, step60319⟩, step60320⟩, True.intro⟩, step60321⟩, step60322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12852 : Forces 13 101 8 [1,5,7,0,4,0,0,2,0,0,0,3] [] Required := by
  refine splitGap ?_ step28136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28137⟩, True.intro⟩, step28138⟩, step28139⟩, True.intro⟩, step28140⟩, step28141⟩, step28142⟩, True.intro⟩
  decide +kernel

theorem step12853 : Forces 13 101 8 [1,5,0,7,4,0,0,2,0,0,0,3] [] Required := by
  refine priced 10005 [(435,p 0xcb2c9894154c8314418834618830c2),(522,p 0xcb2c98941544831439882c518828c2),(86,p 0x32529444631818c6),(87,p 0x19294a22318c),(87,p 0x64a52841ce)] ?_
  decide +kernel

end Pure13L101
