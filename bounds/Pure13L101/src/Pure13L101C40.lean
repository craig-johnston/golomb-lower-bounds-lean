import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22494 : Forces 13 101 9 [1,2,0,0,0,7,0,6,0,4,0,5] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step22495 : Forces 13 101 9 [1,2,8,0,0,7,0,6,0,4,0,5] [] Required := by
  refine priced 10002 [(556,p 0x64c5a8c98941524e62268c41862083102),(277,p 0x64c5a8a94941120e61e58841842082102),(278,p 0x64c5a8a94941120e61a48841842082102),(833,p 0x64c5a899294111ce61a2108)] ?_
  decide +kernel

theorem step22496 : Forces 13 101 9 [1,2,0,8,0,7,0,6,0,4,0,5] [] Required := by
  refine priced 10003 [(439,p 0x64c5a8c98941728e622414834618830c2),(87,p 0x64c5a8c96941320e61e314824418820c2),(351,p 0x64c5a8b94941320e61e314824418820c2),(88,p 0x64c5a8b94941120e61e314824418820c2),(175,p 0x64c5a8a94941120e61e314824418820c2),(88,p 0x64c5a8a94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step50555 : Forces 13 101 10 [1,2,0,0,8,7,0,6,0,4,0,5] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step50556 : Forces 13 101 10 [1,2,9,0,8,7,0,6,0,4,0,5] [] Required := by
  refine priced 10004 [(667,p 0x3262d464c4a0a92730839478c41862083102),(666,p 0x19316a2a4a504473982108),(667,p 0x192d6a12948839c2108)] ?_
  decide +kernel

theorem step50557 : Forces 13 101 10 [1,2,0,9,8,7,0,6,0,4,0,5] [] Required := by
  refine priced 10003 [(217,p 0x3262d464c4a0b94730939441c83c618830c2),(435,p 0x3262d464c4a0a92730839441c834618830c2),(218,p 0x3262d464c4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step50558 : Forces 13 101 10 [1,2,0,0,8,7,9,6,0,4,0,5] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step50559 : Forces 13 101 10 [1,2,0,0,8,7,0,6,9,4,0,5] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step101195 : Forces 13 101 11 [1,2,0,0,8,7,0,6,0,4,9,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step101196 : Forces 13 101 11 [1,2,10,0,8,7,0,6,0,4,9,5] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step101197 : Forces 13 101 11 [1,2,0,10,8,7,0,6,0,4,9,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step101198 : Forces 13 101 11 [1,2,0,0,8,7,10,6,0,4,9,5] [] Required := by
  refine priced 10006 [(556,p 0x3262502d2714931134618830c2),(833,p 0xa92940b1c318818c2),(278,p 0x12948b1c318818c2)] ?_
  decide +kernel

theorem step101199 : Forces 13 101 11 [1,2,0,0,8,7,0,6,10,4,9,5] [] Required := by
  refine collision 8 10 10 12 14 ?_
  decide +kernel

theorem step50560 : Forces 13 101 10 [1,2,0,0,8,7,0,6,0,4,9,5] [] Required := by
  refine splitGap ?_ step101195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101196⟩, step101197⟩, True.intro⟩, True.intro⟩, step101198⟩, True.intro⟩, step101199⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22497 : Forces 13 101 9 [1,2,0,0,8,7,0,6,0,4,0,5] [] Required := by
  refine splitGap ?_ step50555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50556⟩, step50557⟩, True.intro⟩, True.intro⟩, step50558⟩, True.intro⟩, step50559⟩, True.intro⟩, step50560⟩, True.intro⟩
  decide +kernel

theorem step50561 : Forces 13 101 10 [1,2,0,0,0,7,8,6,0,4,0,5] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step50562 : Forces 13 101 10 [1,2,9,0,0,7,8,6,0,4,0,5] [] Required := by
  refine priced 9997 [(197,p 0x3262d464c4a0624e2d262a88e41872083902),(66,p 0x3262d464b4a0524e29262258841842082102),(1119,p 0xc98b51529281e58841842082102),(723,p 0x3262d429291a2108)] ?_
  decide +kernel

theorem step50563 : Forces 13 101 10 [1,2,0,9,0,7,8,6,0,4,0,5] [] Required := by
  refine priced 10005 [(455,p 0x3262d464c4a05a4e292622414834518828c2),(454,p 0x19316a2e525025271e314824418820c2),(455,p 0xc98b51525281e314824418820c2)] ?_
  decide +kernel

theorem step50564 : Forces 13 101 10 [1,2,0,0,9,7,8,6,0,4,0,5] [] Required := by
  refine priced 10006 [(185,p 0x3262d464c4a0624e292614929134618830c2),(371,p 0x19316a3262502d2714931134618830c2),(1111,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step50565 : Forces 13 101 10 [1,2,0,0,0,7,8,6,9,4,0,5] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step50566 : Forces 13 101 10 [1,2,0,0,0,7,8,6,0,4,9,5] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step22498 : Forces 13 101 9 [1,2,0,0,0,7,8,6,0,4,0,5] [] Required := by
  refine splitGap ?_ step50561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50562⟩, step50563⟩, step50564⟩, True.intro⟩, True.intro⟩, True.intro⟩, step50565⟩, True.intro⟩, step50566⟩, True.intro⟩
  decide +kernel

theorem step22499 : Forces 13 101 9 [1,2,0,0,0,7,0,6,8,4,0,5] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f2c518828c2),(1,p 0x3262d431692641cc3cd24418820c2),(1,p 0x19316a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step50567 : Forces 13 101 10 [1,2,0,0,0,7,0,6,0,4,8,5] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step50568 : Forces 13 101 10 [1,2,9,0,0,7,0,6,0,4,8,5] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step101200 : Forces 13 101 11 [1,2,0,9,0,7,0,6,0,4,8,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step101201 : Forces 13 101 11 [1,2,10,9,0,7,0,6,0,4,8,5] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step101202 : Forces 13 101 11 [1,2,0,9,10,7,0,6,0,4,8,5] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step101203 : Forces 13 101 11 [1,2,0,9,0,7,10,6,0,4,8,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step101204 : Forces 13 101 11 [1,2,0,9,0,7,0,6,10,4,8,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step50569 : Forces 13 101 10 [1,2,0,9,0,7,0,6,0,4,8,5] [] Required := by
  refine splitGap ?_ step101200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101201⟩, True.intro⟩, step101202⟩, True.intro⟩, step101203⟩, True.intro⟩, step101204⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101205 : Forces 13 101 11 [1,2,0,0,9,7,0,6,0,4,8,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step101206 : Forces 13 101 11 [1,2,10,0,9,7,0,6,0,4,8,5] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step165991 : Forces 13 101 12 [1,2,0,10,9,7,0,6,0,4,8,5] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step165992 : Forces 13 101 12 [1,2,11,10,9,7,0,6,0,4,8,5] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step165993 : Forces 13 101 12 [1,2,0,10,9,7,11,6,0,4,8,5] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step165994 : Forces 13 101 12 [1,2,0,10,9,7,0,6,11,4,8,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step101207 : Forces 13 101 11 [1,2,0,10,9,7,0,6,0,4,8,5] [] Required := by
  refine splitGap ?_ step165991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165992⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165993⟩, True.intro⟩, step165994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101208 : Forces 13 101 11 [1,2,0,0,9,7,10,6,0,4,8,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step101209 : Forces 13 101 11 [1,2,0,0,9,7,0,6,10,4,8,5] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step50570 : Forces 13 101 10 [1,2,0,0,9,7,0,6,0,4,8,5] [] Required := by
  refine splitGap ?_ step101205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101206⟩, step101207⟩, True.intro⟩, True.intro⟩, step101208⟩, True.intro⟩, step101209⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101210 : Forces 13 101 11 [1,2,0,0,0,7,9,6,0,4,8,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step101211 : Forces 13 101 11 [1,2,10,0,0,7,9,6,0,4,8,5] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step165995 : Forces 13 101 12 [1,2,0,10,0,7,9,6,0,4,8,5] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step165996 : Forces 13 101 12 [1,2,11,10,0,7,9,6,0,4,8,5] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step404058 : Forces 13 101 15 [1,2,0,10,11,7,9,6,0,4,8,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404059 : Forces 13 101 15 [1,2,14,10,11,7,9,6,0,4,8,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step404060 : Forces 13 101 15 [1,2,0,10,11,7,9,6,14,4,8,5] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step349225 : Forces 13 101 14 [1,2,0,10,11,7,9,6,0,4,8,5] [] Required := by
  refine splitGap ?_ step404058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404059⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404060⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253322 : Forces 13 101 13 [1,2,0,10,11,7,9,6,0,4,8,5] [] Required := by
  refine advance 10 12 ?_ step349225
  decide +kernel

theorem step165997 : Forces 13 101 12 [1,2,0,10,11,7,9,6,0,4,8,5] [] Required := by
  refine advance 9 11 ?_ step253322
  decide +kernel

theorem step165998 : Forces 13 101 12 [1,2,0,10,0,7,9,6,11,4,8,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step101212 : Forces 13 101 11 [1,2,0,10,0,7,9,6,0,4,8,5] [] Required := by
  refine splitGap ?_ step165995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165996⟩, True.intro⟩, step165997⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165998⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101213 : Forces 13 101 11 [1,2,0,0,10,7,9,6,0,4,8,5] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step101214 : Forces 13 101 11 [1,2,0,0,0,7,9,6,10,4,8,5] [] Required := by
  refine collision 5 8 8 11 22 ?_
  decide +kernel

theorem step50571 : Forces 13 101 10 [1,2,0,0,0,7,9,6,0,4,8,5] [] Required := by
  refine splitGap ?_ step101210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101211⟩, step101212⟩, step101213⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101214⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50572 : Forces 13 101 10 [1,2,0,0,0,7,0,6,9,4,8,5] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step22500 : Forces 13 101 9 [1,2,0,0,0,7,0,6,0,4,8,5] [] Required := by
  refine splitGap ?_ step50567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50568⟩, step50569⟩, step50570⟩, True.intro⟩, step50571⟩, True.intro⟩, step50572⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10529 : Forces 13 101 8 [1,2,0,0,0,7,0,6,0,4,0,5] [] Required := by
  refine splitGap ?_ step22494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22495⟩, step22496⟩, step22497⟩, True.intro⟩, step22498⟩, True.intro⟩, step22499⟩, True.intro⟩, step22500⟩, True.intro⟩
  decide +kernel

theorem step22501 : Forces 13 101 9 [1,2,0,0,0,0,7,6,0,4,0,5] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step22502 : Forces 13 101 9 [1,2,8,0,0,0,7,6,0,4,0,5] [] Required := by
  refine priced 10000 [(345,p 0x64c5a8b94940a49c89e68a41852082902),(689,p 0x64c5a8b94940a49c89e58841842082102),(345,p 0x64c5a8b94940949c89e58841842082102),(345,p 0xc98b50a4a479a58841842082102),(1724,p 0x2d6b1a294a)] ?_
  decide +kernel

theorem step50573 : Forces 13 101 10 [1,2,0,8,0,0,7,6,0,4,0,5] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step50574 : Forces 13 101 10 [1,2,9,8,0,0,7,6,0,4,0,5] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e55320a41051862883142),(104,p 0x3262d464c4a05a4e5531ca40e51862883142),(48,p 0x3262d464c4a05a4e5511ca40e51862883142),(19,p 0x3262d464c4a05a4e4511ca40e51852882942),(200,p 0x3262d464c4a05a4e45118a40c51852882942),(200,p 0x3262d464c4a0524e45118a40c51852882942),(19,p 0x3262d464b4a0524e45118a40c51852882942),(19,p 0x19316a325a5044f18a40a51852882942),(57,p 0x64c5a8c9694113c52902946),(38,p 0x64c5a8c9494113c52902946),(19,p 0x64c5a8a9494113452902946),(915,p 0x3262d429291e314a)] ?_
  decide +kernel

theorem step50575 : Forces 13 101 10 [1,2,0,8,9,0,7,6,0,4,0,5] [] Required := by
  refine priced 10001 [(556,p 0x3262d464c4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step50576 : Forces 13 101 10 [1,2,0,8,0,9,7,6,0,4,0,5] [] Required := by
  refine priced 10005 [(455,p 0x3262d464c4a05a4e292622414834518828c2),(454,p 0x19316a2e525025271e314824418820c2),(455,p 0xc98b51525281e314824418820c2)] ?_
  decide +kernel

theorem step50577 : Forces 13 101 10 [1,2,0,8,0,0,7,6,9,4,0,5] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step50578 : Forces 13 101 10 [1,2,0,8,0,0,7,6,0,4,9,5] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step22503 : Forces 13 101 9 [1,2,0,8,0,0,7,6,0,4,0,5] [] Required := by
  refine splitGap ?_ step50573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50574⟩, True.intro⟩, step50575⟩, step50576⟩, True.intro⟩, True.intro⟩, step50577⟩, True.intro⟩, step50578⟩, True.intro⟩
  decide +kernel

theorem step50579 : Forces 13 101 10 [1,2,0,0,8,0,7,6,0,4,0,5] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step50580 : Forces 13 101 10 [1,2,9,0,8,0,7,6,0,4,0,5] [] Required := by
  refine priced 10000 [(1020,p 0x3262d464a4a0524e44831468a41852082902),(613,p 0x19316a2a4a503c63142108),(204,p 0xc96b5063182108),(816,p 0xb5ac318c)] ?_
  decide +kernel

theorem step50581 : Forces 13 101 10 [1,2,0,9,8,0,7,6,0,4,0,5] [] Required := by
  refine priced 10001 [(556,p 0x3262d464c4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step50582 : Forces 13 101 10 [1,2,0,0,8,9,7,6,0,4,0,5] [] Required := by
  refine priced 10006 [(185,p 0x3262d464c4a0624e292614929134618830c2),(371,p 0x19316a3262502d2714931134618830c2),(1111,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step50583 : Forces 13 101 10 [1,2,0,0,8,0,7,6,9,4,0,5] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step50584 : Forces 13 101 10 [1,2,0,0,8,0,7,6,0,4,9,5] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step22504 : Forces 13 101 9 [1,2,0,0,8,0,7,6,0,4,0,5] [] Required := by
  refine splitGap ?_ step50579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50580⟩, step50581⟩, True.intro⟩, step50582⟩, True.intro⟩, True.intro⟩, step50583⟩, True.intro⟩, step50584⟩, True.intro⟩
  decide +kernel

theorem step50585 : Forces 13 101 10 [1,2,0,0,0,8,7,6,0,4,0,5] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step50586 : Forces 13 101 10 [1,2,9,0,0,8,7,6,0,4,0,5] [] Required := by
  refine priced 9997 [(197,p 0x3262d464c4a0624e2d262a88e41872083902),(66,p 0x3262d464b4a0524e29262258841842082102),(1119,p 0xc98b51529281e58841842082102),(723,p 0x3262d429291a2108)] ?_
  decide +kernel

theorem step50587 : Forces 13 101 10 [1,2,0,9,0,8,7,6,0,4,0,5] [] Required := by
  refine priced 10005 [(455,p 0x3262d464c4a05a4e292622414834518828c2),(454,p 0x19316a2e525025271e314824418820c2),(455,p 0xc98b51525281e314824418820c2)] ?_
  decide +kernel

theorem step50588 : Forces 13 101 10 [1,2,0,0,9,8,7,6,0,4,0,5] [] Required := by
  refine priced 10006 [(185,p 0x3262d464c4a0624e292614929134618830c2),(371,p 0x19316a3262502d2714931134618830c2),(1111,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step50589 : Forces 13 101 10 [1,2,0,0,0,8,7,6,9,4,0,5] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step50590 : Forces 13 101 10 [1,2,0,0,0,8,7,6,0,4,9,5] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step22505 : Forces 13 101 9 [1,2,0,0,0,8,7,6,0,4,0,5] [] Required := by
  refine splitGap ?_ step50585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50586⟩, step50587⟩, step50588⟩, True.intro⟩, True.intro⟩, True.intro⟩, step50589⟩, True.intro⟩, step50590⟩, True.intro⟩
  decide +kernel

theorem step22506 : Forces 13 101 9 [1,2,0,0,0,0,7,6,8,4,0,5] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step22507 : Forces 13 101 9 [1,2,0,0,0,0,7,6,0,4,8,5] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step10530 : Forces 13 101 8 [1,2,0,0,0,0,7,6,0,4,0,5] [] Required := by
  refine splitGap ?_ step22501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22502⟩, step22503⟩, step22504⟩, step22505⟩, True.intro⟩, True.intro⟩, step22506⟩, True.intro⟩, step22507⟩, True.intro⟩
  decide +kernel

theorem step10531 : Forces 13 101 8 [1,2,0,0,0,0,0,6,7,4,0,5] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04d344f2c518828c2),(1,p 0x64c5a862d24d13cd24418820c2),(1,p 0x3262d444f34b1c318818c2)] ?_
  decide +kernel

theorem step22508 : Forces 13 101 9 [1,2,0,0,0,0,0,6,0,4,7,5] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step22509 : Forces 13 101 9 [1,2,8,0,0,0,0,6,0,4,7,5] [] Required := by
  refine collision 0 3 9 11 11 ?_
  decide +kernel

theorem step50591 : Forces 13 101 10 [1,2,0,8,0,0,0,6,0,4,7,5] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step50592 : Forces 13 101 10 [1,2,9,8,0,0,0,6,0,4,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step101215 : Forces 13 101 11 [1,2,0,8,9,0,0,6,0,4,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step101216 : Forces 13 101 11 [1,2,10,8,9,0,0,6,0,4,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step349226 : Forces 13 101 14 [1,2,0,8,9,10,0,6,0,4,7,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step349227 : Forces 13 101 14 [1,2,13,8,9,10,0,6,0,4,7,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step349228 : Forces 13 101 14 [1,2,0,8,9,10,13,6,0,4,7,5] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step349229 : Forces 13 101 14 [1,2,0,8,9,10,0,6,13,4,7,5] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step253323 : Forces 13 101 13 [1,2,0,8,9,10,0,6,0,4,7,5] [] Required := by
  refine splitGap ?_ step349226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349227⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349228⟩, True.intro⟩, step349229⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165999 : Forces 13 101 12 [1,2,0,8,9,10,0,6,0,4,7,5] [] Required := by
  refine advance 10 12 ?_ step253323
  decide +kernel

theorem step101217 : Forces 13 101 11 [1,2,0,8,9,10,0,6,0,4,7,5] [] Required := by
  refine advance 9 11 ?_ step165999
  decide +kernel

theorem step101218 : Forces 13 101 11 [1,2,0,8,9,0,10,6,0,4,7,5] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step101219 : Forces 13 101 11 [1,2,0,8,9,0,0,6,10,4,7,5] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step50593 : Forces 13 101 10 [1,2,0,8,9,0,0,6,0,4,7,5] [] Required := by
  refine splitGap ?_ step101215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101216⟩, True.intro⟩, True.intro⟩, step101217⟩, step101218⟩, True.intro⟩, step101219⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101220 : Forces 13 101 11 [1,2,0,8,0,9,0,6,0,4,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step101221 : Forces 13 101 11 [1,2,10,8,0,9,0,6,0,4,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step349230 : Forces 13 101 14 [1,2,0,8,10,9,0,6,0,4,7,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step349231 : Forces 13 101 14 [1,2,13,8,10,9,0,6,0,4,7,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step349232 : Forces 13 101 14 [1,2,0,8,10,9,13,6,0,4,7,5] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step349233 : Forces 13 101 14 [1,2,0,8,10,9,0,6,13,4,7,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step253324 : Forces 13 101 13 [1,2,0,8,10,9,0,6,0,4,7,5] [] Required := by
  refine splitGap ?_ step349230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349231⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349232⟩, True.intro⟩, step349233⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166000 : Forces 13 101 12 [1,2,0,8,10,9,0,6,0,4,7,5] [] Required := by
  refine advance 10 12 ?_ step253324
  decide +kernel

theorem step101222 : Forces 13 101 11 [1,2,0,8,10,9,0,6,0,4,7,5] [] Required := by
  refine advance 9 11 ?_ step166000
  decide +kernel

theorem step101223 : Forces 13 101 11 [1,2,0,8,0,9,10,6,0,4,7,5] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step101224 : Forces 13 101 11 [1,2,0,8,0,9,0,6,10,4,7,5] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step50594 : Forces 13 101 10 [1,2,0,8,0,9,0,6,0,4,7,5] [] Required := by
  refine splitGap ?_ step101220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101221⟩, True.intro⟩, step101222⟩, True.intro⟩, step101223⟩, True.intro⟩, step101224⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101225 : Forces 13 101 11 [1,2,0,8,0,0,9,6,0,4,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step101226 : Forces 13 101 11 [1,2,10,8,0,0,9,6,0,4,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step101227 : Forces 13 101 11 [1,2,0,8,10,0,9,6,0,4,7,5] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step349234 : Forces 13 101 14 [1,2,0,8,0,10,9,6,0,4,7,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step349235 : Forces 13 101 14 [1,2,13,8,0,10,9,6,0,4,7,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step404061 : Forces 13 101 15 [1,2,0,8,13,10,9,6,0,4,7,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404062 : Forces 13 101 15 [1,2,14,8,13,10,9,6,0,4,7,5] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step404063 : Forces 13 101 15 [1,2,0,8,13,10,9,6,14,4,7,5] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step349236 : Forces 13 101 14 [1,2,0,8,13,10,9,6,0,4,7,5] [] Required := by
  refine splitGap ?_ step404061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404062⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404063⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349237 : Forces 13 101 14 [1,2,0,8,0,10,9,6,13,4,7,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step253325 : Forces 13 101 13 [1,2,0,8,0,10,9,6,0,4,7,5] [] Required := by
  refine splitGap ?_ step349234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349235⟩, True.intro⟩, step349236⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349237⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166001 : Forces 13 101 12 [1,2,0,8,0,10,9,6,0,4,7,5] [] Required := by
  refine advance 10 12 ?_ step253325
  decide +kernel

theorem step101228 : Forces 13 101 11 [1,2,0,8,0,10,9,6,0,4,7,5] [] Required := by
  refine advance 9 11 ?_ step166001
  decide +kernel

theorem step101229 : Forces 13 101 11 [1,2,0,8,0,0,9,6,10,4,7,5] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step50595 : Forces 13 101 10 [1,2,0,8,0,0,9,6,0,4,7,5] [] Required := by
  refine splitGap ?_ step101225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101226⟩, True.intro⟩, step101227⟩, step101228⟩, True.intro⟩, True.intro⟩, step101229⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50596 : Forces 13 101 10 [1,2,0,8,0,0,0,6,9,4,7,5] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step22510 : Forces 13 101 9 [1,2,0,8,0,0,0,6,0,4,7,5] [] Required := by
  refine splitGap ?_ step50591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50592⟩, True.intro⟩, step50593⟩, step50594⟩, step50595⟩, True.intro⟩, step50596⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50597 : Forces 13 101 10 [1,2,0,0,8,0,0,6,0,4,7,5] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step50598 : Forces 13 101 10 [1,2,9,0,8,0,0,6,0,4,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step101230 : Forces 13 101 11 [1,2,0,9,8,0,0,6,0,4,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step101231 : Forces 13 101 11 [1,2,10,9,8,0,0,6,0,4,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step349238 : Forces 13 101 14 [1,2,0,9,8,10,0,6,0,4,7,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step349239 : Forces 13 101 14 [1,2,13,9,8,10,0,6,0,4,7,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step404064 : Forces 13 101 15 [1,2,0,9,8,10,13,6,0,4,7,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404065 : Forces 13 101 15 [1,2,14,9,8,10,13,6,0,4,7,5] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step404066 : Forces 13 101 15 [1,2,0,9,8,10,13,6,14,4,7,5] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step349240 : Forces 13 101 14 [1,2,0,9,8,10,13,6,0,4,7,5] [] Required := by
  refine splitGap ?_ step404064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404065⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404066⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349241 : Forces 13 101 14 [1,2,0,9,8,10,0,6,13,4,7,5] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step253326 : Forces 13 101 13 [1,2,0,9,8,10,0,6,0,4,7,5] [] Required := by
  refine splitGap ?_ step349238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349239⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349240⟩, True.intro⟩, step349241⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166002 : Forces 13 101 12 [1,2,0,9,8,10,0,6,0,4,7,5] [] Required := by
  refine advance 10 12 ?_ step253326
  decide +kernel

theorem step101232 : Forces 13 101 11 [1,2,0,9,8,10,0,6,0,4,7,5] [] Required := by
  refine advance 9 11 ?_ step166002
  decide +kernel

theorem step101233 : Forces 13 101 11 [1,2,0,9,8,0,10,6,0,4,7,5] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step101234 : Forces 13 101 11 [1,2,0,9,8,0,0,6,10,4,7,5] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step50599 : Forces 13 101 10 [1,2,0,9,8,0,0,6,0,4,7,5] [] Required := by
  refine splitGap ?_ step101230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101231⟩, True.intro⟩, True.intro⟩, step101232⟩, step101233⟩, True.intro⟩, step101234⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101235 : Forces 13 101 11 [1,2,0,0,8,9,0,6,0,4,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step101236 : Forces 13 101 11 [1,2,10,0,8,9,0,6,0,4,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step349242 : Forces 13 101 14 [1,2,0,10,8,9,0,6,0,4,7,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step349243 : Forces 13 101 14 [1,2,13,10,8,9,0,6,0,4,7,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step404067 : Forces 13 101 15 [1,2,0,10,8,9,13,6,0,4,7,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404068 : Forces 13 101 15 [1,2,14,10,8,9,13,6,0,4,7,5] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step404069 : Forces 13 101 15 [1,2,0,10,8,9,13,6,14,4,7,5] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step349244 : Forces 13 101 14 [1,2,0,10,8,9,13,6,0,4,7,5] [] Required := by
  refine splitGap ?_ step404067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404068⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404069⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349245 : Forces 13 101 14 [1,2,0,10,8,9,0,6,13,4,7,5] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step253327 : Forces 13 101 13 [1,2,0,10,8,9,0,6,0,4,7,5] [] Required := by
  refine splitGap ?_ step349242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349243⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349244⟩, True.intro⟩, step349245⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166003 : Forces 13 101 12 [1,2,0,10,8,9,0,6,0,4,7,5] [] Required := by
  refine advance 10 12 ?_ step253327
  decide +kernel

theorem step101237 : Forces 13 101 11 [1,2,0,10,8,9,0,6,0,4,7,5] [] Required := by
  refine advance 9 11 ?_ step166003
  decide +kernel

theorem step101238 : Forces 13 101 11 [1,2,0,0,8,9,10,6,0,4,7,5] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step101239 : Forces 13 101 11 [1,2,0,0,8,9,0,6,10,4,7,5] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step50600 : Forces 13 101 10 [1,2,0,0,8,9,0,6,0,4,7,5] [] Required := by
  refine splitGap ?_ step101235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101236⟩, step101237⟩, True.intro⟩, True.intro⟩, step101238⟩, True.intro⟩, step101239⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101240 : Forces 13 101 11 [1,2,0,0,8,0,9,6,0,4,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step101241 : Forces 13 101 11 [1,2,10,0,8,0,9,6,0,4,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step101242 : Forces 13 101 11 [1,2,0,10,8,0,9,6,0,4,7,5] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step349246 : Forces 13 101 14 [1,2,0,0,8,10,9,6,0,4,7,5] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step349247 : Forces 13 101 14 [1,2,13,0,8,10,9,6,0,4,7,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step404070 : Forces 13 101 15 [1,2,0,13,8,10,9,6,0,4,7,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404071 : Forces 13 101 15 [1,2,14,13,8,10,9,6,0,4,7,5] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step404072 : Forces 13 101 15 [1,2,0,13,8,10,9,6,14,4,7,5] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step349248 : Forces 13 101 14 [1,2,0,13,8,10,9,6,0,4,7,5] [] Required := by
  refine splitGap ?_ step404070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404072⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349249 : Forces 13 101 14 [1,2,0,0,8,10,9,6,13,4,7,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step253328 : Forces 13 101 13 [1,2,0,0,8,10,9,6,0,4,7,5] [] Required := by
  refine splitGap ?_ step349246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349247⟩, step349248⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349249⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166004 : Forces 13 101 12 [1,2,0,0,8,10,9,6,0,4,7,5] [] Required := by
  refine advance 10 12 ?_ step253328
  decide +kernel

theorem step101243 : Forces 13 101 11 [1,2,0,0,8,10,9,6,0,4,7,5] [] Required := by
  refine advance 9 11 ?_ step166004
  decide +kernel

theorem step101244 : Forces 13 101 11 [1,2,0,0,8,0,9,6,10,4,7,5] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step50601 : Forces 13 101 10 [1,2,0,0,8,0,9,6,0,4,7,5] [] Required := by
  refine splitGap ?_ step101240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101241⟩, step101242⟩, True.intro⟩, step101243⟩, True.intro⟩, True.intro⟩, step101244⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50602 : Forces 13 101 10 [1,2,0,0,8,0,0,6,9,4,7,5] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step22511 : Forces 13 101 9 [1,2,0,0,8,0,0,6,0,4,7,5] [] Required := by
  refine splitGap ?_ step50597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50598⟩, step50599⟩, True.intro⟩, step50600⟩, step50601⟩, True.intro⟩, step50602⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50603 : Forces 13 101 10 [1,2,0,0,0,8,0,6,0,4,7,5] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step50604 : Forces 13 101 10 [1,2,9,0,0,8,0,6,0,4,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step101245 : Forces 13 101 11 [1,2,0,9,0,8,0,6,0,4,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step101246 : Forces 13 101 11 [1,2,10,9,0,8,0,6,0,4,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step349250 : Forces 13 101 14 [1,2,0,9,10,8,0,6,0,4,7,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step349251 : Forces 13 101 14 [1,2,13,9,10,8,0,6,0,4,7,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step349252 : Forces 13 101 14 [1,2,0,9,10,8,13,6,0,4,7,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step349253 : Forces 13 101 14 [1,2,0,9,10,8,0,6,13,4,7,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step253329 : Forces 13 101 13 [1,2,0,9,10,8,0,6,0,4,7,5] [] Required := by
  refine splitGap ?_ step349250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349251⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349252⟩, True.intro⟩, step349253⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166005 : Forces 13 101 12 [1,2,0,9,10,8,0,6,0,4,7,5] [] Required := by
  refine advance 10 12 ?_ step253329
  decide +kernel

theorem step101247 : Forces 13 101 11 [1,2,0,9,10,8,0,6,0,4,7,5] [] Required := by
  refine advance 9 11 ?_ step166005
  decide +kernel

theorem step101248 : Forces 13 101 11 [1,2,0,9,0,8,10,6,0,4,7,5] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step101249 : Forces 13 101 11 [1,2,0,9,0,8,0,6,10,4,7,5] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step50605 : Forces 13 101 10 [1,2,0,9,0,8,0,6,0,4,7,5] [] Required := by
  refine splitGap ?_ step101245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101246⟩, True.intro⟩, step101247⟩, True.intro⟩, step101248⟩, True.intro⟩, step101249⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101250 : Forces 13 101 11 [1,2,0,0,9,8,0,6,0,4,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step101251 : Forces 13 101 11 [1,2,10,0,9,8,0,6,0,4,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step349254 : Forces 13 101 14 [1,2,0,10,9,8,0,6,0,4,7,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step349255 : Forces 13 101 14 [1,2,13,10,9,8,0,6,0,4,7,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step349256 : Forces 13 101 14 [1,2,0,10,9,8,13,6,0,4,7,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step349257 : Forces 13 101 14 [1,2,0,10,9,8,0,6,13,4,7,5] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step253330 : Forces 13 101 13 [1,2,0,10,9,8,0,6,0,4,7,5] [] Required := by
  refine splitGap ?_ step349254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349255⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349256⟩, True.intro⟩, step349257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166006 : Forces 13 101 12 [1,2,0,10,9,8,0,6,0,4,7,5] [] Required := by
  refine advance 10 12 ?_ step253330
  decide +kernel

theorem step101252 : Forces 13 101 11 [1,2,0,10,9,8,0,6,0,4,7,5] [] Required := by
  refine advance 9 11 ?_ step166006
  decide +kernel

theorem step101253 : Forces 13 101 11 [1,2,0,0,9,8,10,6,0,4,7,5] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step101254 : Forces 13 101 11 [1,2,0,0,9,8,0,6,10,4,7,5] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step50606 : Forces 13 101 10 [1,2,0,0,9,8,0,6,0,4,7,5] [] Required := by
  refine splitGap ?_ step101250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101251⟩, step101252⟩, True.intro⟩, True.intro⟩, step101253⟩, True.intro⟩, step101254⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101255 : Forces 13 101 11 [1,2,0,0,0,8,9,6,0,4,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step101256 : Forces 13 101 11 [1,2,10,0,0,8,9,6,0,4,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step349258 : Forces 13 101 14 [1,2,0,10,0,8,9,6,0,4,7,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step349259 : Forces 13 101 14 [1,2,13,10,0,8,9,6,0,4,7,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step349260 : Forces 13 101 14 [1,2,0,10,13,8,9,6,0,4,7,5] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step349261 : Forces 13 101 14 [1,2,0,10,0,8,9,6,13,4,7,5] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step253331 : Forces 13 101 13 [1,2,0,10,0,8,9,6,0,4,7,5] [] Required := by
  refine splitGap ?_ step349258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349259⟩, True.intro⟩, step349260⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349261⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166007 : Forces 13 101 12 [1,2,0,10,0,8,9,6,0,4,7,5] [] Required := by
  refine advance 10 12 ?_ step253331
  decide +kernel

theorem step101257 : Forces 13 101 11 [1,2,0,10,0,8,9,6,0,4,7,5] [] Required := by
  refine advance 9 11 ?_ step166007
  decide +kernel

theorem step101258 : Forces 13 101 11 [1,2,0,0,10,8,9,6,0,4,7,5] [] Required := by
  refine priced 10000 [(3333,p 0xa92940b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step101259 : Forces 13 101 11 [1,2,0,0,0,8,9,6,10,4,7,5] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step50607 : Forces 13 101 10 [1,2,0,0,0,8,9,6,0,4,7,5] [] Required := by
  refine splitGap ?_ step101255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101256⟩, step101257⟩, step101258⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101259⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50608 : Forces 13 101 10 [1,2,0,0,0,8,0,6,9,4,7,5] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step22512 : Forces 13 101 9 [1,2,0,0,0,8,0,6,0,4,7,5] [] Required := by
  refine splitGap ?_ step50603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50604⟩, step50605⟩, step50606⟩, True.intro⟩, step50607⟩, True.intro⟩, step50608⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50609 : Forces 13 101 10 [1,2,0,0,0,0,8,6,0,4,7,5] [9] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step50610 : Forces 13 101 10 [1,2,9,0,0,0,8,6,0,4,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step101260 : Forces 13 101 11 [1,2,0,9,0,0,8,6,0,4,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step101261 : Forces 13 101 11 [1,2,10,9,0,0,8,6,0,4,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step349262 : Forces 13 101 14 [1,2,0,9,10,0,8,6,0,4,7,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step349263 : Forces 13 101 14 [1,2,13,9,10,0,8,6,0,4,7,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step432247 : Forces 13 101 16 [1,2,0,9,10,13,8,6,0,4,7,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432248 : Forces 13 101 16 [1,2,15,9,10,13,8,6,0,4,7,5] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step432249 : Forces 13 101 16 [1,2,0,9,10,13,8,6,15,4,7,5] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step404073 : Forces 13 101 15 [1,2,0,9,10,13,8,6,0,4,7,5] [] Required := by
  refine splitGap ?_ step432247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432248⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432249⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349264 : Forces 13 101 14 [1,2,0,9,10,13,8,6,0,4,7,5] [] Required := by
  refine advance 6 8 ?_ step404073
  decide +kernel

theorem step349265 : Forces 13 101 14 [1,2,0,9,10,0,8,6,13,4,7,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step253332 : Forces 13 101 13 [1,2,0,9,10,0,8,6,0,4,7,5] [] Required := by
  refine splitGap ?_ step349262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349263⟩, True.intro⟩, True.intro⟩, step349264⟩, True.intro⟩, True.intro⟩, step349265⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166008 : Forces 13 101 12 [1,2,0,9,10,0,8,6,0,4,7,5] [] Required := by
  refine advance 10 12 ?_ step253332
  decide +kernel

theorem step101262 : Forces 13 101 11 [1,2,0,9,10,0,8,6,0,4,7,5] [] Required := by
  refine advance 9 11 ?_ step166008
  decide +kernel

theorem step349266 : Forces 13 101 14 [1,2,0,9,0,10,8,6,0,4,7,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step349267 : Forces 13 101 14 [1,2,13,9,0,10,8,6,0,4,7,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step432250 : Forces 13 101 16 [1,2,0,9,13,10,8,6,0,4,7,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432251 : Forces 13 101 16 [1,2,15,9,13,10,8,6,0,4,7,5] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step432252 : Forces 13 101 16 [1,2,0,9,13,10,8,6,15,4,7,5] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step404074 : Forces 13 101 15 [1,2,0,9,13,10,8,6,0,4,7,5] [] Required := by
  refine splitGap ?_ step432250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432251⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432252⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349268 : Forces 13 101 14 [1,2,0,9,13,10,8,6,0,4,7,5] [] Required := by
  refine advance 6 8 ?_ step404074
  decide +kernel

theorem step349269 : Forces 13 101 14 [1,2,0,9,0,10,8,6,13,4,7,5] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step253333 : Forces 13 101 13 [1,2,0,9,0,10,8,6,0,4,7,5] [] Required := by
  refine splitGap ?_ step349266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349267⟩, True.intro⟩, step349268⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349269⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166009 : Forces 13 101 12 [1,2,0,9,0,10,8,6,0,4,7,5] [] Required := by
  refine advance 10 12 ?_ step253333
  decide +kernel

theorem step101263 : Forces 13 101 11 [1,2,0,9,0,10,8,6,0,4,7,5] [] Required := by
  refine advance 9 11 ?_ step166009
  decide +kernel

theorem step101264 : Forces 13 101 11 [1,2,0,9,0,0,8,6,10,4,7,5] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step50611 : Forces 13 101 10 [1,2,0,9,0,0,8,6,0,4,7,5] [] Required := by
  refine splitGap ?_ step101260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101261⟩, True.intro⟩, step101262⟩, step101263⟩, True.intro⟩, True.intro⟩, step101264⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101265 : Forces 13 101 11 [1,2,0,0,9,0,8,6,0,4,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step101266 : Forces 13 101 11 [1,2,10,0,9,0,8,6,0,4,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step349270 : Forces 13 101 14 [1,2,0,10,9,0,8,6,0,4,7,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step349271 : Forces 13 101 14 [1,2,13,10,9,0,8,6,0,4,7,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step432253 : Forces 13 101 16 [1,2,0,10,9,13,8,6,0,4,7,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432254 : Forces 13 101 16 [1,2,15,10,9,13,8,6,0,4,7,5] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step432255 : Forces 13 101 16 [1,2,0,10,9,13,8,6,15,4,7,5] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step404075 : Forces 13 101 15 [1,2,0,10,9,13,8,6,0,4,7,5] [] Required := by
  refine splitGap ?_ step432253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432254⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432255⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349272 : Forces 13 101 14 [1,2,0,10,9,13,8,6,0,4,7,5] [] Required := by
  refine advance 6 8 ?_ step404075
  decide +kernel

theorem step349273 : Forces 13 101 14 [1,2,0,10,9,0,8,6,13,4,7,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step253334 : Forces 13 101 13 [1,2,0,10,9,0,8,6,0,4,7,5] [] Required := by
  refine splitGap ?_ step349270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349271⟩, True.intro⟩, True.intro⟩, step349272⟩, True.intro⟩, True.intro⟩, step349273⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166010 : Forces 13 101 12 [1,2,0,10,9,0,8,6,0,4,7,5] [] Required := by
  refine advance 10 12 ?_ step253334
  decide +kernel

theorem step101267 : Forces 13 101 11 [1,2,0,10,9,0,8,6,0,4,7,5] [] Required := by
  refine advance 9 11 ?_ step166010
  decide +kernel

theorem step101268 : Forces 13 101 11 [1,2,0,0,9,10,8,6,0,4,7,5] [] Required := by
  refine priced 10000 [(3333,p 0xa92940b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step101269 : Forces 13 101 11 [1,2,0,0,9,0,8,6,10,4,7,5] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step50612 : Forces 13 101 10 [1,2,0,0,9,0,8,6,0,4,7,5] [] Required := by
  refine splitGap ?_ step101265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101266⟩, step101267⟩, True.intro⟩, step101268⟩, True.intro⟩, True.intro⟩, step101269⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101270 : Forces 13 101 11 [1,2,0,0,0,9,8,6,0,4,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step101271 : Forces 13 101 11 [1,2,10,0,0,9,8,6,0,4,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step349274 : Forces 13 101 14 [1,2,0,10,0,9,8,6,0,4,7,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step349275 : Forces 13 101 14 [1,2,13,10,0,9,8,6,0,4,7,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step349276 : Forces 13 101 14 [1,2,0,10,13,9,8,6,0,4,7,5] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step349277 : Forces 13 101 14 [1,2,0,10,0,9,8,6,13,4,7,5] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step253335 : Forces 13 101 13 [1,2,0,10,0,9,8,6,0,4,7,5] [] Required := by
  refine splitGap ?_ step349274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349275⟩, True.intro⟩, step349276⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349277⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166011 : Forces 13 101 12 [1,2,0,10,0,9,8,6,0,4,7,5] [] Required := by
  refine advance 10 12 ?_ step253335
  decide +kernel

theorem step101272 : Forces 13 101 11 [1,2,0,10,0,9,8,6,0,4,7,5] [] Required := by
  refine advance 9 11 ?_ step166011
  decide +kernel

theorem step101273 : Forces 13 101 11 [1,2,0,0,10,9,8,6,0,4,7,5] [] Required := by
  refine priced 10000 [(3333,p 0xa92940b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step101274 : Forces 13 101 11 [1,2,0,0,0,9,8,6,10,4,7,5] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step50613 : Forces 13 101 10 [1,2,0,0,0,9,8,6,0,4,7,5] [] Required := by
  refine splitGap ?_ step101270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101271⟩, step101272⟩, step101273⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101274⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50614 : Forces 13 101 10 [1,2,0,0,0,0,8,6,9,4,7,5] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step22513 : Forces 13 101 9 [1,2,0,0,0,0,8,6,0,4,7,5] [] Required := by
  refine splitGap ?_ step50609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50610⟩, step50611⟩, step50612⟩, step50613⟩, True.intro⟩, True.intro⟩, step50614⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22514 : Forces 13 101 9 [1,2,0,0,0,0,0,6,8,4,7,5] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step10532 : Forces 13 101 8 [1,2,0,0,0,0,0,6,0,4,7,5] [] Required := by
  refine splitGap ?_ step22508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22509⟩, step22510⟩, step22511⟩, step22512⟩, step22513⟩, True.intro⟩, step22514⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4219 : Forces 13 101 7 [1,2,0,0,0,0,0,0,6,4,0,5] [] Required := by
  refine priced 10003 [(256,p 0x19316a18b4995d54cf34618830c2),(129,p 0x19316a18b4995d54cf2c518828c2),(769,p 0x19316a18b4954cf3cd24418820c2),(384,p 0x19316a16b4933cf34b1c318818c2)] ?_
  decide +kernel

theorem step10533 : Forces 13 101 8 [1,2,0,0,0,0,0,0,0,4,6,5] [7] Required := by
  refine priced 18 [(1,p 0x6594d344f2c518828c2),(1,p 0x6534d13cd24418820c2),(1,p 0x4d344f34b1c318818c2)] ?_
  decide +kernel

theorem step10534 : Forces 13 101 8 [1,2,7,0,0,0,0,0,0,4,6,5] [] Required := by
  refine collision 0 3 9 11 10 ?_
  decide +kernel

end Pure13L101
