import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24685 : Forces 13 101 9 [1,2,0,0,0,7,0,0,6,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step24686 : Forces 13 101 9 [1,2,8,0,0,7,0,0,6,0,5,4] [] Required := by
  refine priced 5 [(1,p 0x325a924d11ce61a58841842082102),(2,p 0x44739c294a)] ?_
  decide +kernel

theorem step106917 : Forces 13 101 11 [1,2,0,8,0,7,0,0,6,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step106918 : Forces 13 101 11 [1,2,10,8,0,7,0,0,6,0,5,4] [] Required := by
  refine priced 5 [(1,p 0x325a924d11ce61a2948),(2,p 0x44739c294a)] ?_
  decide +kernel

theorem step173414 : Forces 13 101 12 [1,2,0,8,10,7,0,0,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step173415 : Forces 13 101 12 [1,2,11,8,10,7,0,0,6,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step173416 : Forces 13 101 12 [1,2,0,8,10,7,11,0,6,0,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step173417 : Forces 13 101 12 [1,2,0,8,10,7,0,11,6,0,5,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step173418 : Forces 13 101 12 [1,2,0,8,10,7,0,0,6,11,5,4] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step106919 : Forces 13 101 11 [1,2,0,8,10,7,0,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step173414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173415⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173416⟩, step173417⟩, True.intro⟩, step173418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173419 : Forces 13 101 12 [1,2,0,8,0,7,10,0,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step261500 : Forces 13 101 13 [1,2,11,8,0,7,10,0,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step261501 : Forces 13 101 13 [1,2,11,8,12,7,10,0,6,0,5,4] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step261502 : Forces 13 101 13 [1,2,11,8,0,7,10,12,6,0,5,4] [] Required := by
  refine collision 0 4 6 8 22 ?_
  decide +kernel

theorem step261503 : Forces 13 101 13 [1,2,11,8,0,7,10,0,6,12,5,4] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step173420 : Forces 13 101 12 [1,2,11,8,0,7,10,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step261500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261501⟩, True.intro⟩, True.intro⟩, step261502⟩, True.intro⟩, step261503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261504 : Forces 13 101 13 [1,2,0,8,11,7,10,0,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step261505 : Forces 13 101 13 [1,2,12,8,11,7,10,0,6,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step261506 : Forces 13 101 13 [1,2,0,8,11,7,10,12,6,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step261507 : Forces 13 101 13 [1,2,0,8,11,7,10,0,6,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step173421 : Forces 13 101 12 [1,2,0,8,11,7,10,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step261504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261505⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261506⟩, True.intro⟩, step261507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173422 : Forces 13 101 12 [1,2,0,8,0,7,10,11,6,0,5,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step173423 : Forces 13 101 12 [1,2,0,8,0,7,10,0,6,11,5,4] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step106920 : Forces 13 101 11 [1,2,0,8,0,7,10,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step173419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173420⟩, True.intro⟩, step173421⟩, True.intro⟩, True.intro⟩, step173422⟩, True.intro⟩, step173423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173424 : Forces 13 101 12 [1,2,0,8,0,7,0,10,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step261508 : Forces 13 101 13 [1,2,11,8,0,7,0,10,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step261509 : Forces 13 101 13 [1,2,11,8,12,7,0,10,6,0,5,4] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step261510 : Forces 13 101 13 [1,2,11,8,0,7,12,10,6,0,5,4] [] Required := by
  refine collision 0 4 6 8 22 ?_
  decide +kernel

theorem step261511 : Forces 13 101 13 [1,2,11,8,0,7,0,10,6,12,5,4] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step173425 : Forces 13 101 12 [1,2,11,8,0,7,0,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step261508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261509⟩, True.intro⟩, step261510⟩, True.intro⟩, True.intro⟩, step261511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261512 : Forces 13 101 13 [1,2,0,8,11,7,0,10,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step261513 : Forces 13 101 13 [1,2,12,8,11,7,0,10,6,0,5,4] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step261514 : Forces 13 101 13 [1,2,0,8,11,7,12,10,6,0,5,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step261515 : Forces 13 101 13 [1,2,0,8,11,7,0,10,6,12,5,4] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step173426 : Forces 13 101 12 [1,2,0,8,11,7,0,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step261512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261513⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261514⟩, True.intro⟩, True.intro⟩, step261515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261516 : Forces 13 101 13 [1,2,0,8,0,7,11,10,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step352566 : Forces 13 101 14 [1,2,12,8,0,7,11,10,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step352567 : Forces 13 101 14 [1,2,12,8,13,7,11,10,6,0,5,4] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step352568 : Forces 13 101 14 [1,2,12,8,0,7,11,10,6,13,5,4] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step261517 : Forces 13 101 13 [1,2,12,8,0,7,11,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step352566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352567⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261518 : Forces 13 101 13 [1,2,0,8,12,7,11,10,6,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step261519 : Forces 13 101 13 [1,2,0,8,0,7,11,10,6,12,5,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step173427 : Forces 13 101 12 [1,2,0,8,0,7,11,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step261516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261517⟩, True.intro⟩, step261518⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173428 : Forces 13 101 12 [1,2,0,8,0,7,0,10,6,11,5,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step106921 : Forces 13 101 11 [1,2,0,8,0,7,0,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step173424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173425⟩, True.intro⟩, step173426⟩, True.intro⟩, step173427⟩, True.intro⟩, True.intro⟩, step173428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173429 : Forces 13 101 12 [1,2,0,8,0,7,0,0,6,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step173430 : Forces 13 101 12 [1,2,11,8,0,7,0,0,6,10,5,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step173431 : Forces 13 101 12 [1,2,0,8,11,7,0,0,6,10,5,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step173432 : Forces 13 101 12 [1,2,0,8,0,7,11,0,6,10,5,4] [] Required := by
  refine priced 10002 [(1667,p 0x2a4a0e21061e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step173433 : Forces 13 101 12 [1,2,0,8,0,7,0,11,6,10,5,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step106922 : Forces 13 101 11 [1,2,0,8,0,7,0,0,6,10,5,4] [] Required := by
  refine splitGap ?_ step173429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173430⟩, True.intro⟩, step173431⟩, True.intro⟩, step173432⟩, step173433⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55070 : Forces 13 101 10 [1,2,0,8,0,7,0,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step106917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106918⟩, True.intro⟩, step106919⟩, True.intro⟩, step106920⟩, step106921⟩, True.intro⟩, step106922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24687 : Forces 13 101 9 [1,2,0,8,0,7,0,0,6,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55070
  decide +kernel

theorem step106923 : Forces 13 101 11 [1,2,0,0,8,7,0,0,6,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step106924 : Forces 13 101 11 [1,2,10,0,8,7,0,0,6,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x529444739c2108)] ?_
  decide +kernel

theorem step173434 : Forces 13 101 12 [1,2,0,10,8,7,0,0,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step173435 : Forces 13 101 12 [1,2,11,10,8,7,0,0,6,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step173436 : Forces 13 101 12 [1,2,0,10,8,7,11,0,6,0,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step261520 : Forces 13 101 13 [1,2,0,10,8,7,0,11,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step261521 : Forces 13 101 13 [1,2,12,10,8,7,0,11,6,0,5,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step352569 : Forces 13 101 14 [1,2,0,10,8,7,12,11,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352570 : Forces 13 101 14 [1,2,13,10,8,7,12,11,6,0,5,4] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step352571 : Forces 13 101 14 [1,2,0,10,8,7,12,11,6,13,5,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step261522 : Forces 13 101 13 [1,2,0,10,8,7,12,11,6,0,5,4] [] Required := by
  refine splitGap ?_ step352569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352570⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261523 : Forces 13 101 13 [1,2,0,10,8,7,0,11,6,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step173437 : Forces 13 101 12 [1,2,0,10,8,7,0,11,6,0,5,4] [] Required := by
  refine splitGap ?_ step261520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261521⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261522⟩, True.intro⟩, True.intro⟩, step261523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261524 : Forces 13 101 13 [1,2,0,10,8,7,0,0,6,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step261525 : Forces 13 101 13 [1,2,12,10,8,7,0,0,6,11,5,4] [] Required := by
  refine collision 2 4 8 11 22 ?_
  decide +kernel

theorem step352572 : Forces 13 101 14 [1,2,0,10,8,7,12,0,6,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step352573 : Forces 13 101 14 [1,2,13,10,8,7,12,0,6,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step352574 : Forces 13 101 14 [1,2,0,10,8,7,12,13,6,11,5,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step261526 : Forces 13 101 13 [1,2,0,10,8,7,12,0,6,11,5,4] [] Required := by
  refine splitGap ?_ step352572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352573⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261527 : Forces 13 101 13 [1,2,0,10,8,7,0,12,6,11,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step173438 : Forces 13 101 12 [1,2,0,10,8,7,0,0,6,11,5,4] [] Required := by
  refine splitGap ?_ step261524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261525⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261526⟩, step261527⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106925 : Forces 13 101 11 [1,2,0,10,8,7,0,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step173434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173435⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173436⟩, step173437⟩, True.intro⟩, step173438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173439 : Forces 13 101 12 [1,2,0,0,8,7,10,0,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step261528 : Forces 13 101 13 [1,2,11,0,8,7,10,0,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step261529 : Forces 13 101 13 [1,2,11,12,8,7,10,0,6,0,5,4] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step261530 : Forces 13 101 13 [1,2,11,0,8,7,10,12,6,0,5,4] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step261531 : Forces 13 101 13 [1,2,11,0,8,7,10,0,6,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step173440 : Forces 13 101 12 [1,2,11,0,8,7,10,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step261528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step261529⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261530⟩, True.intro⟩, step261531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261532 : Forces 13 101 13 [1,2,0,11,8,7,10,0,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step261533 : Forces 13 101 13 [1,2,12,11,8,7,10,0,6,0,5,4] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step352575 : Forces 13 101 14 [1,2,0,11,8,7,10,12,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352576 : Forces 13 101 14 [1,2,13,11,8,7,10,12,6,0,5,4] [] Required := by
  refine collision 0 5 5 9 35 ?_
  decide +kernel

theorem step352577 : Forces 13 101 14 [1,2,0,11,8,7,10,12,6,13,5,4] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step261534 : Forces 13 101 13 [1,2,0,11,8,7,10,12,6,0,5,4] [] Required := by
  refine splitGap ?_ step352575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352576⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261535 : Forces 13 101 13 [1,2,0,11,8,7,10,0,6,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step173441 : Forces 13 101 12 [1,2,0,11,8,7,10,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step261532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261533⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261534⟩, True.intro⟩, step261535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173442 : Forces 13 101 12 [1,2,0,0,8,7,10,11,6,0,5,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step173443 : Forces 13 101 12 [1,2,0,0,8,7,10,0,6,11,5,4] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step106926 : Forces 13 101 11 [1,2,0,0,8,7,10,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step173439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173440⟩, step173441⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173442⟩, True.intro⟩, step173443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173444 : Forces 13 101 12 [1,2,0,0,8,7,0,10,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step173445 : Forces 13 101 12 [1,2,11,0,8,7,0,10,6,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step261536 : Forces 13 101 13 [1,2,0,11,8,7,0,10,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step261537 : Forces 13 101 13 [1,2,12,11,8,7,0,10,6,0,5,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step261538 : Forces 13 101 13 [1,2,0,11,8,7,12,10,6,0,5,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step352578 : Forces 13 101 14 [1,2,0,11,8,7,0,10,6,12,5,4] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step352579 : Forces 13 101 14 [1,2,13,11,8,7,0,10,6,12,5,4] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step352580 : Forces 13 101 14 [1,2,0,11,8,7,13,10,6,12,5,4] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step261539 : Forces 13 101 13 [1,2,0,11,8,7,0,10,6,12,5,4] [] Required := by
  refine splitGap ?_ step352578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352579⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352580⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173446 : Forces 13 101 12 [1,2,0,11,8,7,0,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step261536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261537⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261538⟩, True.intro⟩, True.intro⟩, step261539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261540 : Forces 13 101 13 [1,2,0,0,8,7,11,10,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step261541 : Forces 13 101 13 [1,2,12,0,8,7,11,10,6,0,5,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step261542 : Forces 13 101 13 [1,2,0,12,8,7,11,10,6,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step261543 : Forces 13 101 13 [1,2,0,0,8,7,11,10,6,12,5,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step173447 : Forces 13 101 12 [1,2,0,0,8,7,11,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step261540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261541⟩, step261542⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173448 : Forces 13 101 12 [1,2,0,0,8,7,0,10,6,11,5,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step106927 : Forces 13 101 11 [1,2,0,0,8,7,0,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step173444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173445⟩, step173446⟩, True.intro⟩, True.intro⟩, step173447⟩, True.intro⟩, True.intro⟩, step173448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106928 : Forces 13 101 11 [1,2,0,0,8,7,0,0,6,10,5,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step55071 : Forces 13 101 10 [1,2,0,0,8,7,0,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step106923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106924⟩, step106925⟩, True.intro⟩, True.intro⟩, step106926⟩, step106927⟩, True.intro⟩, step106928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24688 : Forces 13 101 9 [1,2,0,0,8,7,0,0,6,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55071
  decide +kernel

theorem step106929 : Forces 13 101 11 [1,2,0,0,0,7,8,0,6,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step106930 : Forces 13 101 11 [1,2,10,0,0,7,8,0,6,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step173449 : Forces 13 101 12 [1,2,0,10,0,7,8,0,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step261544 : Forces 13 101 13 [1,2,11,10,0,7,8,0,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step261545 : Forces 13 101 13 [1,2,11,10,12,7,8,0,6,0,5,4] [] Required := by
  refine priced 10002 [(833,p 0x3262924c941c4a0c),(834,p 0x3262924c941c420c),(833,p 0x4210)] ?_
  decide +kernel

theorem step444656 : Forces 13 101 17 [1,2,11,10,0,7,8,12,6,0,5,4] [16] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step444657 : Forces 13 101 17 [1,2,11,10,16,7,8,12,6,0,5,4] [] Required := by
  refine collision 3 5 6 9 26 ?_
  decide +kernel

theorem step444658 : Forces 13 101 17 [1,2,11,10,0,7,8,12,6,16,5,4] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step432825 : Forces 13 101 16 [1,2,11,10,0,7,8,12,6,0,5,4] [] Required := by
  refine splitGap ?_ step444656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444657⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405579 : Forces 13 101 15 [1,2,11,10,0,7,8,12,6,0,5,4] [] Required := by
  refine advance 5 7 ?_ step432825
  decide +kernel

theorem step352581 : Forces 13 101 14 [1,2,11,10,0,7,8,12,6,0,5,4] [] Required := by
  refine advance 0 3 ?_ step405579
  decide +kernel

theorem step261546 : Forces 13 101 13 [1,2,11,10,0,7,8,12,6,0,5,4] [] Required := by
  refine advance 1 3 ?_ step352581
  decide +kernel

theorem step261547 : Forces 13 101 13 [1,2,11,10,0,7,8,0,6,12,5,4] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step173450 : Forces 13 101 12 [1,2,11,10,0,7,8,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step261544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261545⟩, True.intro⟩, True.intro⟩, step261546⟩, True.intro⟩, step261547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261548 : Forces 13 101 13 [1,2,0,10,11,7,8,0,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step261549 : Forces 13 101 13 [1,2,12,10,11,7,8,0,6,0,5,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step261550 : Forces 13 101 13 [1,2,0,10,11,7,8,12,6,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step261551 : Forces 13 101 13 [1,2,0,10,11,7,8,0,6,12,5,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step173451 : Forces 13 101 12 [1,2,0,10,11,7,8,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step261548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261549⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261550⟩, True.intro⟩, step261551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261552 : Forces 13 101 13 [1,2,0,10,0,7,8,11,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step261553 : Forces 13 101 13 [1,2,12,10,0,7,8,11,6,0,5,4] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step261554 : Forces 13 101 13 [1,2,0,10,12,7,8,11,6,0,5,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step261555 : Forces 13 101 13 [1,2,0,10,0,7,8,11,6,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step173452 : Forces 13 101 12 [1,2,0,10,0,7,8,11,6,0,5,4] [] Required := by
  refine splitGap ?_ step261552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261553⟩, True.intro⟩, step261554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261556 : Forces 13 101 13 [1,2,0,10,0,7,8,0,6,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step261557 : Forces 13 101 13 [1,2,12,10,0,7,8,0,6,11,5,4] [] Required := by
  refine collision 2 4 8 11 22 ?_
  decide +kernel

theorem step261558 : Forces 13 101 13 [1,2,0,10,12,7,8,0,6,11,5,4] [] Required := by
  refine collision 3 5 8 11 22 ?_
  decide +kernel

theorem step261559 : Forces 13 101 13 [1,2,0,10,0,7,8,12,6,11,5,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step173453 : Forces 13 101 12 [1,2,0,10,0,7,8,0,6,11,5,4] [] Required := by
  refine splitGap ?_ step261556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261557⟩, True.intro⟩, step261558⟩, True.intro⟩, True.intro⟩, step261559⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106931 : Forces 13 101 11 [1,2,0,10,0,7,8,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step173449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173450⟩, True.intro⟩, step173451⟩, True.intro⟩, True.intro⟩, step173452⟩, True.intro⟩, step173453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173454 : Forces 13 101 12 [1,2,0,0,10,7,8,0,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step261560 : Forces 13 101 13 [1,2,11,0,10,7,8,0,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step261561 : Forces 13 101 13 [1,2,11,12,10,7,8,0,6,0,5,4] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step261562 : Forces 13 101 13 [1,2,11,0,10,7,8,12,6,0,5,4] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step261563 : Forces 13 101 13 [1,2,11,0,10,7,8,0,6,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step173455 : Forces 13 101 12 [1,2,11,0,10,7,8,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step261560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step261561⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261562⟩, True.intro⟩, step261563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261564 : Forces 13 101 13 [1,2,0,11,10,7,8,0,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step261565 : Forces 13 101 13 [1,2,12,11,10,7,8,0,6,0,5,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step352582 : Forces 13 101 14 [1,2,0,11,10,7,8,12,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352583 : Forces 13 101 14 [1,2,13,11,10,7,8,12,6,0,5,4] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step352584 : Forces 13 101 14 [1,2,0,11,10,7,8,12,6,13,5,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step261566 : Forces 13 101 13 [1,2,0,11,10,7,8,12,6,0,5,4] [] Required := by
  refine splitGap ?_ step352582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352583⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352584⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261567 : Forces 13 101 13 [1,2,0,11,10,7,8,0,6,12,5,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step173456 : Forces 13 101 12 [1,2,0,11,10,7,8,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step261564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261565⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261566⟩, True.intro⟩, step261567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173457 : Forces 13 101 12 [1,2,0,0,10,7,8,11,6,0,5,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step173458 : Forces 13 101 12 [1,2,0,0,10,7,8,0,6,11,5,4] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step106932 : Forces 13 101 11 [1,2,0,0,10,7,8,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step173454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173455⟩, step173456⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173457⟩, True.intro⟩, step173458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173459 : Forces 13 101 12 [1,2,0,0,0,7,8,10,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step173460 : Forces 13 101 12 [1,2,11,0,0,7,8,10,6,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step261568 : Forces 13 101 13 [1,2,0,11,0,7,8,10,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step261569 : Forces 13 101 13 [1,2,12,11,0,7,8,10,6,0,5,4] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step352585 : Forces 13 101 14 [1,2,0,11,12,7,8,10,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352586 : Forces 13 101 14 [1,2,13,11,12,7,8,10,6,0,5,4] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step352587 : Forces 13 101 14 [1,2,0,11,12,7,8,10,6,13,5,4] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step261570 : Forces 13 101 13 [1,2,0,11,12,7,8,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step352585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352586⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261571 : Forces 13 101 13 [1,2,0,11,0,7,8,10,6,12,5,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step173461 : Forces 13 101 12 [1,2,0,11,0,7,8,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step261568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261569⟩, True.intro⟩, step261570⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173462 : Forces 13 101 12 [1,2,0,0,11,7,8,10,6,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step173463 : Forces 13 101 12 [1,2,0,0,0,7,8,10,6,11,5,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step106933 : Forces 13 101 11 [1,2,0,0,0,7,8,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step173459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173460⟩, step173461⟩, step173462⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106934 : Forces 13 101 11 [1,2,0,0,0,7,8,0,6,10,5,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step55072 : Forces 13 101 10 [1,2,0,0,0,7,8,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step106929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106930⟩, step106931⟩, step106932⟩, True.intro⟩, True.intro⟩, step106933⟩, True.intro⟩, step106934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24689 : Forces 13 101 9 [1,2,0,0,0,7,8,0,6,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55072
  decide +kernel

theorem step106935 : Forces 13 101 11 [1,2,0,0,0,7,0,8,6,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step106936 : Forces 13 101 11 [1,2,10,0,0,7,0,8,6,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x52941ce7162108)] ?_
  decide +kernel

theorem step173464 : Forces 13 101 12 [1,2,0,10,0,7,0,8,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step173465 : Forces 13 101 12 [1,2,11,10,0,7,0,8,6,0,5,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step261572 : Forces 13 101 13 [1,2,0,10,11,7,0,8,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step261573 : Forces 13 101 13 [1,2,12,10,11,7,0,8,6,0,5,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step352588 : Forces 13 101 14 [1,2,0,10,11,7,12,8,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352589 : Forces 13 101 14 [1,2,13,10,11,7,12,8,6,0,5,4] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step352590 : Forces 13 101 14 [1,2,0,10,11,7,12,8,6,13,5,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step261574 : Forces 13 101 13 [1,2,0,10,11,7,12,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step352588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261575 : Forces 13 101 13 [1,2,0,10,11,7,0,8,6,12,5,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step173466 : Forces 13 101 12 [1,2,0,10,11,7,0,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step261572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261573⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261574⟩, True.intro⟩, True.intro⟩, step261575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261576 : Forces 13 101 13 [1,2,0,10,0,7,11,8,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step261577 : Forces 13 101 13 [1,2,12,10,0,7,11,8,6,0,5,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step261578 : Forces 13 101 13 [1,2,0,10,12,7,11,8,6,0,5,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step261579 : Forces 13 101 13 [1,2,0,10,0,7,11,8,6,12,5,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step173467 : Forces 13 101 12 [1,2,0,10,0,7,11,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step261576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261577⟩, True.intro⟩, step261578⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173468 : Forces 13 101 12 [1,2,0,10,0,7,0,8,6,11,5,4] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step106937 : Forces 13 101 11 [1,2,0,10,0,7,0,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step173464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173465⟩, True.intro⟩, step173466⟩, True.intro⟩, step173467⟩, True.intro⟩, True.intro⟩, step173468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173469 : Forces 13 101 12 [1,2,0,0,10,7,0,8,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step173470 : Forces 13 101 12 [1,2,11,0,10,7,0,8,6,0,5,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step261580 : Forces 13 101 13 [1,2,0,11,10,7,0,8,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step261581 : Forces 13 101 13 [1,2,12,11,10,7,0,8,6,0,5,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step352591 : Forces 13 101 14 [1,2,0,11,10,7,12,8,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352592 : Forces 13 101 14 [1,2,13,11,10,7,12,8,6,0,5,4] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step352593 : Forces 13 101 14 [1,2,0,11,10,7,12,8,6,13,5,4] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step261582 : Forces 13 101 13 [1,2,0,11,10,7,12,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step352591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352592⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261583 : Forces 13 101 13 [1,2,0,11,10,7,0,8,6,12,5,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step173471 : Forces 13 101 12 [1,2,0,11,10,7,0,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step261580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261581⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261582⟩, True.intro⟩, True.intro⟩, step261583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261584 : Forces 13 101 13 [1,2,0,0,10,7,11,8,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step261585 : Forces 13 101 13 [1,2,12,0,10,7,11,8,6,0,5,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step352594 : Forces 13 101 14 [1,2,0,12,10,7,11,8,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352595 : Forces 13 101 14 [1,2,13,12,10,7,11,8,6,0,5,4] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step352596 : Forces 13 101 14 [1,2,0,12,10,7,11,8,6,13,5,4] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step261586 : Forces 13 101 13 [1,2,0,12,10,7,11,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step352594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352595⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261587 : Forces 13 101 13 [1,2,0,0,10,7,11,8,6,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step173472 : Forces 13 101 12 [1,2,0,0,10,7,11,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step261584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261585⟩, step261586⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173473 : Forces 13 101 12 [1,2,0,0,10,7,0,8,6,11,5,4] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step106938 : Forces 13 101 11 [1,2,0,0,10,7,0,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step173469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173470⟩, step173471⟩, True.intro⟩, True.intro⟩, step173472⟩, True.intro⟩, True.intro⟩, step173473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173474 : Forces 13 101 12 [1,2,0,0,0,7,10,8,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step173475 : Forces 13 101 12 [1,2,11,0,0,7,10,8,6,0,5,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step261588 : Forces 13 101 13 [1,2,0,11,0,7,10,8,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step261589 : Forces 13 101 13 [1,2,12,11,0,7,10,8,6,0,5,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step352597 : Forces 13 101 14 [1,2,0,11,12,7,10,8,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352598 : Forces 13 101 14 [1,2,13,11,12,7,10,8,6,0,5,4] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step352599 : Forces 13 101 14 [1,2,0,11,12,7,10,8,6,13,5,4] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step261590 : Forces 13 101 13 [1,2,0,11,12,7,10,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step352597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352598⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261591 : Forces 13 101 13 [1,2,0,11,0,7,10,8,6,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step173476 : Forces 13 101 12 [1,2,0,11,0,7,10,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step261588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261589⟩, True.intro⟩, step261590⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173477 : Forces 13 101 12 [1,2,0,0,11,7,10,8,6,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step173478 : Forces 13 101 12 [1,2,0,0,0,7,10,8,6,11,5,4] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step106939 : Forces 13 101 11 [1,2,0,0,0,7,10,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step173474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173475⟩, step173476⟩, step173477⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106940 : Forces 13 101 11 [1,2,0,0,0,7,0,8,6,10,5,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step55073 : Forces 13 101 10 [1,2,0,0,0,7,0,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step106935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106936⟩, step106937⟩, step106938⟩, True.intro⟩, step106939⟩, True.intro⟩, True.intro⟩, step106940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24690 : Forces 13 101 9 [1,2,0,0,0,7,0,8,6,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55073
  decide +kernel

theorem step24691 : Forces 13 101 9 [1,2,0,0,0,7,0,0,6,8,5,4] [] Required := by
  refine priced 10000 [(417,p 0xba641cc3cd24418820c2),(833,p 0xaa641cc3cd24418820c2),(417,p 0x9a239cc3cd1c318818c2),(416,p 0x99e39cc34d1c318818c2)] ?_
  decide +kernel

theorem step11081 : Forces 13 101 8 [1,2,0,0,0,7,0,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step24685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24686⟩, step24687⟩, step24688⟩, True.intro⟩, step24689⟩, step24690⟩, True.intro⟩, step24691⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
