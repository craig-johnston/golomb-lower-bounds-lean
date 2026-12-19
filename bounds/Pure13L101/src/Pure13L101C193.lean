import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24608 : Forces 13 101 9 [1,2,0,0,0,0,6,7,0,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step24609 : Forces 13 101 9 [1,2,8,0,0,0,6,7,0,0,5,4] [] Required := by
  refine priced 10001 [(571,p 0x195494a079a58841842082102),(572,p 0x194c94a079a58841842082102),(286,p 0x194c94a079658841842082102),(1142,p 0x194c94a07962908),(572,p 0x194c94a06962108),(3143,p 0x25291a294a)] ?_
  decide +kernel

theorem step106635 : Forces 13 101 11 [1,2,0,8,0,0,6,7,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step106636 : Forces 13 101 11 [1,2,10,8,0,0,6,7,0,0,5,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step172689 : Forces 13 101 12 [1,2,0,8,10,0,6,7,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step172690 : Forces 13 101 12 [1,2,11,8,10,0,6,7,0,0,5,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step260697 : Forces 13 101 13 [1,2,0,8,10,11,6,7,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step260698 : Forces 13 101 13 [1,2,12,8,10,11,6,7,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c),(1,p 0x196494a04a4e),(1,p 0xca64a50)] ?_
  decide +kernel

theorem step405428 : Forces 13 101 15 [1,2,0,8,10,11,6,7,12,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405429 : Forces 13 101 15 [1,2,14,8,10,11,6,7,12,0,5,4] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step405430 : Forces 13 101 15 [1,2,0,8,10,11,6,7,12,14,5,4] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step352230 : Forces 13 101 14 [1,2,0,8,10,11,6,7,12,0,5,4] [] Required := by
  refine splitGap ?_ step405428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405429⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260699 : Forces 13 101 13 [1,2,0,8,10,11,6,7,12,0,5,4] [] Required := by
  refine advance 6 8 ?_ step352230
  decide +kernel

theorem step260700 : Forces 13 101 13 [1,2,0,8,10,11,6,7,0,12,5,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step172691 : Forces 13 101 12 [1,2,0,8,10,11,6,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step260697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260699⟩, step260700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172692 : Forces 13 101 12 [1,2,0,8,10,0,6,7,11,0,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step260701 : Forces 13 101 13 [1,2,0,8,10,0,6,7,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step260702 : Forces 13 101 13 [1,2,12,8,10,0,6,7,0,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step260703 : Forces 13 101 13 [1,2,0,8,10,12,6,7,0,11,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step260704 : Forces 13 101 13 [1,2,0,8,10,0,6,7,12,11,5,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step172693 : Forces 13 101 12 [1,2,0,8,10,0,6,7,0,11,5,4] [] Required := by
  refine splitGap ?_ step260701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260702⟩, True.intro⟩, True.intro⟩, step260703⟩, True.intro⟩, True.intro⟩, step260704⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106637 : Forces 13 101 11 [1,2,0,8,10,0,6,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step172689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172690⟩, True.intro⟩, True.intro⟩, step172691⟩, True.intro⟩, True.intro⟩, step172692⟩, step172693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172694 : Forces 13 101 12 [1,2,0,8,0,10,6,7,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step172695 : Forces 13 101 12 [1,2,11,8,0,10,6,7,0,0,5,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step260705 : Forces 13 101 13 [1,2,0,8,11,10,6,7,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step260706 : Forces 13 101 13 [1,2,12,8,11,10,6,7,0,0,5,4] [] Required := by
  refine collision 0 4 5 8 23 ?_
  decide +kernel

theorem step260707 : Forces 13 101 13 [1,2,0,8,11,10,6,7,12,0,5,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step260708 : Forces 13 101 13 [1,2,0,8,11,10,6,7,0,12,5,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step172696 : Forces 13 101 12 [1,2,0,8,11,10,6,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step260705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260706⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260707⟩, step260708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260709 : Forces 13 101 13 [1,2,0,8,0,10,6,7,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step260710 : Forces 13 101 13 [1,2,12,8,0,10,6,7,11,0,5,4] [] Required := by
  refine collision 0 4 5 8 23 ?_
  decide +kernel

theorem step405431 : Forces 13 101 15 [1,2,0,8,12,10,6,7,11,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405432 : Forces 13 101 15 [1,2,14,8,12,10,6,7,11,0,5,4] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step405433 : Forces 13 101 15 [1,2,0,8,12,10,6,7,11,14,5,4] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step352231 : Forces 13 101 14 [1,2,0,8,12,10,6,7,11,0,5,4] [] Required := by
  refine splitGap ?_ step405431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405432⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260711 : Forces 13 101 13 [1,2,0,8,12,10,6,7,11,0,5,4] [] Required := by
  refine advance 6 8 ?_ step352231
  decide +kernel

theorem step260712 : Forces 13 101 13 [1,2,0,8,0,10,6,7,11,12,5,4] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step172697 : Forces 13 101 12 [1,2,0,8,0,10,6,7,11,0,5,4] [] Required := by
  refine splitGap ?_ step260709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260710⟩, True.intro⟩, step260711⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172698 : Forces 13 101 12 [1,2,0,8,0,10,6,7,0,11,5,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step106638 : Forces 13 101 11 [1,2,0,8,0,10,6,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step172694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172695⟩, True.intro⟩, step172696⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172697⟩, step172698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172699 : Forces 13 101 12 [1,2,0,8,0,0,6,7,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step172700 : Forces 13 101 12 [1,2,11,8,0,0,6,7,10,0,5,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step260713 : Forces 13 101 13 [1,2,0,8,11,0,6,7,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step260714 : Forces 13 101 13 [1,2,12,8,11,0,6,7,10,0,5,4] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step260715 : Forces 13 101 13 [1,2,0,8,11,12,6,7,10,0,5,4] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step260716 : Forces 13 101 13 [1,2,0,8,11,0,6,7,10,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step172701 : Forces 13 101 12 [1,2,0,8,11,0,6,7,10,0,5,4] [] Required := by
  refine splitGap ?_ step260713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260714⟩, True.intro⟩, True.intro⟩, step260715⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172702 : Forces 13 101 12 [1,2,0,8,0,11,6,7,10,0,5,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step172703 : Forces 13 101 12 [1,2,0,8,0,0,6,7,10,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step106639 : Forces 13 101 11 [1,2,0,8,0,0,6,7,10,0,5,4] [] Required := by
  refine splitGap ?_ step172699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172700⟩, True.intro⟩, step172701⟩, step172702⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172704 : Forces 13 101 12 [1,2,0,8,0,0,6,7,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step172705 : Forces 13 101 12 [1,2,11,8,0,0,6,7,0,10,5,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step172706 : Forces 13 101 12 [1,2,0,8,11,0,6,7,0,10,5,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step260717 : Forces 13 101 13 [1,2,0,8,0,11,6,7,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step260718 : Forces 13 101 13 [1,2,12,8,0,11,6,7,0,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step405434 : Forces 13 101 15 [1,2,0,8,12,11,6,7,0,10,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405435 : Forces 13 101 15 [1,2,14,8,12,11,6,7,0,10,5,4] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step405436 : Forces 13 101 15 [1,2,0,8,12,11,6,7,14,10,5,4] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step352232 : Forces 13 101 14 [1,2,0,8,12,11,6,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step405434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405435⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405436⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260719 : Forces 13 101 13 [1,2,0,8,12,11,6,7,0,10,5,4] [] Required := by
  refine advance 6 8 ?_ step352232
  decide +kernel

theorem step260720 : Forces 13 101 13 [1,2,0,8,0,11,6,7,12,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step172707 : Forces 13 101 12 [1,2,0,8,0,11,6,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step260717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260718⟩, True.intro⟩, step260719⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260720⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172708 : Forces 13 101 12 [1,2,0,8,0,0,6,7,11,10,5,4] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step106640 : Forces 13 101 11 [1,2,0,8,0,0,6,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step172704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172705⟩, True.intro⟩, step172706⟩, step172707⟩, True.intro⟩, True.intro⟩, step172708⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55023 : Forces 13 101 10 [1,2,0,8,0,0,6,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step106635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106636⟩, True.intro⟩, step106637⟩, step106638⟩, True.intro⟩, True.intro⟩, step106639⟩, step106640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24610 : Forces 13 101 9 [1,2,0,8,0,0,6,7,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55023
  decide +kernel

theorem step106641 : Forces 13 101 11 [1,2,0,0,8,0,6,7,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step106642 : Forces 13 101 11 [1,2,10,0,8,0,6,7,0,0,5,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step172709 : Forces 13 101 12 [1,2,0,10,8,0,6,7,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step172710 : Forces 13 101 12 [1,2,11,10,8,0,6,7,0,0,5,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step260721 : Forces 13 101 13 [1,2,0,10,8,11,6,7,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step260722 : Forces 13 101 13 [1,2,12,10,8,11,6,7,0,0,5,4] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step260723 : Forces 13 101 13 [1,2,0,10,8,11,6,7,12,0,5,4] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step260724 : Forces 13 101 13 [1,2,0,10,8,11,6,7,0,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step172711 : Forces 13 101 12 [1,2,0,10,8,11,6,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step260721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260722⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260723⟩, step260724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172712 : Forces 13 101 12 [1,2,0,10,8,0,6,7,11,0,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step260725 : Forces 13 101 13 [1,2,0,10,8,0,6,7,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step260726 : Forces 13 101 13 [1,2,12,10,8,0,6,7,0,11,5,4] [] Required := by
  refine priced 1 [(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step260727 : Forces 13 101 13 [1,2,0,10,8,12,6,7,0,11,5,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step260728 : Forces 13 101 13 [1,2,0,10,8,0,6,7,12,11,5,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step172713 : Forces 13 101 12 [1,2,0,10,8,0,6,7,0,11,5,4] [] Required := by
  refine splitGap ?_ step260725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260726⟩, True.intro⟩, True.intro⟩, step260727⟩, True.intro⟩, True.intro⟩, step260728⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106643 : Forces 13 101 11 [1,2,0,10,8,0,6,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step172709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172710⟩, True.intro⟩, True.intro⟩, step172711⟩, True.intro⟩, True.intro⟩, step172712⟩, step172713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172714 : Forces 13 101 12 [1,2,0,0,8,10,6,7,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step172715 : Forces 13 101 12 [1,2,11,0,8,10,6,7,0,0,5,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step260729 : Forces 13 101 13 [1,2,0,11,8,10,6,7,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step260730 : Forces 13 101 13 [1,2,12,11,8,10,6,7,0,0,5,4] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step260731 : Forces 13 101 13 [1,2,0,11,8,10,6,7,12,0,5,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step405437 : Forces 13 101 15 [1,2,0,11,8,10,6,7,0,12,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405438 : Forces 13 101 15 [1,2,14,11,8,10,6,7,0,12,5,4] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step405439 : Forces 13 101 15 [1,2,0,11,8,10,6,7,14,12,5,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step352233 : Forces 13 101 14 [1,2,0,11,8,10,6,7,0,12,5,4] [] Required := by
  refine splitGap ?_ step405437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405438⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405439⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260732 : Forces 13 101 13 [1,2,0,11,8,10,6,7,0,12,5,4] [] Required := by
  refine advance 6 8 ?_ step352233
  decide +kernel

theorem step172716 : Forces 13 101 12 [1,2,0,11,8,10,6,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step260729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260730⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260731⟩, step260732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172717 : Forces 13 101 12 [1,2,0,0,8,10,6,7,11,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step172718 : Forces 13 101 12 [1,2,0,0,8,10,6,7,0,11,5,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step106644 : Forces 13 101 11 [1,2,0,0,8,10,6,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step172714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172715⟩, step172716⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172717⟩, step172718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172719 : Forces 13 101 12 [1,2,0,0,8,0,6,7,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step172720 : Forces 13 101 12 [1,2,11,0,8,0,6,7,10,0,5,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step260733 : Forces 13 101 13 [1,2,0,11,8,0,6,7,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step260734 : Forces 13 101 13 [1,2,12,11,8,0,6,7,10,0,5,4] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step405440 : Forces 13 101 15 [1,2,0,11,8,12,6,7,10,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405441 : Forces 13 101 15 [1,2,14,11,8,12,6,7,10,0,5,4] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step405442 : Forces 13 101 15 [1,2,0,11,8,12,6,7,10,14,5,4] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step352234 : Forces 13 101 14 [1,2,0,11,8,12,6,7,10,0,5,4] [] Required := by
  refine splitGap ?_ step405440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260735 : Forces 13 101 13 [1,2,0,11,8,12,6,7,10,0,5,4] [] Required := by
  refine advance 6 8 ?_ step352234
  decide +kernel

theorem step260736 : Forces 13 101 13 [1,2,0,11,8,0,6,7,10,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step172721 : Forces 13 101 12 [1,2,0,11,8,0,6,7,10,0,5,4] [] Required := by
  refine splitGap ?_ step260733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260734⟩, True.intro⟩, True.intro⟩, step260735⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172722 : Forces 13 101 12 [1,2,0,0,8,11,6,7,10,0,5,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step172723 : Forces 13 101 12 [1,2,0,0,8,0,6,7,10,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step106645 : Forces 13 101 11 [1,2,0,0,8,0,6,7,10,0,5,4] [] Required := by
  refine splitGap ?_ step172719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172720⟩, step172721⟩, True.intro⟩, step172722⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172724 : Forces 13 101 12 [1,2,0,0,8,0,6,7,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step172725 : Forces 13 101 12 [1,2,11,0,8,0,6,7,0,10,5,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step172726 : Forces 13 101 12 [1,2,0,11,8,0,6,7,0,10,5,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step172727 : Forces 13 101 12 [1,2,0,0,8,11,6,7,0,10,5,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step172728 : Forces 13 101 12 [1,2,0,0,8,0,6,7,11,10,5,4] [] Required := by
  refine priced 5001 [(128,p 0x992628f2c518828c2),(385,p 0x990628d2c518828c2),(128,p 0x88e628b1c318818c2)] ?_
  decide +kernel

theorem step106646 : Forces 13 101 11 [1,2,0,0,8,0,6,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step172724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172725⟩, step172726⟩, True.intro⟩, step172727⟩, True.intro⟩, True.intro⟩, step172728⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55024 : Forces 13 101 10 [1,2,0,0,8,0,6,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step106641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106642⟩, step106643⟩, True.intro⟩, step106644⟩, True.intro⟩, True.intro⟩, step106645⟩, step106646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24611 : Forces 13 101 9 [1,2,0,0,8,0,6,7,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55024
  decide +kernel

theorem step106647 : Forces 13 101 11 [1,2,0,0,0,8,6,7,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step106648 : Forces 13 101 11 [1,2,10,0,0,8,6,7,0,0,5,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step172729 : Forces 13 101 12 [1,2,0,10,0,8,6,7,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step172730 : Forces 13 101 12 [1,2,11,10,0,8,6,7,0,0,5,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step172731 : Forces 13 101 12 [1,2,0,10,11,8,6,7,0,0,5,4] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step260737 : Forces 13 101 13 [1,2,0,10,0,8,6,7,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step260738 : Forces 13 101 13 [1,2,12,10,0,8,6,7,11,0,5,4] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step432756 : Forces 13 101 16 [1,2,0,10,12,8,6,7,11,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step432757 : Forces 13 101 16 [1,2,15,10,12,8,6,7,11,0,5,4] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step432758 : Forces 13 101 16 [1,2,0,10,12,8,6,7,11,15,5,4] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step405443 : Forces 13 101 15 [1,2,0,10,12,8,6,7,11,0,5,4] [] Required := by
  refine splitGap ?_ step432756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432757⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352235 : Forces 13 101 14 [1,2,0,10,12,8,6,7,11,0,5,4] [] Required := by
  refine advance 5 7 ?_ step405443
  decide +kernel

theorem step260739 : Forces 13 101 13 [1,2,0,10,12,8,6,7,11,0,5,4] [] Required := by
  refine advance 6 8 ?_ step352235
  decide +kernel

theorem step260740 : Forces 13 101 13 [1,2,0,10,0,8,6,7,11,12,5,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step172732 : Forces 13 101 12 [1,2,0,10,0,8,6,7,11,0,5,4] [] Required := by
  refine splitGap ?_ step260737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260738⟩, True.intro⟩, step260739⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260741 : Forces 13 101 13 [1,2,0,10,0,8,6,7,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step260742 : Forces 13 101 13 [1,2,12,10,0,8,6,7,0,11,5,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step260743 : Forces 13 101 13 [1,2,0,10,12,8,6,7,0,11,5,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step260744 : Forces 13 101 13 [1,2,0,10,0,8,6,7,12,11,5,4] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step172733 : Forces 13 101 12 [1,2,0,10,0,8,6,7,0,11,5,4] [] Required := by
  refine splitGap ?_ step260741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260742⟩, True.intro⟩, step260743⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260744⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106649 : Forces 13 101 11 [1,2,0,10,0,8,6,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step172729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172730⟩, True.intro⟩, step172731⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172732⟩, step172733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172734 : Forces 13 101 12 [1,2,0,0,10,8,6,7,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step172735 : Forces 13 101 12 [1,2,11,0,10,8,6,7,0,0,5,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step172736 : Forces 13 101 12 [1,2,0,11,10,8,6,7,0,0,5,4] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step172737 : Forces 13 101 12 [1,2,0,0,10,8,6,7,11,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step260745 : Forces 13 101 13 [1,2,0,0,10,8,6,7,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step260746 : Forces 13 101 13 [1,2,12,0,10,8,6,7,0,11,5,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step432759 : Forces 13 101 16 [1,2,0,12,10,8,6,7,0,11,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432760 : Forces 13 101 16 [1,2,15,12,10,8,6,7,0,11,5,4] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step432761 : Forces 13 101 16 [1,2,0,12,10,8,6,7,15,11,5,4] [] Required := by
  refine collision 4 8 8 11 31 ?_
  decide +kernel

theorem step405444 : Forces 13 101 15 [1,2,0,12,10,8,6,7,0,11,5,4] [] Required := by
  refine splitGap ?_ step432759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432760⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432761⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352236 : Forces 13 101 14 [1,2,0,12,10,8,6,7,0,11,5,4] [] Required := by
  refine advance 5 7 ?_ step405444
  decide +kernel

theorem step260747 : Forces 13 101 13 [1,2,0,12,10,8,6,7,0,11,5,4] [] Required := by
  refine advance 6 8 ?_ step352236
  decide +kernel

theorem step260748 : Forces 13 101 13 [1,2,0,0,10,8,6,7,12,11,5,4] [] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step172738 : Forces 13 101 12 [1,2,0,0,10,8,6,7,0,11,5,4] [] Required := by
  refine splitGap ?_ step260745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260746⟩, step260747⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260748⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106650 : Forces 13 101 11 [1,2,0,0,10,8,6,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step172734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172735⟩, step172736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172737⟩, step172738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172739 : Forces 13 101 12 [1,2,0,0,0,8,6,7,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step172740 : Forces 13 101 12 [1,2,11,0,0,8,6,7,10,0,5,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step260749 : Forces 13 101 13 [1,2,0,11,0,8,6,7,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step260750 : Forces 13 101 13 [1,2,12,11,0,8,6,7,10,0,5,4] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step260751 : Forces 13 101 13 [1,2,0,11,12,8,6,7,10,0,5,4] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step260752 : Forces 13 101 13 [1,2,0,11,0,8,6,7,10,12,5,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step172741 : Forces 13 101 12 [1,2,0,11,0,8,6,7,10,0,5,4] [] Required := by
  refine splitGap ?_ step260749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260750⟩, True.intro⟩, step260751⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260753 : Forces 13 101 13 [1,2,0,0,11,8,6,7,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step260754 : Forces 13 101 13 [1,2,12,0,11,8,6,7,10,0,5,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step260755 : Forces 13 101 13 [1,2,0,12,11,8,6,7,10,0,5,4] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step260756 : Forces 13 101 13 [1,2,0,0,11,8,6,7,10,12,5,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step172742 : Forces 13 101 12 [1,2,0,0,11,8,6,7,10,0,5,4] [] Required := by
  refine splitGap ?_ step260753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260754⟩, step260755⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172743 : Forces 13 101 12 [1,2,0,0,0,8,6,7,10,11,5,4] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step106651 : Forces 13 101 11 [1,2,0,0,0,8,6,7,10,0,5,4] [] Required := by
  refine splitGap ?_ step172739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172740⟩, step172741⟩, step172742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172744 : Forces 13 101 12 [1,2,0,0,0,8,6,7,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step172745 : Forces 13 101 12 [1,2,11,0,0,8,6,7,0,10,5,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step260757 : Forces 13 101 13 [1,2,0,11,0,8,6,7,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step260758 : Forces 13 101 13 [1,2,12,11,0,8,6,7,0,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step444646 : Forces 13 101 17 [1,2,0,11,12,8,6,7,0,10,5,4] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step444647 : Forces 13 101 17 [1,2,16,11,12,8,6,7,0,10,5,4] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step444648 : Forces 13 101 17 [1,2,0,11,12,8,6,7,16,10,5,4] [] Required := by
  refine collision 3 6 8 11 31 ?_
  decide +kernel

theorem step432762 : Forces 13 101 16 [1,2,0,11,12,8,6,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step444646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444647⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444648⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405445 : Forces 13 101 15 [1,2,0,11,12,8,6,7,0,10,5,4] [] Required := by
  refine advance 9 11 ?_ step432762
  decide +kernel

theorem step352237 : Forces 13 101 14 [1,2,0,11,12,8,6,7,0,10,5,4] [] Required := by
  refine advance 5 7 ?_ step405445
  decide +kernel

theorem step260759 : Forces 13 101 13 [1,2,0,11,12,8,6,7,0,10,5,4] [] Required := by
  refine advance 6 8 ?_ step352237
  decide +kernel

theorem step260760 : Forces 13 101 13 [1,2,0,11,0,8,6,7,12,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step172746 : Forces 13 101 12 [1,2,0,11,0,8,6,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step260757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260758⟩, True.intro⟩, step260759⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260760⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172747 : Forces 13 101 12 [1,2,0,0,11,8,6,7,0,10,5,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step172748 : Forces 13 101 12 [1,2,0,0,0,8,6,7,11,10,5,4] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step106652 : Forces 13 101 11 [1,2,0,0,0,8,6,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step172744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172745⟩, step172746⟩, step172747⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172748⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55025 : Forces 13 101 10 [1,2,0,0,0,8,6,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step106647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106648⟩, step106649⟩, step106650⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106651⟩, step106652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24612 : Forces 13 101 9 [1,2,0,0,0,8,6,7,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55025
  decide +kernel

theorem step106653 : Forces 13 101 11 [1,2,0,0,0,0,6,7,8,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step106654 : Forces 13 101 11 [1,2,10,0,0,0,6,7,8,0,5,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step172749 : Forces 13 101 12 [1,2,0,10,0,0,6,7,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step172750 : Forces 13 101 12 [1,2,11,10,0,0,6,7,8,0,5,4] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step172751 : Forces 13 101 12 [1,2,0,10,11,0,6,7,8,0,5,4] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step260761 : Forces 13 101 13 [1,2,0,10,0,11,6,7,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step260762 : Forces 13 101 13 [1,2,12,10,0,11,6,7,8,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step405446 : Forces 13 101 15 [1,2,0,10,12,11,6,7,8,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405447 : Forces 13 101 15 [1,2,14,10,12,11,6,7,8,0,5,4] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step405448 : Forces 13 101 15 [1,2,0,10,12,11,6,7,8,14,5,4] [] Required := by
  refine collision 4 6 9 12 23 ?_
  decide +kernel

theorem step352238 : Forces 13 101 14 [1,2,0,10,12,11,6,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step405446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260763 : Forces 13 101 13 [1,2,0,10,12,11,6,7,8,0,5,4] [] Required := by
  refine advance 6 8 ?_ step352238
  decide +kernel

theorem step260764 : Forces 13 101 13 [1,2,0,10,0,11,6,7,8,12,5,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step172752 : Forces 13 101 12 [1,2,0,10,0,11,6,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step260761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260762⟩, True.intro⟩, step260763⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172753 : Forces 13 101 12 [1,2,0,10,0,0,6,7,8,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step106655 : Forces 13 101 11 [1,2,0,10,0,0,6,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step172749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172750⟩, True.intro⟩, step172751⟩, step172752⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172754 : Forces 13 101 12 [1,2,0,0,10,0,6,7,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step172755 : Forces 13 101 12 [1,2,11,0,10,0,6,7,8,0,5,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step172756 : Forces 13 101 12 [1,2,0,11,10,0,6,7,8,0,5,4] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step172757 : Forces 13 101 12 [1,2,0,0,10,11,6,7,8,0,5,4] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step172758 : Forces 13 101 12 [1,2,0,0,10,0,6,7,8,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step106656 : Forces 13 101 11 [1,2,0,0,10,0,6,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step172754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172755⟩, step172756⟩, True.intro⟩, step172757⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172759 : Forces 13 101 12 [1,2,0,0,0,10,6,7,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step172760 : Forces 13 101 12 [1,2,11,0,0,10,6,7,8,0,5,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step260765 : Forces 13 101 13 [1,2,0,11,0,10,6,7,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step260766 : Forces 13 101 13 [1,2,12,11,0,10,6,7,8,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step260767 : Forces 13 101 13 [1,2,0,11,12,10,6,7,8,0,5,4] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step260768 : Forces 13 101 13 [1,2,0,11,0,10,6,7,8,12,5,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step172761 : Forces 13 101 12 [1,2,0,11,0,10,6,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step260765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260766⟩, True.intro⟩, step260767⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172762 : Forces 13 101 12 [1,2,0,0,11,10,6,7,8,0,5,4] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step172763 : Forces 13 101 12 [1,2,0,0,0,10,6,7,8,11,5,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step106657 : Forces 13 101 11 [1,2,0,0,0,10,6,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step172759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172760⟩, step172761⟩, step172762⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106658 : Forces 13 101 11 [1,2,0,0,0,0,6,7,8,10,5,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step55026 : Forces 13 101 10 [1,2,0,0,0,0,6,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step106653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106654⟩, step106655⟩, step106656⟩, step106657⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24613 : Forces 13 101 9 [1,2,0,0,0,0,6,7,8,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55026
  decide +kernel

theorem step24614 : Forces 13 101 9 [1,2,0,0,0,0,6,7,0,8,5,4] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step11066 : Forces 13 101 8 [1,2,0,0,0,0,6,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step24608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24609⟩, step24610⟩, step24611⟩, step24612⟩, True.intro⟩, True.intro⟩, step24613⟩, step24614⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
