import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step178839 : Forces 13 101 12 [1,4,0,0,7,8,2,0,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step178840 : Forces 13 101 12 [1,4,11,0,7,8,2,0,0,0,6,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step266799 : Forces 13 101 13 [1,4,0,11,7,8,2,0,0,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step266800 : Forces 13 101 13 [1,4,12,11,7,8,2,0,0,0,6,3] [] Required := by
  refine collision 0 3 4 7 17 ?_
  decide +kernel

theorem step266801 : Forces 13 101 13 [1,4,0,11,7,8,2,12,0,0,6,3] [] Required := by
  refine priced 10002 [(1667,p 0x195c94a04a4e24418820c2),(1666,p 0x2a4a52)] ?_
  decide +kernel

theorem step356502 : Forces 13 101 14 [1,4,0,11,7,8,2,0,12,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step356503 : Forces 13 101 14 [1,4,13,11,7,8,2,0,12,0,6,3] [] Required := by
  refine collision 1 3 4 7 17 ?_
  decide +kernel

theorem step356504 : Forces 13 101 14 [1,4,0,11,7,8,2,13,12,0,6,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step407629 : Forces 13 101 15 [1,4,0,11,7,8,2,0,12,13,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step407630 : Forces 13 101 15 [1,4,14,11,7,8,2,0,12,13,6,3] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step407631 : Forces 13 101 15 [1,4,0,11,7,8,2,14,12,13,6,3] [] Required := by
  refine collision 4 8 8 11 31 ?_
  decide +kernel

theorem step356505 : Forces 13 101 14 [1,4,0,11,7,8,2,0,12,13,6,3] [] Required := by
  refine splitGap ?_ step407629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407630⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407631⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266802 : Forces 13 101 13 [1,4,0,11,7,8,2,0,12,0,6,3] [] Required := by
  refine splitGap ?_ step356502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356503⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356504⟩, True.intro⟩, step356505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266803 : Forces 13 101 13 [1,4,0,11,7,8,2,0,0,12,6,3] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step178841 : Forces 13 101 12 [1,4,0,11,7,8,2,0,0,0,6,3] [] Required := by
  refine splitGap ?_ step266799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266800⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266801⟩, step266802⟩, step266803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178842 : Forces 13 101 12 [1,4,0,0,7,8,2,11,0,0,6,3] [] Required := by
  refine priced 3 [(1,p 0x653252812938b1c318818c2)] ?_
  decide +kernel

theorem step266804 : Forces 13 101 13 [1,4,0,0,7,8,2,0,11,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step266805 : Forces 13 101 13 [1,4,12,0,7,8,2,0,11,0,6,3] [] Required := by
  refine collision 0 3 4 7 17 ?_
  decide +kernel

theorem step356506 : Forces 13 101 14 [1,4,0,12,7,8,2,0,11,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step356507 : Forces 13 101 14 [1,4,13,12,7,8,2,0,11,0,6,3] [] Required := by
  refine collision 1 3 4 7 17 ?_
  decide +kernel

theorem step356508 : Forces 13 101 14 [1,4,0,12,7,8,2,13,11,0,6,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step356509 : Forces 13 101 14 [1,4,0,12,7,8,2,0,11,13,6,3] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step266806 : Forces 13 101 13 [1,4,0,12,7,8,2,0,11,0,6,3] [] Required := by
  refine splitGap ?_ step356506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356507⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356508⟩, True.intro⟩, step356509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266807 : Forces 13 101 13 [1,4,0,0,7,8,2,12,11,0,6,3] [] Required := by
  refine priced 10006 [(417,p 0x64c5246290314718a3133c718838c2),(1250,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step356510 : Forces 13 101 14 [1,4,0,0,7,8,2,0,11,12,6,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step356511 : Forces 13 101 14 [1,4,13,0,7,8,2,0,11,12,6,3] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step407632 : Forces 13 101 15 [1,4,0,13,7,8,2,0,11,12,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step407633 : Forces 13 101 15 [1,4,14,13,7,8,2,0,11,12,6,3] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step407634 : Forces 13 101 15 [1,4,0,13,7,8,2,14,11,12,6,3] [] Required := by
  refine priced 3 [(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step356512 : Forces 13 101 14 [1,4,0,13,7,8,2,0,11,12,6,3] [] Required := by
  refine splitGap ?_ step407632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407633⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407634⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356513 : Forces 13 101 14 [1,4,0,0,7,8,2,13,11,12,6,3] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step266808 : Forces 13 101 13 [1,4,0,0,7,8,2,0,11,12,6,3] [] Required := by
  refine splitGap ?_ step356510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356511⟩, step356512⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356513⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178843 : Forces 13 101 12 [1,4,0,0,7,8,2,0,11,0,6,3] [] Required := by
  refine splitGap ?_ step266804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266805⟩, step266806⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266807⟩, True.intro⟩, step266808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178844 : Forces 13 101 12 [1,4,0,0,7,8,2,0,0,11,6,3] [] Required := by
  refine collision 4 7 9 11 17 ?_
  decide +kernel

theorem step111454 : Forces 13 101 11 [1,4,0,0,7,8,2,0,0,0,6,3] [] Required := by
  refine splitGap ?_ step178839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178840⟩, step178841⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178842⟩, step178843⟩, step178844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59043 : Forces 13 101 10 [1,4,0,0,7,8,2,0,0,0,6,3] [] Required := by
  refine advance 5 7 ?_ step111454
  decide +kernel

theorem step27298 : Forces 13 101 9 [1,4,0,0,7,8,2,0,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step59043
  decide +kernel

theorem step178845 : Forces 13 101 12 [1,4,0,0,7,0,2,8,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step266809 : Forces 13 101 13 [1,4,11,0,7,0,2,8,0,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step356514 : Forces 13 101 14 [1,4,11,12,7,0,2,8,0,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step356515 : Forces 13 101 14 [1,4,11,12,7,13,2,8,0,0,6,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step356516 : Forces 13 101 14 [1,4,11,12,7,0,2,8,13,0,6,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step356517 : Forces 13 101 14 [1,4,11,12,7,0,2,8,0,13,6,3] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step266810 : Forces 13 101 13 [1,4,11,12,7,0,2,8,0,0,6,3] [] Required := by
  refine splitGap ?_ step356514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356515⟩, True.intro⟩, True.intro⟩, step356516⟩, step356517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266811 : Forces 13 101 13 [1,4,11,0,7,12,2,8,0,0,6,3] [] Required := by
  refine priced 5 [(1,p 0xca64a502527162106),(1,p 0x174c94a02908)] ?_
  decide +kernel

theorem step356518 : Forces 13 101 14 [1,4,11,0,7,0,2,8,12,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step356519 : Forces 13 101 14 [1,4,11,13,7,0,2,8,12,0,6,3] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step356520 : Forces 13 101 14 [1,4,11,0,7,13,2,8,12,0,6,3] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step356521 : Forces 13 101 14 [1,4,11,0,7,0,2,8,12,13,6,3] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step266812 : Forces 13 101 13 [1,4,11,0,7,0,2,8,12,0,6,3] [] Required := by
  refine splitGap ?_ step356518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356519⟩, True.intro⟩, step356520⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356522 : Forces 13 101 14 [1,4,11,0,7,0,2,8,0,12,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step407635 : Forces 13 101 15 [1,4,11,13,7,0,2,8,0,12,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step407636 : Forces 13 101 15 [1,4,11,13,7,14,2,8,0,12,6,3] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step407637 : Forces 13 101 15 [1,4,11,13,7,0,2,8,14,12,6,3] [] Required := by
  refine collision 1 5 8 12 35 ?_
  decide +kernel

theorem step356523 : Forces 13 101 14 [1,4,11,13,7,0,2,8,0,12,6,3] [] Required := by
  refine splitGap ?_ step407635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407636⟩, True.intro⟩, True.intro⟩, step407637⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356524 : Forces 13 101 14 [1,4,11,0,7,13,2,8,0,12,6,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step356525 : Forces 13 101 14 [1,4,11,0,7,0,2,8,13,12,6,3] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step266813 : Forces 13 101 13 [1,4,11,0,7,0,2,8,0,12,6,3] [] Required := by
  refine splitGap ?_ step356522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356523⟩, True.intro⟩, step356524⟩, True.intro⟩, True.intro⟩, step356525⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178846 : Forces 13 101 12 [1,4,11,0,7,0,2,8,0,0,6,3] [] Required := by
  refine splitGap ?_ step266809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step266810⟩, True.intro⟩, step266811⟩, True.intro⟩, True.intro⟩, step266812⟩, step266813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266814 : Forces 13 101 13 [1,4,0,11,7,0,2,8,0,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step356526 : Forces 13 101 14 [1,4,12,11,7,0,2,8,0,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step356527 : Forces 13 101 14 [1,4,12,11,7,13,2,8,0,0,6,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step356528 : Forces 13 101 14 [1,4,12,11,7,0,2,8,13,0,6,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step407638 : Forces 13 101 15 [1,4,12,11,7,0,2,8,0,13,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step407639 : Forces 13 101 15 [1,4,12,11,7,14,2,8,0,13,6,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step407640 : Forces 13 101 15 [1,4,12,11,7,0,2,8,14,13,6,3] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step356529 : Forces 13 101 14 [1,4,12,11,7,0,2,8,0,13,6,3] [] Required := by
  refine splitGap ?_ step407638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407639⟩, True.intro⟩, True.intro⟩, step407640⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266815 : Forces 13 101 13 [1,4,12,11,7,0,2,8,0,0,6,3] [] Required := by
  refine splitGap ?_ step356526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356527⟩, True.intro⟩, True.intro⟩, step356528⟩, step356529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356530 : Forces 13 101 14 [1,4,0,11,7,12,2,8,0,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step356531 : Forces 13 101 14 [1,4,13,11,7,12,2,8,0,0,6,3] [] Required := by
  refine collision 0 4 4 8 29 ?_
  decide +kernel

theorem step356532 : Forces 13 101 14 [1,4,0,11,7,12,2,8,13,0,6,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step356533 : Forces 13 101 14 [1,4,0,11,7,12,2,8,0,13,6,3] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step266816 : Forces 13 101 13 [1,4,0,11,7,12,2,8,0,0,6,3] [] Required := by
  refine splitGap ?_ step356530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356531⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356532⟩, step356533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356534 : Forces 13 101 14 [1,4,0,11,7,0,2,8,12,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step356535 : Forces 13 101 14 [1,4,13,11,7,0,2,8,12,0,6,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step356536 : Forces 13 101 14 [1,4,0,11,7,13,2,8,12,0,6,3] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step356537 : Forces 13 101 14 [1,4,0,11,7,0,2,8,12,13,6,3] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step266817 : Forces 13 101 13 [1,4,0,11,7,0,2,8,12,0,6,3] [] Required := by
  refine splitGap ?_ step356534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356535⟩, True.intro⟩, True.intro⟩, step356536⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266818 : Forces 13 101 13 [1,4,0,11,7,0,2,8,0,12,6,3] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step178847 : Forces 13 101 12 [1,4,0,11,7,0,2,8,0,0,6,3] [] Required := by
  refine splitGap ?_ step266814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266815⟩, True.intro⟩, True.intro⟩, step266816⟩, True.intro⟩, True.intro⟩, step266817⟩, step266818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178848 : Forces 13 101 12 [1,4,0,0,7,11,2,8,0,0,6,3] [] Required := by
  refine priced 3 [(1,p 0x653252812938b1c318818c2)] ?_
  decide +kernel

theorem step266819 : Forces 13 101 13 [1,4,0,0,7,0,2,8,11,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step356538 : Forces 13 101 14 [1,4,12,0,7,0,2,8,11,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step407641 : Forces 13 101 15 [1,4,12,13,7,0,2,8,11,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step407642 : Forces 13 101 15 [1,4,12,13,7,14,2,8,11,0,6,3] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step407643 : Forces 13 101 15 [1,4,12,13,7,0,2,8,11,14,6,3] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step356539 : Forces 13 101 14 [1,4,12,13,7,0,2,8,11,0,6,3] [] Required := by
  refine splitGap ?_ step407641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407642⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356540 : Forces 13 101 14 [1,4,12,0,7,13,2,8,11,0,6,3] [] Required := by
  refine priced 3 [(1,p 0x314a162106)] ?_
  decide +kernel

theorem step356541 : Forces 13 101 14 [1,4,12,0,7,0,2,8,11,13,6,3] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step266820 : Forces 13 101 13 [1,4,12,0,7,0,2,8,11,0,6,3] [] Required := by
  refine splitGap ?_ step356538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356539⟩, True.intro⟩, step356540⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266821 : Forces 13 101 13 [1,4,0,12,7,0,2,8,11,0,6,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step266822 : Forces 13 101 13 [1,4,0,0,7,12,2,8,11,0,6,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step266823 : Forces 13 101 13 [1,4,0,0,7,0,2,8,11,12,6,3] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step178849 : Forces 13 101 12 [1,4,0,0,7,0,2,8,11,0,6,3] [] Required := by
  refine splitGap ?_ step266819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266820⟩, step266821⟩, True.intro⟩, step266822⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266824 : Forces 13 101 13 [1,4,0,0,7,0,2,8,0,11,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step266825 : Forces 13 101 13 [1,4,12,0,7,0,2,8,0,11,6,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step356542 : Forces 13 101 14 [1,4,0,12,7,0,2,8,0,11,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step356543 : Forces 13 101 14 [1,4,13,12,7,0,2,8,0,11,6,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step356544 : Forces 13 101 14 [1,4,0,12,7,13,2,8,0,11,6,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step356545 : Forces 13 101 14 [1,4,0,12,7,0,2,8,13,11,6,3] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step266826 : Forces 13 101 13 [1,4,0,12,7,0,2,8,0,11,6,3] [] Required := by
  refine splitGap ?_ step356542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356543⟩, True.intro⟩, True.intro⟩, step356544⟩, True.intro⟩, True.intro⟩, step356545⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266827 : Forces 13 101 13 [1,4,0,0,7,12,2,8,0,11,6,3] [] Required := by
  refine priced 10000 [(1667,p 0x15252812938b1c318818c2),(1666,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step266828 : Forces 13 101 13 [1,4,0,0,7,0,2,8,12,11,6,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step178850 : Forces 13 101 12 [1,4,0,0,7,0,2,8,0,11,6,3] [] Required := by
  refine splitGap ?_ step266824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266825⟩, step266826⟩, True.intro⟩, step266827⟩, True.intro⟩, True.intro⟩, step266828⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111455 : Forces 13 101 11 [1,4,0,0,7,0,2,8,0,0,6,3] [] Required := by
  refine splitGap ?_ step178845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178846⟩, step178847⟩, True.intro⟩, step178848⟩, True.intro⟩, True.intro⟩, step178849⟩, step178850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59044 : Forces 13 101 10 [1,4,0,0,7,0,2,8,0,0,6,3] [] Required := by
  refine advance 6 8 ?_ step111455
  decide +kernel

theorem step27299 : Forces 13 101 9 [1,4,0,0,7,0,2,8,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step59044
  decide +kernel

theorem step111456 : Forces 13 101 11 [1,4,0,0,7,0,2,0,8,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step178851 : Forces 13 101 12 [1,4,10,0,7,0,2,0,8,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step266829 : Forces 13 101 13 [1,4,10,11,7,0,2,0,8,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step266830 : Forces 13 101 13 [1,4,10,11,7,12,2,0,8,0,6,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step266831 : Forces 13 101 13 [1,4,10,11,7,0,2,12,8,0,6,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step266832 : Forces 13 101 13 [1,4,10,11,7,0,2,0,8,12,6,3] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step178852 : Forces 13 101 12 [1,4,10,11,7,0,2,0,8,0,6,3] [] Required := by
  refine splitGap ?_ step266829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266830⟩, True.intro⟩, step266831⟩, True.intro⟩, step266832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266833 : Forces 13 101 13 [1,4,10,0,7,11,2,0,8,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step266834 : Forces 13 101 13 [1,4,10,12,7,11,2,0,8,0,6,3] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step266835 : Forces 13 101 13 [1,4,10,0,7,11,2,12,8,0,6,3] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step266836 : Forces 13 101 13 [1,4,10,0,7,11,2,0,8,12,6,3] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step178853 : Forces 13 101 12 [1,4,10,0,7,11,2,0,8,0,6,3] [] Required := by
  refine splitGap ?_ step266833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step266834⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266835⟩, True.intro⟩, step266836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266837 : Forces 13 101 13 [1,4,10,0,7,0,2,11,8,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step266838 : Forces 13 101 13 [1,4,10,12,7,0,2,11,8,0,6,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step266839 : Forces 13 101 13 [1,4,10,0,7,12,2,11,8,0,6,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step266840 : Forces 13 101 13 [1,4,10,0,7,0,2,11,8,12,6,3] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step178854 : Forces 13 101 12 [1,4,10,0,7,0,2,11,8,0,6,3] [] Required := by
  refine splitGap ?_ step266837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step266838⟩, True.intro⟩, step266839⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266841 : Forces 13 101 13 [1,4,10,0,7,0,2,0,8,11,6,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step266842 : Forces 13 101 13 [1,4,10,12,7,0,2,0,8,11,6,3] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step266843 : Forces 13 101 13 [1,4,10,0,7,12,2,0,8,11,6,3] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step266844 : Forces 13 101 13 [1,4,10,0,7,0,2,12,8,11,6,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step178855 : Forces 13 101 12 [1,4,10,0,7,0,2,0,8,11,6,3] [] Required := by
  refine splitGap ?_ step266841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step266842⟩, True.intro⟩, step266843⟩, True.intro⟩, step266844⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111457 : Forces 13 101 11 [1,4,10,0,7,0,2,0,8,0,6,3] [] Required := by
  refine splitGap ?_ step178851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178852⟩, True.intro⟩, step178853⟩, True.intro⟩, step178854⟩, True.intro⟩, step178855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178856 : Forces 13 101 12 [1,4,0,10,7,0,2,0,8,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step266845 : Forces 13 101 13 [1,4,11,10,7,0,2,0,8,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step266846 : Forces 13 101 13 [1,4,11,10,7,12,2,0,8,0,6,3] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step356546 : Forces 13 101 14 [1,4,11,10,7,0,2,12,8,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step356547 : Forces 13 101 14 [1,4,11,10,7,13,2,12,8,0,6,3] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step356548 : Forces 13 101 14 [1,4,11,10,7,0,2,12,8,13,6,3] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step266847 : Forces 13 101 13 [1,4,11,10,7,0,2,12,8,0,6,3] [] Required := by
  refine splitGap ?_ step356546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356547⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266848 : Forces 13 101 13 [1,4,11,10,7,0,2,0,8,12,6,3] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step178857 : Forces 13 101 12 [1,4,11,10,7,0,2,0,8,0,6,3] [] Required := by
  refine splitGap ?_ step266845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266846⟩, True.intro⟩, step266847⟩, True.intro⟩, step266848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266849 : Forces 13 101 13 [1,4,0,10,7,11,2,0,8,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step266850 : Forces 13 101 13 [1,4,12,10,7,11,2,0,8,0,6,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step266851 : Forces 13 101 13 [1,4,0,10,7,11,2,12,8,0,6,3] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step266852 : Forces 13 101 13 [1,4,0,10,7,11,2,0,8,12,6,3] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step178858 : Forces 13 101 12 [1,4,0,10,7,11,2,0,8,0,6,3] [] Required := by
  refine splitGap ?_ step266849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266850⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266851⟩, True.intro⟩, step266852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266853 : Forces 13 101 13 [1,4,0,10,7,0,2,11,8,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step266854 : Forces 13 101 13 [1,4,12,10,7,0,2,11,8,0,6,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step266855 : Forces 13 101 13 [1,4,0,10,7,12,2,11,8,0,6,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step266856 : Forces 13 101 13 [1,4,0,10,7,0,2,11,8,12,6,3] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step178859 : Forces 13 101 12 [1,4,0,10,7,0,2,11,8,0,6,3] [] Required := by
  refine splitGap ?_ step266853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266854⟩, True.intro⟩, True.intro⟩, step266855⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178860 : Forces 13 101 12 [1,4,0,10,7,0,2,0,8,11,6,3] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step111458 : Forces 13 101 11 [1,4,0,10,7,0,2,0,8,0,6,3] [] Required := by
  refine splitGap ?_ step178856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178857⟩, True.intro⟩, True.intro⟩, step178858⟩, True.intro⟩, step178859⟩, True.intro⟩, step178860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178861 : Forces 13 101 12 [1,4,0,0,7,10,2,0,8,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step356549 : Forces 13 101 14 [1,4,11,0,7,10,2,0,8,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step356550 : Forces 13 101 14 [1,4,11,13,7,10,2,0,8,0,6,3] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step356551 : Forces 13 101 14 [1,4,11,0,7,10,2,13,8,0,6,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step356552 : Forces 13 101 14 [1,4,11,0,7,10,2,0,8,13,6,3] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step266857 : Forces 13 101 13 [1,4,11,0,7,10,2,0,8,0,6,3] [] Required := by
  refine splitGap ?_ step356549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356550⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356551⟩, True.intro⟩, step356552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178862 : Forces 13 101 12 [1,4,11,0,7,10,2,0,8,0,6,3] [] Required := by
  refine advance 5 7 ?_ step266857
  decide +kernel

theorem step356553 : Forces 13 101 14 [1,4,0,11,7,10,2,0,8,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step356554 : Forces 13 101 14 [1,4,13,11,7,10,2,0,8,0,6,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step356555 : Forces 13 101 14 [1,4,0,11,7,10,2,13,8,0,6,3] [] Required := by
  refine priced 10005 [(333,p 0x326292314818a38c518528a3c718838c2),(334,p 0x19314918a40c51c5a8c3c718838c2)] ?_
  decide +kernel

theorem step356556 : Forces 13 101 14 [1,4,0,11,7,10,2,0,8,13,6,3] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step266858 : Forces 13 101 13 [1,4,0,11,7,10,2,0,8,0,6,3] [] Required := by
  refine splitGap ?_ step356553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356555⟩, True.intro⟩, step356556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178863 : Forces 13 101 12 [1,4,0,11,7,10,2,0,8,0,6,3] [] Required := by
  refine advance 5 7 ?_ step266858
  decide +kernel

theorem step178864 : Forces 13 101 12 [1,4,0,0,7,10,2,11,8,0,6,3] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step178865 : Forces 13 101 12 [1,4,0,0,7,10,2,0,8,11,6,3] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step111459 : Forces 13 101 11 [1,4,0,0,7,10,2,0,8,0,6,3] [] Required := by
  refine splitGap ?_ step178861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178862⟩, step178863⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178864⟩, True.intro⟩, step178865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178866 : Forces 13 101 12 [1,4,0,0,7,0,2,10,8,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step356557 : Forces 13 101 14 [1,4,11,0,7,0,2,10,8,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step356558 : Forces 13 101 14 [1,4,11,13,7,0,2,10,8,0,6,3] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step356559 : Forces 13 101 14 [1,4,11,0,7,13,2,10,8,0,6,3] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step356560 : Forces 13 101 14 [1,4,11,0,7,0,2,10,8,13,6,3] [] Required := by
  refine priced 9 [(1,p 0x4c831458a41852082902),(1,p 0x73182108)] ?_
  decide +kernel

theorem step266859 : Forces 13 101 13 [1,4,11,0,7,0,2,10,8,0,6,3] [] Required := by
  refine splitGap ?_ step356557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356558⟩, True.intro⟩, step356559⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178867 : Forces 13 101 12 [1,4,11,0,7,0,2,10,8,0,6,3] [] Required := by
  refine advance 6 8 ?_ step266859
  decide +kernel

theorem step178868 : Forces 13 101 12 [1,4,0,11,7,0,2,10,8,0,6,3] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step178869 : Forces 13 101 12 [1,4,0,0,7,11,2,10,8,0,6,3] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step178870 : Forces 13 101 12 [1,4,0,0,7,0,2,10,8,11,6,3] [] Required := by
  refine collision 6 9 9 12 20 ?_
  decide +kernel

theorem step111460 : Forces 13 101 11 [1,4,0,0,7,0,2,10,8,0,6,3] [] Required := by
  refine splitGap ?_ step178866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178867⟩, step178868⟩, True.intro⟩, step178869⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178871 : Forces 13 101 12 [1,4,0,0,7,0,2,0,8,10,6,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step178872 : Forces 13 101 12 [1,4,11,0,7,0,2,0,8,10,6,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step178873 : Forces 13 101 12 [1,4,0,11,7,0,2,0,8,10,6,3] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step178874 : Forces 13 101 12 [1,4,0,0,7,11,2,0,8,10,6,3] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step178875 : Forces 13 101 12 [1,4,0,0,7,0,2,11,8,10,6,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step111461 : Forces 13 101 11 [1,4,0,0,7,0,2,0,8,10,6,3] [] Required := by
  refine splitGap ?_ step178871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178872⟩, step178873⟩, True.intro⟩, step178874⟩, True.intro⟩, step178875⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59045 : Forces 13 101 10 [1,4,0,0,7,0,2,0,8,0,6,3] [] Required := by
  refine splitGap ?_ step111456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111457⟩, step111458⟩, True.intro⟩, step111459⟩, True.intro⟩, step111460⟩, True.intro⟩, step111461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27300 : Forces 13 101 9 [1,4,0,0,7,0,2,0,8,0,6,3] [] Required := by
  refine advance 10 12 ?_ step59045
  decide +kernel

theorem step111462 : Forces 13 101 11 [1,4,0,0,7,0,2,0,0,8,6,3] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step111463 : Forces 13 101 11 [1,4,10,0,7,0,2,0,0,8,6,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step111464 : Forces 13 101 11 [1,4,0,10,7,0,2,0,0,8,6,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step111465 : Forces 13 101 11 [1,4,0,0,7,10,2,0,0,8,6,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step178876 : Forces 13 101 12 [1,4,0,0,7,0,2,10,0,8,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step178877 : Forces 13 101 12 [1,4,11,0,7,0,2,10,0,8,6,3] [] Required := by
  refine priced 4 [(1,p 0x1494873182908),(1,p 0x1294873182108),(1,p 0x94a42108)] ?_
  decide +kernel

theorem step356561 : Forces 13 101 14 [1,4,0,11,7,0,2,10,0,8,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step356562 : Forces 13 101 14 [1,4,13,11,7,0,2,10,0,8,6,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step445012 : Forces 13 101 17 [1,4,0,11,7,13,2,10,0,8,6,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445013 : Forces 13 101 17 [1,4,16,11,7,13,2,10,0,8,6,3] [] Required := by
  refine collision 0 4 4 8 32 ?_
  decide +kernel

theorem step445014 : Forces 13 101 17 [1,4,0,11,7,13,2,10,16,8,6,3] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step433682 : Forces 13 101 16 [1,4,0,11,7,13,2,10,0,8,6,3] [] Required := by
  refine splitGap ?_ step445012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445013⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445014⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407644 : Forces 13 101 15 [1,4,0,11,7,13,2,10,0,8,6,3] [] Required := by
  refine advance 5 7 ?_ step433682
  decide +kernel

theorem step356563 : Forces 13 101 14 [1,4,0,11,7,13,2,10,0,8,6,3] [] Required := by
  refine advance 9 11 ?_ step407644
  decide +kernel

theorem step356564 : Forces 13 101 14 [1,4,0,11,7,0,2,10,13,8,6,3] [] Required := by
  refine priced 84 [(3,p 0x4c9314418834518828c2),(6,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step266860 : Forces 13 101 13 [1,4,0,11,7,0,2,10,0,8,6,3] [] Required := by
  refine splitGap ?_ step356561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356562⟩, True.intro⟩, True.intro⟩, step356563⟩, True.intro⟩, True.intro⟩, step356564⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178878 : Forces 13 101 12 [1,4,0,11,7,0,2,10,0,8,6,3] [] Required := by
  refine advance 6 8 ?_ step266860
  decide +kernel

theorem step178879 : Forces 13 101 12 [1,4,0,0,7,11,2,10,0,8,6,3] [] Required := by
  refine priced 10 [(1,p 0x19252812938f24318818c2),(2,p 0x14948b1c318818c2)] ?_
  decide +kernel

theorem step178880 : Forces 13 101 12 [1,4,0,0,7,0,2,10,11,8,6,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step111466 : Forces 13 101 11 [1,4,0,0,7,0,2,10,0,8,6,3] [] Required := by
  refine splitGap ?_ step178876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178877⟩, step178878⟩, True.intro⟩, step178879⟩, True.intro⟩, True.intro⟩, step178880⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178881 : Forces 13 101 12 [1,4,0,0,7,0,2,0,10,8,6,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step178882 : Forces 13 101 12 [1,4,11,0,7,0,2,0,10,8,6,3] [] Required := by
  refine priced 4 [(1,p 0x1325071e398a2c420c2104)] ?_
  decide +kernel

theorem step178883 : Forces 13 101 12 [1,4,0,11,7,0,2,0,10,8,6,3] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step178884 : Forces 13 101 12 [1,4,0,0,7,11,2,0,10,8,6,3] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step178885 : Forces 13 101 12 [1,4,0,0,7,0,2,11,10,8,6,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step111467 : Forces 13 101 11 [1,4,0,0,7,0,2,0,10,8,6,3] [] Required := by
  refine splitGap ?_ step178881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178882⟩, step178883⟩, True.intro⟩, step178884⟩, True.intro⟩, step178885⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59046 : Forces 13 101 10 [1,4,0,0,7,0,2,0,0,8,6,3] [] Required := by
  refine splitGap ?_ step111462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111463⟩, step111464⟩, True.intro⟩, step111465⟩, True.intro⟩, step111466⟩, step111467⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27301 : Forces 13 101 9 [1,4,0,0,7,0,2,0,0,8,6,3] [] Required := by
  refine advance 10 12 ?_ step59046
  decide +kernel

theorem step12451 : Forces 13 101 8 [1,4,0,0,0,7,2,0,0,0,6,3] [] Required := by
  refine collision 5 7 10 12 9 ?_
  decide +kernel

theorem step12452 : Forces 13 101 8 [1,4,0,0,0,0,2,7,0,0,6,3] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

end Pure13L101
