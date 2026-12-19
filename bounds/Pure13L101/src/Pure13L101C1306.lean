import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7908 : Forces 13 101 7 [1,0,5,0,4,0,3,0,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965964941c990628f1483162882),(1,p 0x196594c941c88e628d1083122082),(1,p 0x6594d321071e318a14840e1882)] ?_
  decide +kernel

theorem step38187 : Forces 13 101 9 [1,6,5,0,4,0,3,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c831478a41852082902),(1,p 0xcb2ca64a0e44731468841842082102),(1,p 0xcb29a6420e3c63142908)] ?_
  decide +kernel

theorem step38188 : Forces 13 101 9 [1,6,5,8,4,0,3,0,0,0,0,2] [] Required := by
  refine collision 0 3 3 5 12 ?_
  decide +kernel

theorem step38189 : Forces 13 101 9 [1,6,5,0,4,8,3,0,0,0,0,2] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step38190 : Forces 13 101 9 [1,6,5,0,4,0,3,8,0,0,0,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step80091 : Forces 13 101 10 [1,6,5,0,4,0,3,0,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step80092 : Forces 13 101 10 [1,6,5,9,4,0,3,0,8,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step80093 : Forces 13 101 10 [1,6,5,0,4,9,3,0,8,0,0,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step80094 : Forces 13 101 10 [1,6,5,0,4,0,3,9,8,0,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step140711 : Forces 13 101 11 [1,6,5,0,4,0,3,0,8,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step140712 : Forces 13 101 11 [1,6,5,10,4,0,3,0,8,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step140713 : Forces 13 101 11 [1,6,5,0,4,10,3,0,8,9,0,2] [] Required := by
  refine collision 4 7 8 10 17 ?_
  decide +kernel

theorem step140714 : Forces 13 101 11 [1,6,5,0,4,0,3,10,8,9,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a862d244731458a41842082102),(1,p 0xc98b5111cc5162906)] ?_
  decide +kernel

theorem step140715 : Forces 13 101 11 [1,6,5,0,4,0,3,0,8,9,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step80095 : Forces 13 101 10 [1,6,5,0,4,0,3,0,8,9,0,2] [] Required := by
  refine splitGap ?_ step140711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step140712⟩, True.intro⟩, step140713⟩, True.intro⟩, step140714⟩, True.intro⟩, True.intro⟩, step140715⟩, True.intro⟩
  decide +kernel

theorem step80096 : Forces 13 101 10 [1,6,5,0,4,0,3,0,8,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step38191 : Forces 13 101 9 [1,6,5,0,4,0,3,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step80091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80092⟩, True.intro⟩, step80093⟩, True.intro⟩, step80094⟩, True.intro⟩, step80095⟩, step80096⟩, True.intro⟩
  decide +kernel

theorem step80097 : Forces 13 101 10 [1,6,5,0,4,0,3,0,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step80098 : Forces 13 101 10 [1,6,5,9,4,0,3,0,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step80099 : Forces 13 101 10 [1,6,5,0,4,9,3,0,0,8,0,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step80100 : Forces 13 101 10 [1,6,5,0,4,0,3,9,0,8,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step140716 : Forces 13 101 11 [1,6,5,0,4,0,3,0,9,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step140717 : Forces 13 101 11 [1,6,5,10,4,0,3,0,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step140718 : Forces 13 101 11 [1,6,5,0,4,10,3,0,9,8,0,2] [] Required := by
  refine collision 4 7 8 10 17 ?_
  decide +kernel

theorem step140719 : Forces 13 101 11 [1,6,5,0,4,0,3,10,9,8,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a862d244731458a41842082102),(1,p 0xc98b5111cc5162906)] ?_
  decide +kernel

theorem step140720 : Forces 13 101 11 [1,6,5,0,4,0,3,0,9,8,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step80101 : Forces 13 101 10 [1,6,5,0,4,0,3,0,9,8,0,2] [] Required := by
  refine splitGap ?_ step140716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step140717⟩, True.intro⟩, step140718⟩, True.intro⟩, step140719⟩, True.intro⟩, True.intro⟩, step140720⟩, True.intro⟩
  decide +kernel

theorem step80102 : Forces 13 101 10 [1,6,5,0,4,0,3,0,0,8,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step38192 : Forces 13 101 9 [1,6,5,0,4,0,3,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step80097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80098⟩, True.intro⟩, step80099⟩, True.intro⟩, step80100⟩, step80101⟩, True.intro⟩, step80102⟩, True.intro⟩
  decide +kernel

theorem step80103 : Forces 13 101 10 [1,6,5,0,4,0,3,0,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step80104 : Forces 13 101 10 [1,6,5,9,4,0,3,0,0,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step80105 : Forces 13 101 10 [1,6,5,0,4,9,3,0,0,0,8,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step80106 : Forces 13 101 10 [1,6,5,0,4,0,3,9,0,0,8,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step382801 : Forces 13 101 14 [1,6,5,0,4,0,3,0,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step382802 : Forces 13 101 14 [1,6,5,13,4,0,3,0,9,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step421432 : Forces 13 101 15 [1,6,5,0,4,13,3,0,9,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step421433 : Forces 13 101 15 [1,6,5,14,4,13,3,0,9,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step421434 : Forces 13 101 15 [1,6,5,0,4,13,3,14,9,0,8,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step439892 : Forces 13 101 16 [1,6,5,0,4,13,3,0,9,14,8,2] [15] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step439893 : Forces 13 101 16 [1,6,5,15,4,13,3,0,9,14,8,2] [] Required := by
  refine collision 2 5 9 12 24 ?_
  decide +kernel

theorem step439894 : Forces 13 101 16 [1,6,5,0,4,13,3,15,9,14,8,2] [] Required := by
  refine collision 7 9 9 12 24 ?_
  decide +kernel

theorem step421435 : Forces 13 101 15 [1,6,5,0,4,13,3,0,9,14,8,2] [] Required := by
  refine splitGap ?_ step439892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439893⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439894⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382803 : Forces 13 101 14 [1,6,5,0,4,13,3,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step421432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step421433⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421434⟩, True.intro⟩, step421435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421436 : Forces 13 101 15 [1,6,5,0,4,0,3,13,9,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step421437 : Forces 13 101 15 [1,6,5,14,4,0,3,13,9,0,8,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step439895 : Forces 13 101 16 [1,6,5,0,4,14,3,13,9,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step439896 : Forces 13 101 16 [1,6,5,15,4,14,3,13,9,0,8,2] [] Required := by
  refine collision 1 5 5 8 30 ?_
  decide +kernel

theorem step439897 : Forces 13 101 16 [1,6,5,0,4,14,3,13,9,15,8,2] [] Required := by
  refine collision 6 9 9 12 25 ?_
  decide +kernel

theorem step421438 : Forces 13 101 15 [1,6,5,0,4,14,3,13,9,0,8,2] [] Required := by
  refine splitGap ?_ step439895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439896⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421439 : Forces 13 101 15 [1,6,5,0,4,0,3,13,9,14,8,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step382804 : Forces 13 101 14 [1,6,5,0,4,0,3,13,9,0,8,2] [] Required := by
  refine splitGap ?_ step421436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step421437⟩, True.intro⟩, step421438⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421440 : Forces 13 101 15 [1,6,5,0,4,0,3,0,9,13,8,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step421441 : Forces 13 101 15 [1,6,5,14,4,0,3,0,9,13,8,2] [] Required := by
  refine collision 2 5 9 12 23 ?_
  decide +kernel

theorem step421442 : Forces 13 101 15 [1,6,5,0,4,14,3,0,9,13,8,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step421443 : Forces 13 101 15 [1,6,5,0,4,0,3,14,9,13,8,2] [] Required := by
  refine collision 7 9 9 12 23 ?_
  decide +kernel

theorem step382805 : Forces 13 101 14 [1,6,5,0,4,0,3,0,9,13,8,2] [] Required := by
  refine splitGap ?_ step421440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step421441⟩, True.intro⟩, step421442⟩, True.intro⟩, step421443⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311558 : Forces 13 101 13 [1,6,5,0,4,0,3,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step382801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step382802⟩, True.intro⟩, step382803⟩, True.intro⟩, step382804⟩, True.intro⟩, step382805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218420 : Forces 13 101 12 [1,6,5,0,4,0,3,0,9,0,8,2] [] Required := by
  refine advance 0 3 ?_ step311558
  decide +kernel

theorem step140721 : Forces 13 101 11 [1,6,5,0,4,0,3,0,9,0,8,2] [] Required := by
  refine advance 1 3 ?_ step218420
  decide +kernel

theorem step80107 : Forces 13 101 10 [1,6,5,0,4,0,3,0,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step140721
  decide +kernel

theorem step382806 : Forces 13 101 14 [1,6,5,0,4,0,3,0,0,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step382807 : Forces 13 101 14 [1,6,5,13,4,0,3,0,0,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step382808 : Forces 13 101 14 [1,6,5,0,4,13,3,0,0,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step421444 : Forces 13 101 15 [1,6,5,0,4,0,3,13,0,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step421445 : Forces 13 101 15 [1,6,5,14,4,0,3,13,0,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step421446 : Forces 13 101 15 [1,6,5,0,4,14,3,13,0,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step439898 : Forces 13 101 16 [1,6,5,0,4,0,3,13,14,9,8,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step439899 : Forces 13 101 16 [1,6,5,15,4,0,3,13,14,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step439900 : Forces 13 101 16 [1,6,5,0,4,15,3,13,14,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step421447 : Forces 13 101 15 [1,6,5,0,4,0,3,13,14,9,8,2] [] Required := by
  refine splitGap ?_ step439898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439899⟩, True.intro⟩, step439900⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382809 : Forces 13 101 14 [1,6,5,0,4,0,3,13,0,9,8,2] [] Required := by
  refine splitGap ?_ step421444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step421445⟩, True.intro⟩, step421446⟩, True.intro⟩, True.intro⟩, step421447⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421448 : Forces 13 101 15 [1,6,5,0,4,0,3,0,13,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step421449 : Forces 13 101 15 [1,6,5,14,4,0,3,0,13,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step421450 : Forces 13 101 15 [1,6,5,0,4,14,3,0,13,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step421451 : Forces 13 101 15 [1,6,5,0,4,0,3,14,13,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step382810 : Forces 13 101 14 [1,6,5,0,4,0,3,0,13,9,8,2] [] Required := by
  refine splitGap ?_ step421448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step421449⟩, True.intro⟩, step421450⟩, True.intro⟩, step421451⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311559 : Forces 13 101 13 [1,6,5,0,4,0,3,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step382806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step382807⟩, True.intro⟩, step382808⟩, True.intro⟩, step382809⟩, step382810⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218421 : Forces 13 101 12 [1,6,5,0,4,0,3,0,0,9,8,2] [] Required := by
  refine advance 0 3 ?_ step311559
  decide +kernel

theorem step140722 : Forces 13 101 11 [1,6,5,0,4,0,3,0,0,9,8,2] [] Required := by
  refine advance 1 3 ?_ step218421
  decide +kernel

theorem step80108 : Forces 13 101 10 [1,6,5,0,4,0,3,0,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step140722
  decide +kernel

theorem step38193 : Forces 13 101 9 [1,6,5,0,4,0,3,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step80103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80104⟩, True.intro⟩, step80105⟩, True.intro⟩, step80106⟩, step80107⟩, step80108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17121 : Forces 13 101 8 [1,6,5,0,4,0,3,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step38187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38188⟩, True.intro⟩, step38189⟩, True.intro⟩, step38190⟩, step38191⟩, step38192⟩, step38193⟩, True.intro⟩
  decide +kernel

theorem step7909 : Forces 13 101 7 [1,6,5,0,4,0,3,0,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step17121
  decide +kernel

theorem step7910 : Forces 13 101 7 [1,0,5,6,4,0,3,0,0,0,0,2] [] Required := by
  refine priced 10000 [(224,p 0x659659310726418a20c4162882),(289,p 0x659655250722418a20c4162882),(833,p 0x659653250722398a18c4122082),(64,p 0xcb29a2420e1cc6122082),(32,p 0x19314a22420e18c60a1082),(96,p 0x18b59121070a1082),(129,p 0x316b0a1082)] ?_
  decide +kernel

theorem step7911 : Forces 13 101 7 [1,0,5,0,4,6,3,0,0,0,0,2] [] Required := by
  refine priced 10004 [(667,p 0xcb2cb2520e290612828f1c831a3082),(166,p 0x32caa890838b10830e1882),(167,p 0xcb2aa2420e10840e1882),(167,p 0x65955121070e1882),(166,p 0x1965321080e1882),(167,p 0x1955321080e1882)] ?_
  decide +kernel

theorem step17122 : Forces 13 101 8 [1,0,5,0,4,0,3,6,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f1483162882),(1,p 0xcb2c92940949c88e628d1083122082),(1,p 0x1965325281e318a14840e1882)] ?_
  decide +kernel

theorem step17123 : Forces 13 101 8 [1,7,5,0,4,0,3,6,0,0,0,2] [] Required := by
  refine priced 10000 [(714,p 0x65964a4a0524e44831468a41852082902),(357,p 0x65954a4a04a4e44831458a41852082902),(179,p 0x19655252812939120c5162906),(1786,p 0x195494a4318c)] ?_
  decide +kernel

theorem step17124 : Forces 13 101 8 [1,0,5,7,4,0,3,6,0,0,0,2] [] Required := by
  refine priced 10000 [(411,p 0x65964c4a0524e4c8314318818c3162882),(222,p 0x65964c4a04a4e4c8314318818c3162882),(126,p 0x32cb25a50252722418a18c4162882),(159,p 0x19657292812939120c5162882),(601,p 0xcb2992941118c50e1882),(32,p 0x32ca64a5018c60e1882),(31,p 0xcaa4a5218c60e1882),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step17125 : Forces 13 101 8 [1,0,5,0,4,7,3,6,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x19659252812938b1483122082),(1,p 0x19655252812938b14830e1882)] ?_
  decide +kernel

theorem step17126 : Forces 13 101 8 [1,0,5,0,4,0,3,6,7,0,0,2] [] Required := by
  refine priced 5001 [(37,p 0x659314918a40c51cc94629320831e3882),(257,p 0x659314918a40c51c992628f1883162882),(147,p 0x32c98a48c520990628f1483162882)] ?_
  decide +kernel

theorem step38194 : Forces 13 101 9 [1,0,5,0,4,0,3,6,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step38195 : Forces 13 101 9 [1,8,5,0,4,0,3,6,0,7,0,2] [] Required := by
  refine collision 0 2 6 8 9 ?_
  decide +kernel

theorem step38196 : Forces 13 101 9 [1,0,5,8,4,0,3,6,0,7,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step38197 : Forces 13 101 9 [1,0,5,0,4,8,3,6,0,7,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step38198 : Forces 13 101 9 [1,0,5,0,4,0,3,6,8,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step38199 : Forces 13 101 9 [1,0,5,0,4,0,3,6,0,7,8,2] [] Required := by
  refine priced 9998 [(588,p 0xc98940c49c99062911c83162882),(588,p 0xa92940949c88e628b14830e1882),(1471,p 0xa1082)] ?_
  decide +kernel

theorem step17127 : Forces 13 101 8 [1,0,5,0,4,0,3,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step38194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38195⟩, True.intro⟩, step38196⟩, True.intro⟩, step38197⟩, True.intro⟩, True.intro⟩, step38198⟩, True.intro⟩, step38199⟩, True.intro⟩
  decide +kernel

theorem step17128 : Forces 13 101 8 [1,0,5,0,4,0,3,6,0,0,7,2] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step7912 : Forces 13 101 7 [1,0,5,0,4,0,3,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step17122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17123⟩, True.intro⟩, step17124⟩, True.intro⟩, step17125⟩, True.intro⟩, True.intro⟩, step17126⟩, step17127⟩, step17128⟩, True.intro⟩
  decide +kernel

theorem step17129 : Forces 13 101 8 [1,0,5,0,4,0,3,0,6,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f1483162882),(1,p 0xcb262924c941c88e628d1083122082),(1,p 0xc98a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step80109 : Forces 13 101 10 [1,7,5,0,4,0,3,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step80110 : Forces 13 101 10 [1,7,5,9,4,0,3,0,6,0,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step80111 : Forces 13 101 10 [1,7,5,0,4,9,3,0,6,0,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step80112 : Forces 13 101 10 [1,7,5,0,4,0,3,9,6,0,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step140723 : Forces 13 101 11 [1,7,5,0,4,0,3,0,6,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step140724 : Forces 13 101 11 [1,7,5,10,4,0,3,0,6,9,0,2] [] Required := by
  refine collision 2 4 8 10 15 ?_
  decide +kernel

theorem step140725 : Forces 13 101 11 [1,7,5,0,4,10,3,0,6,9,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step140726 : Forces 13 101 11 [1,7,5,0,4,0,3,10,6,9,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step140727 : Forces 13 101 11 [1,7,5,0,4,0,3,0,6,9,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step80113 : Forces 13 101 10 [1,7,5,0,4,0,3,0,6,9,0,2] [] Required := by
  refine splitGap ?_ step140723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step140724⟩, True.intro⟩, step140725⟩, True.intro⟩, step140726⟩, True.intro⟩, True.intro⟩, step140727⟩, True.intro⟩
  decide +kernel

theorem step140728 : Forces 13 101 11 [1,7,5,0,4,0,3,0,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step140729 : Forces 13 101 11 [1,7,5,10,4,0,3,0,6,0,9,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step140730 : Forces 13 101 11 [1,7,5,0,4,10,3,0,6,0,9,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step140731 : Forces 13 101 11 [1,7,5,0,4,0,3,10,6,0,9,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step140732 : Forces 13 101 11 [1,7,5,0,4,0,3,0,6,10,9,2] [] Required := by
  refine priced 4 [(1,p 0x992838f1cc5162906)] ?_
  decide +kernel

theorem step80114 : Forces 13 101 10 [1,7,5,0,4,0,3,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step140728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step140729⟩, True.intro⟩, step140730⟩, True.intro⟩, step140731⟩, True.intro⟩, step140732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38200 : Forces 13 101 9 [1,7,5,0,4,0,3,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step80109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80110⟩, True.intro⟩, step80111⟩, True.intro⟩, step80112⟩, True.intro⟩, step80113⟩, step80114⟩, True.intro⟩
  decide +kernel

theorem step17130 : Forces 13 101 8 [1,7,5,0,4,0,3,0,6,0,0,2] [] Required := by
  refine advance 0 2 ?_ step38200
  decide +kernel

theorem step17131 : Forces 13 101 8 [1,0,5,7,4,0,3,0,6,0,0,2] [] Required := by
  refine priced 10000 [(667,p 0x32c98a499250726418a1cc4162882),(666,p 0x32c98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step17132 : Forces 13 101 8 [1,0,5,0,4,7,3,0,6,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x65931492e520e250612828f1c83162882),(1,p 0x32c98a493250710830b14830e1882),(1,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step17133 : Forces 13 101 8 [1,0,5,0,4,0,3,7,6,0,0,2] [] Required := by
  refine priced 5001 [(37,p 0x659314918a40c51cc94629320831e3882),(257,p 0x659314918a40c51c992628f1883162882),(147,p 0x32c98a48c520990628f1483162882)] ?_
  decide +kernel

theorem step17134 : Forces 13 101 8 [1,0,5,0,4,0,3,0,6,7,0,2] [] Required := by
  refine priced 10004 [(36,p 0x64c5a862d264c41ca94628f1c831e3882),(393,p 0x64c5a862d254a41c990628f1c83162882),(1178,p 0x64c5a862d254941c78e628b14830e1882),(107,p 0x18b58f18c50e1882)] ?_
  decide +kernel

theorem step38201 : Forces 13 101 9 [1,0,5,0,4,0,3,0,6,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step38202 : Forces 13 101 9 [1,8,5,0,4,0,3,0,6,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step38203 : Forces 13 101 9 [1,0,5,8,4,0,3,0,6,0,7,2] [] Required := by
  refine priced 10000 [(357,p 0x19314932620e4c931441881cc3162882),(143,p 0x19314932620e4c8314398818c3162882),(71,p 0xc98a495290722398a1cc4162882),(572,p 0xc98a49325071e398a1cc4122082)] ?_
  decide +kernel

theorem step38204 : Forces 13 101 9 [1,0,5,0,4,8,3,0,6,0,7,2] [] Required := by
  refine priced 10000 [(83,p 0x19314932620e29061482911c831e3882),(334,p 0x1931492a520e250612828f1c83162882),(916,p 0xc98a493250710830d14830e1882),(667,p 0x529421080e1882)] ?_
  decide +kernel

theorem step38205 : Forces 13 101 9 [1,0,5,0,4,0,3,8,6,0,7,2] [] Required := by
  refine priced 9997 [(625,p 0x19314918a40c51c99262911c83162882),(208,p 0x19314918a40c51c992628d1483162882),(1250,p 0xa1082)] ?_
  decide +kernel

theorem step38206 : Forces 13 101 9 [1,0,5,0,4,0,3,0,6,8,7,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step17135 : Forces 13 101 8 [1,0,5,0,4,0,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step38201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38202⟩, True.intro⟩, step38203⟩, True.intro⟩, step38204⟩, True.intro⟩, step38205⟩, True.intro⟩, step38206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7913 : Forces 13 101 7 [1,0,5,0,4,0,3,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step17129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17130⟩, True.intro⟩, step17131⟩, True.intro⟩, step17132⟩, True.intro⟩, step17133⟩, True.intro⟩, step17134⟩, step17135⟩, True.intro⟩
  decide +kernel

theorem step17136 : Forces 13 101 8 [1,0,5,0,4,0,3,0,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f1483162882),(1,p 0xc98b5194c941c88e628d1083122082),(1,p 0x3262d44d321071e318a14840e1882)] ?_
  decide +kernel

theorem step80115 : Forces 13 101 10 [1,7,5,0,4,0,3,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step80116 : Forces 13 101 10 [1,7,5,9,4,0,3,0,0,6,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step80117 : Forces 13 101 10 [1,7,5,0,4,9,3,0,0,6,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step80118 : Forces 13 101 10 [1,7,5,0,4,0,3,9,0,6,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step140733 : Forces 13 101 11 [1,7,5,0,4,0,3,0,9,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step140734 : Forces 13 101 11 [1,7,5,10,4,0,3,0,9,6,0,2] [] Required := by
  refine collision 2 4 8 10 15 ?_
  decide +kernel

theorem step140735 : Forces 13 101 11 [1,7,5,0,4,10,3,0,9,6,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step140736 : Forces 13 101 11 [1,7,5,0,4,0,3,10,9,6,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step140737 : Forces 13 101 11 [1,7,5,0,4,0,3,0,9,6,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step80119 : Forces 13 101 10 [1,7,5,0,4,0,3,0,9,6,0,2] [] Required := by
  refine splitGap ?_ step140733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step140734⟩, True.intro⟩, step140735⟩, True.intro⟩, step140736⟩, True.intro⟩, True.intro⟩, step140737⟩, True.intro⟩
  decide +kernel

theorem step140738 : Forces 13 101 11 [1,7,5,0,4,0,3,0,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step140739 : Forces 13 101 11 [1,7,5,10,4,0,3,0,0,6,9,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step140740 : Forces 13 101 11 [1,7,5,0,4,10,3,0,0,6,9,2] [] Required := by
  refine collision 4 7 9 12 17 ?_
  decide +kernel

theorem step140741 : Forces 13 101 11 [1,7,5,0,4,0,3,10,0,6,9,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step140742 : Forces 13 101 11 [1,7,5,0,4,0,3,0,10,6,9,2] [] Required := by
  refine priced 8 [(1,p 0x264a0e3c731458a41842082102),(2,p 0x89083873182108)] ?_
  decide +kernel

theorem step80120 : Forces 13 101 10 [1,7,5,0,4,0,3,0,0,6,9,2] [] Required := by
  refine splitGap ?_ step140738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step140739⟩, True.intro⟩, step140740⟩, True.intro⟩, step140741⟩, step140742⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38207 : Forces 13 101 9 [1,7,5,0,4,0,3,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step80115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80116⟩, True.intro⟩, step80117⟩, True.intro⟩, step80118⟩, step80119⟩, True.intro⟩, step80120⟩, True.intro⟩
  decide +kernel

theorem step17137 : Forces 13 101 8 [1,7,5,0,4,0,3,0,0,6,0,2] [] Required := by
  refine advance 0 2 ?_ step38207
  decide +kernel

theorem step17138 : Forces 13 101 8 [1,0,5,7,4,0,3,0,0,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb25a0e549314418820c31a3082),(104,p 0x64c5a8cb25a0e54931439881cc31a3082),(48,p 0x64c5a8cb25a0e54831439881cc31a3082),(19,p 0x64c5a8cb25a0e44831439881cc3162882),(200,p 0x64c5a8cb25a0e448314318818c3162882),(200,p 0x64c5a8cb2520e448314318818c3162882),(19,p 0x64c5a8cae520e448314318818c3162882),(19,p 0x3262d4657210722398a18c4162882),(57,p 0x19316a32b9083911cc5122082),(38,p 0x19316a32a9083911cc5122082),(19,p 0x19316a2aa90839118c5122082),(915,p 0x19316a2a890838f18c50e1882)] ?_
  decide +kernel

theorem step17139 : Forces 13 101 8 [1,0,5,0,4,7,3,0,0,6,0,2] [] Required := by
  refine priced 10006 [(417,p 0x64c5a8cb2620e310614828f1c831e3882),(833,p 0x19316a2a890838b14830e1882),(417,p 0x3262d455121070e1882)] ?_
  decide +kernel

theorem step38208 : Forces 13 101 9 [1,0,5,0,4,0,3,7,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step38209 : Forces 13 101 9 [1,8,5,0,4,0,3,7,0,6,0,2] [] Required := by
  refine priced 10000 [(625,p 0x3262d464a4a0524e44831468a41852082902),(313,p 0x3262d464a4a0524e44831458a41842082102),(624,p 0xc98b515252812939120c5162906),(1876,p 0x5ad6)] ?_
  decide +kernel

theorem step38210 : Forces 13 101 9 [1,0,5,8,4,0,3,7,0,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step38211 : Forces 13 101 9 [1,0,5,0,4,8,3,7,0,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step38212 : Forces 13 101 9 [1,0,5,0,4,0,3,7,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step38213 : Forces 13 101 9 [1,0,5,0,4,0,3,7,0,6,8,2] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step17140 : Forces 13 101 8 [1,0,5,0,4,0,3,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step38208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38209⟩, True.intro⟩, step38210⟩, True.intro⟩, step38211⟩, True.intro⟩, True.intro⟩, step38212⟩, True.intro⟩, step38213⟩, True.intro⟩
  decide +kernel

theorem step17141 : Forces 13 101 8 [1,0,5,0,4,0,3,0,7,6,0,2] [] Required := by
  refine priced 10004 [(36,p 0x64c5a862d264c41ca94628f1c831e3882),(393,p 0x64c5a862d254a41c990628f1c83162882),(1178,p 0x64c5a862d254941c78e628b14830e1882),(107,p 0x18b58f18c50e1882)] ?_
  decide +kernel

theorem step38214 : Forces 13 101 9 [1,0,5,0,4,0,3,0,0,6,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step38215 : Forces 13 101 9 [1,8,5,0,4,0,3,0,0,6,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step38216 : Forces 13 101 9 [1,0,5,8,4,0,3,0,0,6,7,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step38217 : Forces 13 101 9 [1,0,5,0,4,8,3,0,0,6,7,2] [] Required := by
  refine collision 4 7 9 12 15 ?_
  decide +kernel

theorem step140743 : Forces 13 101 11 [1,0,5,0,4,0,3,8,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step140744 : Forces 13 101 11 [1,10,5,0,4,0,3,8,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step140745 : Forces 13 101 11 [1,0,5,10,4,0,3,8,0,6,7,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step140746 : Forces 13 101 11 [1,0,5,0,4,10,3,8,0,6,7,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step140747 : Forces 13 101 11 [1,0,5,0,4,0,3,8,10,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step80121 : Forces 13 101 10 [1,0,5,0,4,0,3,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step140743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step140744⟩, True.intro⟩, step140745⟩, True.intro⟩, step140746⟩, True.intro⟩, True.intro⟩, step140747⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38218 : Forces 13 101 9 [1,0,5,0,4,0,3,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step80121
  decide +kernel

theorem step38219 : Forces 13 101 9 [1,0,5,0,4,0,3,0,8,6,7,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step17142 : Forces 13 101 8 [1,0,5,0,4,0,3,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step38214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38215⟩, True.intro⟩, step38216⟩, True.intro⟩, step38217⟩, True.intro⟩, step38218⟩, step38219⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7914 : Forces 13 101 7 [1,0,5,0,4,0,3,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step17136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17137⟩, True.intro⟩, step17138⟩, True.intro⟩, step17139⟩, True.intro⟩, step17140⟩, step17141⟩, True.intro⟩, step17142⟩, True.intro⟩
  decide +kernel

theorem step17143 : Forces 13 101 8 [1,0,5,0,4,0,3,0,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step17144 : Forces 13 101 8 [1,7,5,0,4,0,3,0,0,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step17145 : Forces 13 101 8 [1,0,5,7,4,0,3,0,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x32cb2520e44831439881cc3162882)] ?_
  decide +kernel

theorem step17146 : Forces 13 101 8 [1,0,5,0,4,7,3,0,0,0,6,2] [] Required := by
  refine priced 10000 [(147,p 0x32cb2620e29061282911c831e3882),(1029,p 0x32ca64a0e210610828f14830e1882),(148,p 0x329a6420e14840e1882),(441,p 0x329a2420e14840e1882),(147,p 0xaa6421010840a1082),(735,p 0x25290a1082)] ?_
  decide +kernel

theorem step80122 : Forces 13 101 10 [1,0,5,0,4,0,3,7,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step80123 : Forces 13 101 10 [1,9,5,0,4,0,3,7,0,0,6,2] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step80124 : Forces 13 101 10 [1,0,5,9,4,0,3,7,0,0,6,2] [] Required := by
  refine priced 10004 [(149,p 0x1964c4a0624e4c831441881cc3162882),(373,p 0x1964c4a0624e44831441881cc3162882),(150,p 0x195494a04a4e44831441881cc3162882),(671,p 0x655252812938f18c5122082),(150,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step80125 : Forces 13 101 10 [1,0,5,0,4,9,3,7,0,0,6,2] [] Required := by
  refine priced 10002 [(152,p 0x1964c4a0624e312614929320831e3882),(252,p 0x1964c4a0624e312612929120831a3082),(1263,p 0x32992940910830e1882),(303,p 0x4a5210840a1082)] ?_
  decide +kernel

theorem step80126 : Forces 13 101 10 [1,0,5,0,4,0,3,7,9,0,6,2] [] Required := by
  refine priced 9998 [(625,p 0x19314918a40c51c99262911c83162882),(208,p 0x19314918a40c51c992628d1483162882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step218422 : Forces 13 101 12 [1,0,5,0,4,0,3,7,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step218423 : Forces 13 101 12 [1,11,5,0,4,0,3,7,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step218424 : Forces 13 101 12 [1,0,5,11,4,0,3,7,0,9,6,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step218425 : Forces 13 101 12 [1,0,5,0,4,11,3,7,0,9,6,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step218426 : Forces 13 101 12 [1,0,5,0,4,0,3,7,11,9,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step140748 : Forces 13 101 11 [1,0,5,0,4,0,3,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step218422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step218423⟩, True.intro⟩, step218424⟩, True.intro⟩, step218425⟩, True.intro⟩, True.intro⟩, step218426⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80127 : Forces 13 101 10 [1,0,5,0,4,0,3,7,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step140748
  decide +kernel

theorem step38220 : Forces 13 101 9 [1,0,5,0,4,0,3,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step80122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80123⟩, True.intro⟩, step80124⟩, True.intro⟩, step80125⟩, True.intro⟩, True.intro⟩, step80126⟩, step80127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17147 : Forces 13 101 8 [1,0,5,0,4,0,3,7,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step38220
  decide +kernel

theorem step80128 : Forces 13 101 10 [1,0,5,0,4,0,3,0,7,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step218427 : Forces 13 101 12 [1,9,5,0,4,0,3,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step218428 : Forces 13 101 12 [1,9,5,11,4,0,3,0,7,0,6,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step218429 : Forces 13 101 12 [1,9,5,0,4,11,3,0,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step218430 : Forces 13 101 12 [1,9,5,0,4,0,3,11,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step218431 : Forces 13 101 12 [1,9,5,0,4,0,3,0,7,11,6,2] [] Required := by
  refine priced 4 [(1,p 0x992838f1cc5162906)] ?_
  decide +kernel

theorem step140749 : Forces 13 101 11 [1,9,5,0,4,0,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step218427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218428⟩, True.intro⟩, step218429⟩, True.intro⟩, step218430⟩, True.intro⟩, step218431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80129 : Forces 13 101 10 [1,9,5,0,4,0,3,0,7,0,6,2] [] Required := by
  refine advance 0 2 ?_ step140749
  decide +kernel

theorem step80130 : Forces 13 101 10 [1,0,5,9,4,0,3,0,7,0,6,2] [] Required := by
  refine priced 10003 [(227,p 0x19314932620e4c931439881cc3162882),(228,p 0x19314932620e4c831439881cc3162882),(227,p 0x193149264a0e4c831439881cc3162882),(341,p 0x64c524992838f1cc5162882),(227,p 0x64b524992838f1cc5162882)] ?_
  decide +kernel

theorem step140750 : Forces 13 101 11 [1,0,5,0,4,9,3,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step140751 : Forces 13 101 11 [1,10,5,0,4,9,3,0,7,0,6,2] [] Required := by
  refine collision 0 3 4 7 16 ?_
  decide +kernel

theorem step140752 : Forces 13 101 11 [1,0,5,10,4,9,3,0,7,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step140753 : Forces 13 101 11 [1,0,5,0,4,9,3,10,7,0,6,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step140754 : Forces 13 101 11 [1,0,5,0,4,9,3,0,7,10,6,2] [] Required := by
  refine collision 4 7 9 11 16 ?_
  decide +kernel

theorem step80131 : Forces 13 101 10 [1,0,5,0,4,9,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step140750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step140751⟩, True.intro⟩, step140752⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140753⟩, True.intro⟩, step140754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80132 : Forces 13 101 10 [1,0,5,0,4,0,3,9,7,0,6,2] [] Required := by
  refine priced 9998 [(625,p 0x19314918a40c51c99262911c83162882),(208,p 0x19314918a40c51c992628d1483162882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step80133 : Forces 13 101 10 [1,0,5,0,4,0,3,0,7,9,6,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step38221 : Forces 13 101 9 [1,0,5,0,4,0,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step80128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80129⟩, True.intro⟩, step80130⟩, True.intro⟩, step80131⟩, True.intro⟩, step80132⟩, True.intro⟩, step80133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17148 : Forces 13 101 8 [1,0,5,0,4,0,3,0,7,0,6,2] [] Required := by
  refine advance 10 12 ?_ step38221
  decide +kernel

theorem step80134 : Forces 13 101 10 [1,0,5,0,4,0,3,0,0,7,6,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step80135 : Forces 13 101 10 [1,9,5,0,4,0,3,0,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step80136 : Forces 13 101 10 [1,0,5,9,4,0,3,0,0,7,6,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step80137 : Forces 13 101 10 [1,0,5,0,4,9,3,0,0,7,6,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step140755 : Forces 13 101 11 [1,0,5,0,4,0,3,9,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step140756 : Forces 13 101 11 [1,10,5,0,4,0,3,9,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step140757 : Forces 13 101 11 [1,0,5,10,4,0,3,9,0,7,6,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step140758 : Forces 13 101 11 [1,0,5,0,4,10,3,9,0,7,6,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step140759 : Forces 13 101 11 [1,0,5,0,4,0,3,9,10,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step80138 : Forces 13 101 10 [1,0,5,0,4,0,3,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step140755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step140756⟩, True.intro⟩, step140757⟩, True.intro⟩, step140758⟩, True.intro⟩, True.intro⟩, step140759⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80139 : Forces 13 101 10 [1,0,5,0,4,0,3,0,9,7,6,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step38222 : Forces 13 101 9 [1,0,5,0,4,0,3,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step80134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80135⟩, True.intro⟩, step80136⟩, True.intro⟩, step80137⟩, True.intro⟩, step80138⟩, step80139⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17149 : Forces 13 101 8 [1,0,5,0,4,0,3,0,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step38222
  decide +kernel

theorem step7915 : Forces 13 101 7 [1,0,5,0,4,0,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step17143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17144⟩, True.intro⟩, step17145⟩, True.intro⟩, step17146⟩, True.intro⟩, step17147⟩, step17148⟩, step17149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3073 : Forces 13 101 6 [1,0,5,0,4,0,3,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step7908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7909⟩, True.intro⟩, step7910⟩, True.intro⟩, step7911⟩, True.intro⟩, step7912⟩, step7913⟩, step7914⟩, step7915⟩, True.intro⟩
  decide +kernel

theorem step3074 : Forces 13 101 6 [1,0,0,5,4,0,3,0,0,0,0,2] [] Required := by
  refine priced 10002 [(105,p 0x1965964b41c99062883106962882),(316,p 0x196595ca41c89062883106962882),(316,p 0x196595ca41c89062883105962882),(316,p 0x1965954941c89062873105962882),(52,p 0x1965544841c78e628731048a1082),(737,p 0x65525290a1082)] ?_
  decide +kernel

theorem step3075 : Forces 13 101 6 [1,0,0,0,4,5,3,0,0,0,0,2] [] Required := by
  refine priced 10008 [(455,p 0x1965964c41c5a0c29052279e3882),(606,p 0x6594d321071638e1882),(1060,p 0x65525291238a1082)] ?_
  decide +kernel

end Pure13L101
