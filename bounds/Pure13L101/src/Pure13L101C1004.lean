import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step72593 : Forces 13 101 10 [1,3,0,0,8,0,6,0,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step131872 : Forces 13 101 11 [1,3,9,0,8,0,6,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step131873 : Forces 13 101 11 [1,3,9,10,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x19653250722398a),(1,p 0x19553250722398a)] ?_
  decide +kernel

theorem step131874 : Forces 13 101 11 [1,3,9,0,8,10,6,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x154c84202108)] ?_
  decide +kernel

theorem step131875 : Forces 13 101 11 [1,3,9,0,8,0,6,10,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step207563 : Forces 13 101 12 [1,3,9,0,8,0,6,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step207564 : Forces 13 101 12 [1,3,9,11,8,0,6,0,10,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step417028 : Forces 13 101 15 [1,3,9,0,8,11,6,0,10,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step437734 : Forces 13 101 16 [1,3,9,14,8,11,6,0,10,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step437735 : Forces 13 101 16 [1,3,9,14,8,11,6,15,10,0,5,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step437736 : Forces 13 101 16 [1,3,9,14,8,11,6,0,10,15,5,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step417029 : Forces 13 101 15 [1,3,9,14,8,11,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step437734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437735⟩, True.intro⟩, step437736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437737 : Forces 13 101 16 [1,3,9,0,8,11,6,14,10,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437738 : Forces 13 101 16 [1,3,9,15,8,11,6,14,10,0,5,2] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step437739 : Forces 13 101 16 [1,3,9,0,8,11,6,14,10,15,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step417030 : Forces 13 101 15 [1,3,9,0,8,11,6,14,10,0,5,2] [] Required := by
  refine splitGap ?_ step437737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437738⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417031 : Forces 13 101 15 [1,3,9,0,8,11,6,0,10,14,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step375151 : Forces 13 101 14 [1,3,9,0,8,11,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step417028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417029⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417030⟩, True.intro⟩, step417031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299426 : Forces 13 101 13 [1,3,9,0,8,11,6,0,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step375151
  decide +kernel

theorem step207565 : Forces 13 101 12 [1,3,9,0,8,11,6,0,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step299426
  decide +kernel

theorem step417032 : Forces 13 101 15 [1,3,9,0,8,0,6,11,10,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step417033 : Forces 13 101 15 [1,3,9,14,8,0,6,11,10,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step437740 : Forces 13 101 16 [1,3,9,0,8,14,6,11,10,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437741 : Forces 13 101 16 [1,3,9,15,8,14,6,11,10,0,5,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step437742 : Forces 13 101 16 [1,3,9,0,8,14,6,11,10,15,5,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step417034 : Forces 13 101 15 [1,3,9,0,8,14,6,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step437740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437741⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417035 : Forces 13 101 15 [1,3,9,0,8,0,6,11,10,14,5,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step375152 : Forces 13 101 14 [1,3,9,0,8,0,6,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step417032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417033⟩, True.intro⟩, step417034⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299427 : Forces 13 101 13 [1,3,9,0,8,0,6,11,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step375152
  decide +kernel

theorem step207566 : Forces 13 101 12 [1,3,9,0,8,0,6,11,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step299427
  decide +kernel

theorem step207567 : Forces 13 101 12 [1,3,9,0,8,0,6,0,10,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x1084063182108)] ?_
  decide +kernel

theorem step131876 : Forces 13 101 11 [1,3,9,0,8,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step207563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step207564⟩, True.intro⟩, step207565⟩, True.intro⟩, step207566⟩, True.intro⟩, step207567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131877 : Forces 13 101 11 [1,3,9,0,8,0,6,0,0,10,5,2] [] Required := by
  refine priced 10000 [(1333,p 0xca6420e3c731458841842082102),(667,p 0x9a2420e3c63142108),(2000,p 0x2689083863182108),(667,p 0x99084063182108)] ?_
  decide +kernel

theorem step72594 : Forces 13 101 10 [1,3,9,0,8,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step131872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131873⟩, True.intro⟩, step131874⟩, True.intro⟩, step131875⟩, step131876⟩, step131877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131878 : Forces 13 101 11 [1,3,0,9,8,0,6,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step131879 : Forces 13 101 11 [1,3,10,9,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x19653250722398a),(1,p 0x19553250722398a)] ?_
  decide +kernel

theorem step207568 : Forces 13 101 12 [1,3,0,9,8,10,6,0,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step207569 : Forces 13 101 12 [1,3,11,9,8,10,6,0,0,0,5,2] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step207570 : Forces 13 101 12 [1,3,0,9,8,10,6,11,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step299428 : Forces 13 101 13 [1,3,0,9,8,10,6,0,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step299429 : Forces 13 101 13 [1,3,12,9,8,10,6,0,11,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step299430 : Forces 13 101 13 [1,3,0,9,8,10,6,12,11,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step299431 : Forces 13 101 13 [1,3,0,9,8,10,6,0,11,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step207571 : Forces 13 101 12 [1,3,0,9,8,10,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step299428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299429⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299430⟩, True.intro⟩, step299431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207572 : Forces 13 101 12 [1,3,0,9,8,10,6,0,0,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step131880 : Forces 13 101 11 [1,3,0,9,8,10,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step207568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207569⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207570⟩, step207571⟩, step207572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207573 : Forces 13 101 12 [1,3,0,9,8,0,6,10,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step299432 : Forces 13 101 13 [1,3,11,9,8,0,6,10,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step299433 : Forces 13 101 13 [1,3,11,9,8,12,6,10,0,0,5,2] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step299434 : Forces 13 101 13 [1,3,11,9,8,0,6,10,12,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step299435 : Forces 13 101 13 [1,3,11,9,8,0,6,10,0,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step207574 : Forces 13 101 12 [1,3,11,9,8,0,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step299432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299433⟩, True.intro⟩, True.intro⟩, step299434⟩, step299435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207575 : Forces 13 101 12 [1,3,0,9,8,11,6,10,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step299436 : Forces 13 101 13 [1,3,0,9,8,0,6,10,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step299437 : Forces 13 101 13 [1,3,12,9,8,0,6,10,11,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step375153 : Forces 13 101 14 [1,3,0,9,8,12,6,10,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375154 : Forces 13 101 14 [1,3,13,9,8,12,6,10,11,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step375155 : Forces 13 101 14 [1,3,0,9,8,12,6,10,11,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step299438 : Forces 13 101 13 [1,3,0,9,8,12,6,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step375153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375154⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299439 : Forces 13 101 13 [1,3,0,9,8,0,6,10,11,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step207576 : Forces 13 101 12 [1,3,0,9,8,0,6,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step299436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299437⟩, True.intro⟩, True.intro⟩, step299438⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207577 : Forces 13 101 12 [1,3,0,9,8,0,6,10,0,11,5,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step131881 : Forces 13 101 11 [1,3,0,9,8,0,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step207573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207574⟩, True.intro⟩, True.intro⟩, step207575⟩, True.intro⟩, True.intro⟩, step207576⟩, step207577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207578 : Forces 13 101 12 [1,3,0,9,8,0,6,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step207579 : Forces 13 101 12 [1,3,11,9,8,0,6,0,10,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step207580 : Forces 13 101 12 [1,3,0,9,8,11,6,0,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step207581 : Forces 13 101 12 [1,3,0,9,8,0,6,11,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step299440 : Forces 13 101 13 [1,3,0,9,8,0,6,0,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step299441 : Forces 13 101 13 [1,3,12,9,8,0,6,0,10,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step299442 : Forces 13 101 13 [1,3,0,9,8,12,6,0,10,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step299443 : Forces 13 101 13 [1,3,0,9,8,0,6,12,10,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step207582 : Forces 13 101 12 [1,3,0,9,8,0,6,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step299440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299441⟩, True.intro⟩, True.intro⟩, step299442⟩, True.intro⟩, step299443⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131882 : Forces 13 101 11 [1,3,0,9,8,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step207578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207579⟩, True.intro⟩, True.intro⟩, step207580⟩, True.intro⟩, step207581⟩, True.intro⟩, step207582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131883 : Forces 13 101 11 [1,3,0,9,8,0,6,0,0,10,5,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step72595 : Forces 13 101 10 [1,3,0,9,8,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step131878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131879⟩, True.intro⟩, True.intro⟩, step131880⟩, True.intro⟩, step131881⟩, step131882⟩, step131883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131884 : Forces 13 101 11 [1,3,0,0,8,9,6,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step131885 : Forces 13 101 11 [1,3,10,0,8,9,6,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x154c84202108)] ?_
  decide +kernel

theorem step207583 : Forces 13 101 12 [1,3,0,10,8,9,6,0,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step207584 : Forces 13 101 12 [1,3,11,10,8,9,6,0,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step207585 : Forces 13 101 12 [1,3,0,10,8,9,6,11,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step299444 : Forces 13 101 13 [1,3,0,10,8,9,6,0,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step299445 : Forces 13 101 13 [1,3,12,10,8,9,6,0,11,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step299446 : Forces 13 101 13 [1,3,0,10,8,9,6,12,11,0,5,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step299447 : Forces 13 101 13 [1,3,0,10,8,9,6,0,11,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step207586 : Forces 13 101 12 [1,3,0,10,8,9,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step299444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299445⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299446⟩, True.intro⟩, step299447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207587 : Forces 13 101 12 [1,3,0,10,8,9,6,0,0,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step131886 : Forces 13 101 11 [1,3,0,10,8,9,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step207583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207584⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207585⟩, step207586⟩, step207587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207588 : Forces 13 101 12 [1,3,0,0,8,9,6,10,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step207589 : Forces 13 101 12 [1,3,11,0,8,9,6,10,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step299448 : Forces 13 101 13 [1,3,0,11,8,9,6,10,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step299449 : Forces 13 101 13 [1,3,12,11,8,9,6,10,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step299450 : Forces 13 101 13 [1,3,0,11,8,9,6,10,12,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step299451 : Forces 13 101 13 [1,3,0,11,8,9,6,10,0,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step207590 : Forces 13 101 12 [1,3,0,11,8,9,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step299448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299449⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299450⟩, step299451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299452 : Forces 13 101 13 [1,3,0,0,8,9,6,10,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step299453 : Forces 13 101 13 [1,3,12,0,8,9,6,10,11,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step375156 : Forces 13 101 14 [1,3,0,12,8,9,6,10,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375157 : Forces 13 101 14 [1,3,13,12,8,9,6,10,11,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step375158 : Forces 13 101 14 [1,3,0,12,8,9,6,10,11,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step299454 : Forces 13 101 13 [1,3,0,12,8,9,6,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step375156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375157⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299455 : Forces 13 101 13 [1,3,0,0,8,9,6,10,11,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step207591 : Forces 13 101 12 [1,3,0,0,8,9,6,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step299452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299453⟩, step299454⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207592 : Forces 13 101 12 [1,3,0,0,8,9,6,10,0,11,5,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step131887 : Forces 13 101 11 [1,3,0,0,8,9,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step207588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207589⟩, step207590⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207591⟩, step207592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207593 : Forces 13 101 12 [1,3,0,0,8,9,6,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step207594 : Forces 13 101 12 [1,3,11,0,8,9,6,0,10,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step299456 : Forces 13 101 13 [1,3,0,11,8,9,6,0,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step299457 : Forces 13 101 13 [1,3,12,11,8,9,6,0,10,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step299458 : Forces 13 101 13 [1,3,0,11,8,9,6,12,10,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step299459 : Forces 13 101 13 [1,3,0,11,8,9,6,0,10,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step207595 : Forces 13 101 12 [1,3,0,11,8,9,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step299456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299457⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299458⟩, True.intro⟩, step299459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207596 : Forces 13 101 12 [1,3,0,0,8,9,6,11,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step299460 : Forces 13 101 13 [1,3,0,0,8,9,6,0,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step299461 : Forces 13 101 13 [1,3,12,0,8,9,6,0,10,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step375159 : Forces 13 101 14 [1,3,0,12,8,9,6,0,10,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step375160 : Forces 13 101 14 [1,3,13,12,8,9,6,0,10,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step375161 : Forces 13 101 14 [1,3,0,12,8,9,6,13,10,11,5,2] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step299462 : Forces 13 101 13 [1,3,0,12,8,9,6,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step375159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375160⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375161⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299463 : Forces 13 101 13 [1,3,0,0,8,9,6,12,10,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step207597 : Forces 13 101 12 [1,3,0,0,8,9,6,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step299460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299461⟩, step299462⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299463⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131888 : Forces 13 101 11 [1,3,0,0,8,9,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step207593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207594⟩, step207595⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207596⟩, True.intro⟩, step207597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131889 : Forces 13 101 11 [1,3,0,0,8,9,6,0,0,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step72596 : Forces 13 101 10 [1,3,0,0,8,9,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step131884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131885⟩, step131886⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131887⟩, step131888⟩, step131889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131890 : Forces 13 101 11 [1,3,0,0,8,0,6,9,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step207598 : Forces 13 101 12 [1,3,10,0,8,0,6,9,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step299464 : Forces 13 101 13 [1,3,10,11,8,0,6,9,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step299465 : Forces 13 101 13 [1,3,10,11,8,12,6,9,0,0,5,2] [] Required := by
  refine priced 10001 [(1667,p 0x195494a04a4e),(3333,p 0x2a4a52)] ?_
  decide +kernel

theorem step299466 : Forces 13 101 13 [1,3,10,11,8,0,6,9,12,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step299467 : Forces 13 101 13 [1,3,10,11,8,0,6,9,0,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step207599 : Forces 13 101 12 [1,3,10,11,8,0,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step299464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299465⟩, True.intro⟩, True.intro⟩, step299466⟩, step299467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207600 : Forces 13 101 12 [1,3,10,0,8,11,6,9,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step299468 : Forces 13 101 13 [1,3,10,0,8,0,6,9,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step299469 : Forces 13 101 13 [1,3,10,12,8,0,6,9,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step299470 : Forces 13 101 13 [1,3,10,0,8,12,6,9,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step299471 : Forces 13 101 13 [1,3,10,0,8,0,6,9,11,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x63182108)] ?_
  decide +kernel

theorem step207601 : Forces 13 101 12 [1,3,10,0,8,0,6,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step299468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step299469⟩, True.intro⟩, step299470⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207602 : Forces 13 101 12 [1,3,10,0,8,0,6,9,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step131891 : Forces 13 101 11 [1,3,10,0,8,0,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step207598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step207599⟩, True.intro⟩, step207600⟩, True.intro⟩, True.intro⟩, step207601⟩, step207602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207603 : Forces 13 101 12 [1,3,0,10,8,0,6,9,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step207604 : Forces 13 101 12 [1,3,11,10,8,0,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step299472 : Forces 13 101 13 [1,3,0,10,8,11,6,9,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step299473 : Forces 13 101 13 [1,3,12,10,8,11,6,9,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step375162 : Forces 13 101 14 [1,3,0,10,8,11,6,9,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375163 : Forces 13 101 14 [1,3,13,10,8,11,6,9,12,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step375164 : Forces 13 101 14 [1,3,0,10,8,11,6,9,12,13,5,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step299474 : Forces 13 101 13 [1,3,0,10,8,11,6,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step375162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375163⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299475 : Forces 13 101 13 [1,3,0,10,8,11,6,9,0,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step207605 : Forces 13 101 12 [1,3,0,10,8,11,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step299472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299473⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299474⟩, step299475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299476 : Forces 13 101 13 [1,3,0,10,8,0,6,9,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step299477 : Forces 13 101 13 [1,3,12,10,8,0,6,9,11,0,5,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step299478 : Forces 13 101 13 [1,3,0,10,8,12,6,9,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step375165 : Forces 13 101 14 [1,3,0,10,8,0,6,9,11,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step375166 : Forces 13 101 14 [1,3,13,10,8,0,6,9,11,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step375167 : Forces 13 101 14 [1,3,0,10,8,13,6,9,11,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step299479 : Forces 13 101 13 [1,3,0,10,8,0,6,9,11,12,5,2] [] Required := by
  refine splitGap ?_ step375165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375166⟩, True.intro⟩, True.intro⟩, step375167⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207606 : Forces 13 101 12 [1,3,0,10,8,0,6,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step299476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299477⟩, True.intro⟩, True.intro⟩, step299478⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207607 : Forces 13 101 12 [1,3,0,10,8,0,6,9,0,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step131892 : Forces 13 101 11 [1,3,0,10,8,0,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step207603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207604⟩, True.intro⟩, True.intro⟩, step207605⟩, True.intro⟩, True.intro⟩, step207606⟩, step207607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207608 : Forces 13 101 12 [1,3,0,0,8,10,6,9,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step207609 : Forces 13 101 12 [1,3,11,0,8,10,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step299480 : Forces 13 101 13 [1,3,0,11,8,10,6,9,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step299481 : Forces 13 101 13 [1,3,12,11,8,10,6,9,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step375168 : Forces 13 101 14 [1,3,0,11,8,10,6,9,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375169 : Forces 13 101 14 [1,3,13,11,8,10,6,9,12,0,5,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step375170 : Forces 13 101 14 [1,3,0,11,8,10,6,9,12,13,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step299482 : Forces 13 101 13 [1,3,0,11,8,10,6,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step375168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375169⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299483 : Forces 13 101 13 [1,3,0,11,8,10,6,9,0,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step207610 : Forces 13 101 12 [1,3,0,11,8,10,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step299480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299481⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299482⟩, step299483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299484 : Forces 13 101 13 [1,3,0,0,8,10,6,9,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step299485 : Forces 13 101 13 [1,3,12,0,8,10,6,9,11,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step299486 : Forces 13 101 13 [1,3,0,12,8,10,6,9,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step375171 : Forces 13 101 14 [1,3,0,0,8,10,6,9,11,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step375172 : Forces 13 101 14 [1,3,13,0,8,10,6,9,11,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step375173 : Forces 13 101 14 [1,3,0,13,8,10,6,9,11,12,5,2] [] Required := by
  refine collision 3 7 7 11 37 ?_
  decide +kernel

theorem step299487 : Forces 13 101 13 [1,3,0,0,8,10,6,9,11,12,5,2] [] Required := by
  refine splitGap ?_ step375171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375172⟩, step375173⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207611 : Forces 13 101 12 [1,3,0,0,8,10,6,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step299484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299485⟩, step299486⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207612 : Forces 13 101 12 [1,3,0,0,8,10,6,9,0,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step131893 : Forces 13 101 11 [1,3,0,0,8,10,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step207608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207609⟩, step207610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207611⟩, step207612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207613 : Forces 13 101 12 [1,3,0,0,8,0,6,9,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step207614 : Forces 13 101 12 [1,3,11,0,8,0,6,9,10,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step207615 : Forces 13 101 12 [1,3,0,11,8,0,6,9,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step207616 : Forces 13 101 12 [1,3,0,0,8,11,6,9,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step299488 : Forces 13 101 13 [1,3,0,0,8,0,6,9,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step299489 : Forces 13 101 13 [1,3,12,0,8,0,6,9,10,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step375174 : Forces 13 101 14 [1,3,0,12,8,0,6,9,10,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step375175 : Forces 13 101 14 [1,3,13,12,8,0,6,9,10,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step375176 : Forces 13 101 14 [1,3,0,12,8,13,6,9,10,11,5,2] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step299490 : Forces 13 101 13 [1,3,0,12,8,0,6,9,10,11,5,2] [] Required := by
  refine splitGap ?_ step375174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375175⟩, True.intro⟩, True.intro⟩, step375176⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299491 : Forces 13 101 13 [1,3,0,0,8,12,6,9,10,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step207617 : Forces 13 101 12 [1,3,0,0,8,0,6,9,10,11,5,2] [] Required := by
  refine splitGap ?_ step299488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299489⟩, step299490⟩, True.intro⟩, step299491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131894 : Forces 13 101 11 [1,3,0,0,8,0,6,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step207613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207614⟩, step207615⟩, True.intro⟩, step207616⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131895 : Forces 13 101 11 [1,3,0,0,8,0,6,9,0,10,5,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step72597 : Forces 13 101 10 [1,3,0,0,8,0,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step131890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131891⟩, step131892⟩, True.intro⟩, step131893⟩, True.intro⟩, True.intro⟩, step131894⟩, step131895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131896 : Forces 13 101 11 [1,3,0,0,8,0,6,0,9,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step207618 : Forces 13 101 12 [1,3,10,0,8,0,6,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step299492 : Forces 13 101 13 [1,3,10,11,8,0,6,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step299493 : Forces 13 101 13 [1,3,10,11,8,12,6,0,9,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c420c),(1666,p 0x4210)] ?_
  decide +kernel

theorem step299494 : Forces 13 101 13 [1,3,10,11,8,0,6,12,9,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step299495 : Forces 13 101 13 [1,3,10,11,8,0,6,0,9,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step207619 : Forces 13 101 12 [1,3,10,11,8,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step299492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299493⟩, True.intro⟩, step299494⟩, True.intro⟩, step299495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299496 : Forces 13 101 13 [1,3,10,0,8,11,6,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step299497 : Forces 13 101 13 [1,3,10,12,8,11,6,0,9,0,5,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step437743 : Forces 13 101 16 [1,3,10,0,8,11,6,12,9,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437744 : Forces 13 101 16 [1,3,10,15,8,11,6,12,9,0,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step437745 : Forces 13 101 16 [1,3,10,0,8,11,6,12,9,15,5,2] [] Required := by
  refine collision 5 8 8 11 29 ?_
  decide +kernel

theorem step417036 : Forces 13 101 15 [1,3,10,0,8,11,6,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step437743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437744⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375177 : Forces 13 101 14 [1,3,10,0,8,11,6,12,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step417036
  decide +kernel

theorem step299498 : Forces 13 101 13 [1,3,10,0,8,11,6,12,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step375177
  decide +kernel

theorem step299499 : Forces 13 101 13 [1,3,10,0,8,11,6,0,9,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step207620 : Forces 13 101 12 [1,3,10,0,8,11,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step299496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step299497⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299498⟩, True.intro⟩, step299499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299500 : Forces 13 101 13 [1,3,10,0,8,0,6,11,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step299501 : Forces 13 101 13 [1,3,10,12,8,0,6,11,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step299502 : Forces 13 101 13 [1,3,10,0,8,12,6,11,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step299503 : Forces 13 101 13 [1,3,10,0,8,0,6,11,9,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step207621 : Forces 13 101 12 [1,3,10,0,8,0,6,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step299500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step299501⟩, True.intro⟩, step299502⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299504 : Forces 13 101 13 [1,3,10,0,8,0,6,0,9,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step299505 : Forces 13 101 13 [1,3,10,12,8,0,6,0,9,11,5,2] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step299506 : Forces 13 101 13 [1,3,10,0,8,12,6,0,9,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step299507 : Forces 13 101 13 [1,3,10,0,8,0,6,12,9,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step207622 : Forces 13 101 12 [1,3,10,0,8,0,6,0,9,11,5,2] [] Required := by
  refine splitGap ?_ step299504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step299505⟩, True.intro⟩, step299506⟩, True.intro⟩, step299507⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131897 : Forces 13 101 11 [1,3,10,0,8,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step207618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step207619⟩, True.intro⟩, step207620⟩, True.intro⟩, step207621⟩, True.intro⟩, step207622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207623 : Forces 13 101 12 [1,3,0,10,8,0,6,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step299508 : Forces 13 101 13 [1,3,11,10,8,0,6,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step299509 : Forces 13 101 13 [1,3,11,10,8,12,6,0,9,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step299510 : Forces 13 101 13 [1,3,11,10,8,0,6,12,9,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step299511 : Forces 13 101 13 [1,3,11,10,8,0,6,0,9,12,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step207624 : Forces 13 101 12 [1,3,11,10,8,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step299508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299509⟩, True.intro⟩, step299510⟩, True.intro⟩, step299511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299512 : Forces 13 101 13 [1,3,0,10,8,11,6,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step299513 : Forces 13 101 13 [1,3,12,10,8,11,6,0,9,0,5,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step299514 : Forces 13 101 13 [1,3,0,10,8,11,6,12,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step299515 : Forces 13 101 13 [1,3,0,10,8,11,6,0,9,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step207625 : Forces 13 101 12 [1,3,0,10,8,11,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step299512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299513⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299514⟩, True.intro⟩, step299515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299516 : Forces 13 101 13 [1,3,0,10,8,0,6,11,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step299517 : Forces 13 101 13 [1,3,12,10,8,0,6,11,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step299518 : Forces 13 101 13 [1,3,0,10,8,12,6,11,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step299519 : Forces 13 101 13 [1,3,0,10,8,0,6,11,9,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step207626 : Forces 13 101 12 [1,3,0,10,8,0,6,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step299516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299517⟩, True.intro⟩, True.intro⟩, step299518⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207627 : Forces 13 101 12 [1,3,0,10,8,0,6,0,9,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step131898 : Forces 13 101 11 [1,3,0,10,8,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step207623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207624⟩, True.intro⟩, True.intro⟩, step207625⟩, True.intro⟩, step207626⟩, True.intro⟩, step207627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207628 : Forces 13 101 12 [1,3,0,0,8,10,6,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step299520 : Forces 13 101 13 [1,3,11,0,8,10,6,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step375178 : Forces 13 101 14 [1,3,11,12,8,10,6,0,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step449753 : Forces 13 101 18 [1,3,11,12,8,10,6,13,9,0,5,2] [17] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step449754 : Forces 13 101 18 [1,3,11,12,8,10,6,13,9,17,5,2] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step446251 : Forces 13 101 17 [1,3,11,12,8,10,6,13,9,0,5,2] [] Required := by
  refine splitGap ?_ step449753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437746 : Forces 13 101 16 [1,3,11,12,8,10,6,13,9,0,5,2] [] Required := by
  refine advance 5 7 ?_ step446251
  decide +kernel

theorem step417037 : Forces 13 101 15 [1,3,11,12,8,10,6,13,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step437746
  decide +kernel

theorem step375179 : Forces 13 101 14 [1,3,11,12,8,10,6,13,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step417037
  decide +kernel

theorem step375180 : Forces 13 101 14 [1,3,11,12,8,10,6,0,9,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step299521 : Forces 13 101 13 [1,3,11,12,8,10,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step375178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375179⟩, True.intro⟩, step375180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299522 : Forces 13 101 13 [1,3,11,0,8,10,6,12,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step375181 : Forces 13 101 14 [1,3,11,0,8,10,6,0,9,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step375182 : Forces 13 101 14 [1,3,11,13,8,10,6,0,9,12,5,2] [] Required := by
  refine collision 0 4 8 12 28 ?_
  decide +kernel

theorem step375183 : Forces 13 101 14 [1,3,11,0,8,10,6,13,9,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step299523 : Forces 13 101 13 [1,3,11,0,8,10,6,0,9,12,5,2] [] Required := by
  refine splitGap ?_ step375181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step375182⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375183⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207629 : Forces 13 101 12 [1,3,11,0,8,10,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step299520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step299521⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299522⟩, True.intro⟩, step299523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299524 : Forces 13 101 13 [1,3,0,11,8,10,6,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step299525 : Forces 13 101 13 [1,3,12,11,8,10,6,0,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step299526 : Forces 13 101 13 [1,3,0,11,8,10,6,12,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step299527 : Forces 13 101 13 [1,3,0,11,8,10,6,0,9,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step207630 : Forces 13 101 12 [1,3,0,11,8,10,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step299524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299525⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299526⟩, True.intro⟩, step299527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299528 : Forces 13 101 13 [1,3,0,0,8,10,6,11,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step299529 : Forces 13 101 13 [1,3,12,0,8,10,6,11,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step299530 : Forces 13 101 13 [1,3,0,12,8,10,6,11,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step299531 : Forces 13 101 13 [1,3,0,0,8,10,6,11,9,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step207631 : Forces 13 101 12 [1,3,0,0,8,10,6,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step299528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299529⟩, step299530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207632 : Forces 13 101 12 [1,3,0,0,8,10,6,0,9,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step131899 : Forces 13 101 11 [1,3,0,0,8,10,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step207628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207629⟩, step207630⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207631⟩, True.intro⟩, step207632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207633 : Forces 13 101 12 [1,3,0,0,8,0,6,10,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step299532 : Forces 13 101 13 [1,3,11,0,8,0,6,10,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step375184 : Forces 13 101 14 [1,3,11,12,8,0,6,10,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step375185 : Forces 13 101 14 [1,3,11,12,8,13,6,10,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step375186 : Forces 13 101 14 [1,3,11,12,8,0,6,10,9,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step299533 : Forces 13 101 13 [1,3,11,12,8,0,6,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step375184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375185⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375187 : Forces 13 101 14 [1,3,11,0,8,12,6,10,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step375188 : Forces 13 101 14 [1,3,11,13,8,12,6,10,9,0,5,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step375189 : Forces 13 101 14 [1,3,11,0,8,12,6,10,9,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step299534 : Forces 13 101 13 [1,3,11,0,8,12,6,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step375187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step375188⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299535 : Forces 13 101 13 [1,3,11,0,8,0,6,10,9,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step207634 : Forces 13 101 12 [1,3,11,0,8,0,6,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step299532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step299533⟩, True.intro⟩, step299534⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207635 : Forces 13 101 12 [1,3,0,11,8,0,6,10,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step207636 : Forces 13 101 12 [1,3,0,0,8,11,6,10,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step207637 : Forces 13 101 12 [1,3,0,0,8,0,6,10,9,11,5,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step131900 : Forces 13 101 11 [1,3,0,0,8,0,6,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step207633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207634⟩, step207635⟩, True.intro⟩, step207636⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207638 : Forces 13 101 12 [1,3,0,0,8,0,6,0,9,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step207639 : Forces 13 101 12 [1,3,11,0,8,0,6,0,9,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step207640 : Forces 13 101 12 [1,3,0,11,8,0,6,0,9,10,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step207641 : Forces 13 101 12 [1,3,0,0,8,11,6,0,9,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step207642 : Forces 13 101 12 [1,3,0,0,8,0,6,11,9,10,5,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step131901 : Forces 13 101 11 [1,3,0,0,8,0,6,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step207638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207639⟩, step207640⟩, True.intro⟩, step207641⟩, True.intro⟩, step207642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72598 : Forces 13 101 10 [1,3,0,0,8,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step131896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131897⟩, step131898⟩, True.intro⟩, step131899⟩, True.intro⟩, step131900⟩, True.intro⟩, step131901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131902 : Forces 13 101 11 [1,3,0,0,8,0,6,0,0,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step131903 : Forces 13 101 11 [1,3,10,0,8,0,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step207643 : Forces 13 101 12 [1,3,0,10,8,0,6,0,0,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step207644 : Forces 13 101 12 [1,3,11,10,8,0,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step299536 : Forces 13 101 13 [1,3,0,10,8,11,6,0,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step299537 : Forces 13 101 13 [1,3,12,10,8,11,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step299538 : Forces 13 101 13 [1,3,0,10,8,11,6,12,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step375190 : Forces 13 101 14 [1,3,0,10,8,11,6,0,12,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step375191 : Forces 13 101 14 [1,3,13,10,8,11,6,0,12,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step375192 : Forces 13 101 14 [1,3,0,10,8,11,6,13,12,9,5,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step299539 : Forces 13 101 13 [1,3,0,10,8,11,6,0,12,9,5,2] [] Required := by
  refine splitGap ?_ step375190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375191⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207645 : Forces 13 101 12 [1,3,0,10,8,11,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step299536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299537⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299538⟩, step299539⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299540 : Forces 13 101 13 [1,3,0,10,8,0,6,11,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step299541 : Forces 13 101 13 [1,3,12,10,8,0,6,11,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step299542 : Forces 13 101 13 [1,3,0,10,8,12,6,11,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step375193 : Forces 13 101 14 [1,3,0,10,8,0,6,11,12,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step375194 : Forces 13 101 14 [1,3,13,10,8,0,6,11,12,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step375195 : Forces 13 101 14 [1,3,0,10,8,13,6,11,12,9,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step299543 : Forces 13 101 13 [1,3,0,10,8,0,6,11,12,9,5,2] [] Required := by
  refine splitGap ?_ step375193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375194⟩, True.intro⟩, True.intro⟩, step375195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207646 : Forces 13 101 12 [1,3,0,10,8,0,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step299540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299541⟩, True.intro⟩, True.intro⟩, step299542⟩, True.intro⟩, True.intro⟩, step299543⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299544 : Forces 13 101 13 [1,3,0,10,8,0,6,0,11,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step299545 : Forces 13 101 13 [1,3,12,10,8,0,6,0,11,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step299546 : Forces 13 101 13 [1,3,0,10,8,12,6,0,11,9,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step299547 : Forces 13 101 13 [1,3,0,10,8,0,6,12,11,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step207647 : Forces 13 101 12 [1,3,0,10,8,0,6,0,11,9,5,2] [] Required := by
  refine splitGap ?_ step299544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299545⟩, True.intro⟩, True.intro⟩, step299546⟩, True.intro⟩, step299547⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131904 : Forces 13 101 11 [1,3,0,10,8,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step207643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207644⟩, True.intro⟩, True.intro⟩, step207645⟩, True.intro⟩, step207646⟩, step207647⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131905 : Forces 13 101 11 [1,3,0,0,8,10,6,0,0,9,5,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step131906 : Forces 13 101 11 [1,3,0,0,8,0,6,10,0,9,5,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step207648 : Forces 13 101 12 [1,3,0,0,8,0,6,0,10,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step207649 : Forces 13 101 12 [1,3,11,0,8,0,6,0,10,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step207650 : Forces 13 101 12 [1,3,0,11,8,0,6,0,10,9,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step207651 : Forces 13 101 12 [1,3,0,0,8,11,6,0,10,9,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step299548 : Forces 13 101 13 [1,3,0,0,8,0,6,11,10,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step299549 : Forces 13 101 13 [1,3,12,0,8,0,6,11,10,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step375196 : Forces 13 101 14 [1,3,0,12,8,0,6,11,10,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step375197 : Forces 13 101 14 [1,3,13,12,8,0,6,11,10,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step375198 : Forces 13 101 14 [1,3,0,12,8,13,6,11,10,9,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step299550 : Forces 13 101 13 [1,3,0,12,8,0,6,11,10,9,5,2] [] Required := by
  refine splitGap ?_ step375196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375197⟩, True.intro⟩, True.intro⟩, step375198⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299551 : Forces 13 101 13 [1,3,0,0,8,12,6,11,10,9,5,2] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step207652 : Forces 13 101 12 [1,3,0,0,8,0,6,11,10,9,5,2] [] Required := by
  refine splitGap ?_ step299548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299549⟩, step299550⟩, True.intro⟩, step299551⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131907 : Forces 13 101 11 [1,3,0,0,8,0,6,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step207648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207649⟩, step207650⟩, True.intro⟩, step207651⟩, True.intro⟩, step207652⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72599 : Forces 13 101 10 [1,3,0,0,8,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step131902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131903⟩, step131904⟩, True.intro⟩, step131905⟩, True.intro⟩, step131906⟩, step131907⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33659 : Forces 13 101 9 [1,3,0,0,8,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step72593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72594⟩, step72595⟩, True.intro⟩, step72596⟩, True.intro⟩, step72597⟩, step72598⟩, step72599⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
