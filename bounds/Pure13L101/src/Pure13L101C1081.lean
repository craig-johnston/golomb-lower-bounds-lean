import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step74442 : Forces 13 101 10 [1,4,0,3,0,0,7,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step74443 : Forces 13 101 10 [1,4,9,3,0,0,7,0,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xcb299283913c52902946),(1,p 0xcaa99283913c52902946)] ?_
  decide +kernel

theorem step134220 : Forces 13 101 11 [1,4,0,3,9,0,7,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step134221 : Forces 13 101 11 [1,4,10,3,9,0,7,0,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step210325 : Forces 13 101 12 [1,4,0,3,9,10,7,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step210326 : Forces 13 101 12 [1,4,11,3,9,10,7,0,0,0,6,2] [] Required := by
  refine collision 0 4 4 6 19 ?_
  decide +kernel

theorem step376735 : Forces 13 101 14 [1,4,0,3,9,10,7,11,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step376736 : Forces 13 101 14 [1,4,13,3,9,10,7,11,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step418027 : Forces 13 101 15 [1,4,0,3,9,10,7,11,13,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step418028 : Forces 13 101 15 [1,4,14,3,9,10,7,11,13,0,6,2] [] Required := by
  refine collision 0 5 6 9 31 ?_
  decide +kernel

theorem step418029 : Forces 13 101 15 [1,4,0,3,9,10,7,11,13,14,6,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step376737 : Forces 13 101 14 [1,4,0,3,9,10,7,11,13,0,6,2] [] Required := by
  refine splitGap ?_ step418027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418028⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376738 : Forces 13 101 14 [1,4,0,3,9,10,7,11,0,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step302740 : Forces 13 101 13 [1,4,0,3,9,10,7,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step376735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376737⟩, step376738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210327 : Forces 13 101 12 [1,4,0,3,9,10,7,11,0,0,6,2] [] Required := by
  refine advance 3 5 ?_ step302740
  decide +kernel

theorem step376739 : Forces 13 101 14 [1,4,0,3,9,10,7,0,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step376740 : Forces 13 101 14 [1,4,13,3,9,10,7,0,11,0,6,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step418030 : Forces 13 101 15 [1,4,0,3,9,10,7,13,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step418031 : Forces 13 101 15 [1,4,14,3,9,10,7,13,11,0,6,2] [] Required := by
  refine collision 0 5 6 9 31 ?_
  decide +kernel

theorem step418032 : Forces 13 101 15 [1,4,0,3,9,10,7,13,11,14,6,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step376741 : Forces 13 101 14 [1,4,0,3,9,10,7,13,11,0,6,2] [] Required := by
  refine splitGap ?_ step418030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376742 : Forces 13 101 14 [1,4,0,3,9,10,7,0,11,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step302741 : Forces 13 101 13 [1,4,0,3,9,10,7,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step376739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376740⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376741⟩, True.intro⟩, step376742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210328 : Forces 13 101 12 [1,4,0,3,9,10,7,0,11,0,6,2] [] Required := by
  refine advance 3 5 ?_ step302741
  decide +kernel

theorem step210329 : Forces 13 101 12 [1,4,0,3,9,10,7,0,0,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step134222 : Forces 13 101 11 [1,4,0,3,9,10,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step210325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step210327⟩, step210328⟩, step210329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210330 : Forces 13 101 12 [1,4,0,3,9,0,7,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step210331 : Forces 13 101 12 [1,4,11,3,9,0,7,10,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step376743 : Forces 13 101 14 [1,4,0,3,9,11,7,10,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step376744 : Forces 13 101 14 [1,4,13,3,9,11,7,10,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step376745 : Forces 13 101 14 [1,4,0,3,9,11,7,10,13,0,6,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step418033 : Forces 13 101 15 [1,4,0,3,9,11,7,10,0,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step418034 : Forces 13 101 15 [1,4,14,3,9,11,7,10,0,13,6,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step418035 : Forces 13 101 15 [1,4,0,3,9,11,7,10,14,13,6,2] [] Required := by
  refine collision 4 7 8 10 27 ?_
  decide +kernel

theorem step376746 : Forces 13 101 14 [1,4,0,3,9,11,7,10,0,13,6,2] [] Required := by
  refine splitGap ?_ step418033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418034⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418035⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302742 : Forces 13 101 13 [1,4,0,3,9,11,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step376743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376744⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376745⟩, step376746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210332 : Forces 13 101 12 [1,4,0,3,9,11,7,10,0,0,6,2] [] Required := by
  refine advance 3 5 ?_ step302742
  decide +kernel

theorem step376747 : Forces 13 101 14 [1,4,0,3,9,0,7,10,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step376748 : Forces 13 101 14 [1,4,13,3,9,0,7,10,11,0,6,2] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step418036 : Forces 13 101 15 [1,4,0,3,9,13,7,10,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step418037 : Forces 13 101 15 [1,4,14,3,9,13,7,10,11,0,6,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step418038 : Forces 13 101 15 [1,4,0,3,9,13,7,10,11,14,6,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step376749 : Forces 13 101 14 [1,4,0,3,9,13,7,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step418036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418037⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376750 : Forces 13 101 14 [1,4,0,3,9,0,7,10,11,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step302743 : Forces 13 101 13 [1,4,0,3,9,0,7,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step376747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376748⟩, True.intro⟩, True.intro⟩, step376749⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210333 : Forces 13 101 12 [1,4,0,3,9,0,7,10,11,0,6,2] [] Required := by
  refine advance 3 5 ?_ step302743
  decide +kernel

theorem step210334 : Forces 13 101 12 [1,4,0,3,9,0,7,10,0,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step134223 : Forces 13 101 11 [1,4,0,3,9,0,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step210330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210331⟩, True.intro⟩, True.intro⟩, step210332⟩, True.intro⟩, True.intro⟩, step210333⟩, step210334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210335 : Forces 13 101 12 [1,4,0,3,9,0,7,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step210336 : Forces 13 101 12 [1,4,11,3,9,0,7,0,10,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step376751 : Forces 13 101 14 [1,4,0,3,9,11,7,0,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step376752 : Forces 13 101 14 [1,4,13,3,9,11,7,0,10,0,6,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step376753 : Forces 13 101 14 [1,4,0,3,9,11,7,13,10,0,6,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step376754 : Forces 13 101 14 [1,4,0,3,9,11,7,0,10,13,6,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step302744 : Forces 13 101 13 [1,4,0,3,9,11,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step376751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376752⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376753⟩, True.intro⟩, step376754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210337 : Forces 13 101 12 [1,4,0,3,9,11,7,0,10,0,6,2] [] Required := by
  refine advance 3 5 ?_ step302744
  decide +kernel

theorem step376755 : Forces 13 101 14 [1,4,0,3,9,0,7,11,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step376756 : Forces 13 101 14 [1,4,13,3,9,0,7,11,10,0,6,2] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step418039 : Forces 13 101 15 [1,4,0,3,9,13,7,11,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step418040 : Forces 13 101 15 [1,4,14,3,9,13,7,11,10,0,6,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step418041 : Forces 13 101 15 [1,4,0,3,9,13,7,11,10,14,6,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step376757 : Forces 13 101 14 [1,4,0,3,9,13,7,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step418039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418040⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376758 : Forces 13 101 14 [1,4,0,3,9,0,7,11,10,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step302745 : Forces 13 101 13 [1,4,0,3,9,0,7,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step376755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376756⟩, True.intro⟩, True.intro⟩, step376757⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210338 : Forces 13 101 12 [1,4,0,3,9,0,7,11,10,0,6,2] [] Required := by
  refine advance 3 5 ?_ step302745
  decide +kernel

theorem step376759 : Forces 13 101 14 [1,4,0,3,9,0,7,0,10,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step376760 : Forces 13 101 14 [1,4,13,3,9,0,7,0,10,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step376761 : Forces 13 101 14 [1,4,0,3,9,13,7,0,10,11,6,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step418042 : Forces 13 101 15 [1,4,0,3,9,0,7,13,10,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step418043 : Forces 13 101 15 [1,4,14,3,9,0,7,13,10,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step418044 : Forces 13 101 15 [1,4,0,3,9,14,7,13,10,11,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step376762 : Forces 13 101 14 [1,4,0,3,9,0,7,13,10,11,6,2] [] Required := by
  refine splitGap ?_ step418042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418043⟩, True.intro⟩, True.intro⟩, step418044⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302746 : Forces 13 101 13 [1,4,0,3,9,0,7,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step376759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376760⟩, True.intro⟩, True.intro⟩, step376761⟩, True.intro⟩, step376762⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210339 : Forces 13 101 12 [1,4,0,3,9,0,7,0,10,11,6,2] [] Required := by
  refine advance 3 5 ?_ step302746
  decide +kernel

theorem step134224 : Forces 13 101 11 [1,4,0,3,9,0,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step210335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210336⟩, True.intro⟩, True.intro⟩, step210337⟩, True.intro⟩, step210338⟩, True.intro⟩, step210339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210340 : Forces 13 101 12 [1,4,0,3,9,0,7,0,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step210341 : Forces 13 101 12 [1,4,11,3,9,0,7,0,0,10,6,2] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step210342 : Forces 13 101 12 [1,4,0,3,9,11,7,0,0,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step210343 : Forces 13 101 12 [1,4,0,3,9,0,7,11,0,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step376763 : Forces 13 101 14 [1,4,0,3,9,0,7,0,11,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step376764 : Forces 13 101 14 [1,4,13,3,9,0,7,0,11,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step376765 : Forces 13 101 14 [1,4,0,3,9,13,7,0,11,10,6,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step418045 : Forces 13 101 15 [1,4,0,3,9,0,7,13,11,10,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step418046 : Forces 13 101 15 [1,4,14,3,9,0,7,13,11,10,6,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step418047 : Forces 13 101 15 [1,4,0,3,9,14,7,13,11,10,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step376766 : Forces 13 101 14 [1,4,0,3,9,0,7,13,11,10,6,2] [] Required := by
  refine splitGap ?_ step418045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418046⟩, True.intro⟩, True.intro⟩, step418047⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302747 : Forces 13 101 13 [1,4,0,3,9,0,7,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step376763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376764⟩, True.intro⟩, True.intro⟩, step376765⟩, True.intro⟩, step376766⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210344 : Forces 13 101 12 [1,4,0,3,9,0,7,0,11,10,6,2] [] Required := by
  refine advance 3 5 ?_ step302747
  decide +kernel

theorem step134225 : Forces 13 101 11 [1,4,0,3,9,0,7,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step210340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210341⟩, True.intro⟩, True.intro⟩, step210342⟩, True.intro⟩, step210343⟩, step210344⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74444 : Forces 13 101 10 [1,4,0,3,9,0,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step134220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134221⟩, True.intro⟩, True.intro⟩, step134222⟩, True.intro⟩, step134223⟩, step134224⟩, step134225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134226 : Forces 13 101 11 [1,4,0,3,0,9,7,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step134227 : Forces 13 101 11 [1,4,10,3,0,9,7,0,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x154c8420294a)] ?_
  decide +kernel

theorem step210345 : Forces 13 101 12 [1,4,0,3,10,9,7,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step210346 : Forces 13 101 12 [1,4,11,3,10,9,7,0,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step302748 : Forces 13 101 13 [1,4,0,3,10,9,7,11,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step302749 : Forces 13 101 13 [1,4,12,3,10,9,7,11,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step418048 : Forces 13 101 15 [1,4,0,3,10,9,7,11,12,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step418049 : Forces 13 101 15 [1,4,14,3,10,9,7,11,12,0,6,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step418050 : Forces 13 101 15 [1,4,0,3,10,9,7,11,12,14,6,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step376767 : Forces 13 101 14 [1,4,0,3,10,9,7,11,12,0,6,2] [] Required := by
  refine splitGap ?_ step418048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418049⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302750 : Forces 13 101 13 [1,4,0,3,10,9,7,11,12,0,6,2] [] Required := by
  refine advance 3 5 ?_ step376767
  decide +kernel

theorem step302751 : Forces 13 101 13 [1,4,0,3,10,9,7,11,0,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step210347 : Forces 13 101 12 [1,4,0,3,10,9,7,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step302748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302749⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302750⟩, step302751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302752 : Forces 13 101 13 [1,4,0,3,10,9,7,0,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step302753 : Forces 13 101 13 [1,4,12,3,10,9,7,0,11,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step302754 : Forces 13 101 13 [1,4,0,3,10,9,7,12,11,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step302755 : Forces 13 101 13 [1,4,0,3,10,9,7,0,11,12,6,2] [] Required := by
  refine collision 3 7 8 11 29 ?_
  decide +kernel

theorem step210348 : Forces 13 101 12 [1,4,0,3,10,9,7,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step302752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302753⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302754⟩, True.intro⟩, step302755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210349 : Forces 13 101 12 [1,4,0,3,10,9,7,0,0,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step134228 : Forces 13 101 11 [1,4,0,3,10,9,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step210345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210346⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step210347⟩, step210348⟩, step210349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210350 : Forces 13 101 12 [1,4,0,3,0,9,7,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step210351 : Forces 13 101 12 [1,4,11,3,0,9,7,10,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step302756 : Forces 13 101 13 [1,4,0,3,11,9,7,10,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step302757 : Forces 13 101 13 [1,4,12,3,11,9,7,10,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step376768 : Forces 13 101 14 [1,4,0,3,11,9,7,10,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step376769 : Forces 13 101 14 [1,4,13,3,11,9,7,10,12,0,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step438459 : Forces 13 101 16 [1,4,0,3,11,9,7,10,12,13,6,2] [15] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step438460 : Forces 13 101 16 [1,4,15,3,11,9,7,10,12,13,6,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step418051 : Forces 13 101 15 [1,4,0,3,11,9,7,10,12,13,6,2] [] Required := by
  refine splitGap ?_ step438459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438460⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376770 : Forces 13 101 14 [1,4,0,3,11,9,7,10,12,13,6,2] [] Required := by
  refine advance 3 5 ?_ step418051
  decide +kernel

theorem step302758 : Forces 13 101 13 [1,4,0,3,11,9,7,10,12,0,6,2] [] Required := by
  refine splitGap ?_ step376768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302759 : Forces 13 101 13 [1,4,0,3,11,9,7,10,0,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step210352 : Forces 13 101 12 [1,4,0,3,11,9,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step302756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302757⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302758⟩, step302759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302760 : Forces 13 101 13 [1,4,0,3,0,9,7,10,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302761 : Forces 13 101 13 [1,4,12,3,0,9,7,10,11,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step302762 : Forces 13 101 13 [1,4,0,3,12,9,7,10,11,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step376771 : Forces 13 101 14 [1,4,0,3,0,9,7,10,11,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step376772 : Forces 13 101 14 [1,4,13,3,0,9,7,10,11,12,6,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step376773 : Forces 13 101 14 [1,4,0,3,13,9,7,10,11,12,6,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step302763 : Forces 13 101 13 [1,4,0,3,0,9,7,10,11,12,6,2] [] Required := by
  refine splitGap ?_ step376771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376772⟩, True.intro⟩, step376773⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210353 : Forces 13 101 12 [1,4,0,3,0,9,7,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step302760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302761⟩, True.intro⟩, step302762⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210354 : Forces 13 101 12 [1,4,0,3,0,9,7,10,0,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step134229 : Forces 13 101 11 [1,4,0,3,0,9,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step210350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210351⟩, True.intro⟩, step210352⟩, True.intro⟩, True.intro⟩, True.intro⟩, step210353⟩, step210354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210355 : Forces 13 101 12 [1,4,0,3,0,9,7,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step210356 : Forces 13 101 12 [1,4,11,3,0,9,7,0,10,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step302764 : Forces 13 101 13 [1,4,0,3,11,9,7,0,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step302765 : Forces 13 101 13 [1,4,12,3,11,9,7,0,10,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step376774 : Forces 13 101 14 [1,4,0,3,11,9,7,12,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step376775 : Forces 13 101 14 [1,4,13,3,11,9,7,12,10,0,6,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step376776 : Forces 13 101 14 [1,4,0,3,11,9,7,12,10,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step302766 : Forces 13 101 13 [1,4,0,3,11,9,7,12,10,0,6,2] [] Required := by
  refine splitGap ?_ step376774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376775⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302767 : Forces 13 101 13 [1,4,0,3,11,9,7,0,10,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step210357 : Forces 13 101 12 [1,4,0,3,11,9,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step302764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302765⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302766⟩, True.intro⟩, step302767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302768 : Forces 13 101 13 [1,4,0,3,0,9,7,11,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302769 : Forces 13 101 13 [1,4,12,3,0,9,7,11,10,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step302770 : Forces 13 101 13 [1,4,0,3,12,9,7,11,10,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step302771 : Forces 13 101 13 [1,4,0,3,0,9,7,11,10,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step210358 : Forces 13 101 12 [1,4,0,3,0,9,7,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step302768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302769⟩, True.intro⟩, step302770⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302772 : Forces 13 101 13 [1,4,0,3,0,9,7,0,10,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step302773 : Forces 13 101 13 [1,4,12,3,0,9,7,0,10,11,6,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step302774 : Forces 13 101 13 [1,4,0,3,12,9,7,0,10,11,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step302775 : Forces 13 101 13 [1,4,0,3,0,9,7,12,10,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step210359 : Forces 13 101 12 [1,4,0,3,0,9,7,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step302772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302773⟩, True.intro⟩, step302774⟩, True.intro⟩, True.intro⟩, step302775⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134230 : Forces 13 101 11 [1,4,0,3,0,9,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step210355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210356⟩, True.intro⟩, step210357⟩, True.intro⟩, True.intro⟩, step210358⟩, True.intro⟩, step210359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134231 : Forces 13 101 11 [1,4,0,3,0,9,7,0,0,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step74445 : Forces 13 101 10 [1,4,0,3,0,9,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step134226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134227⟩, True.intro⟩, step134228⟩, True.intro⟩, True.intro⟩, step134229⟩, step134230⟩, step134231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134232 : Forces 13 101 11 [1,4,0,3,0,0,7,9,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step134233 : Forces 13 101 11 [1,4,10,3,0,0,7,9,0,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x32992940949c89a2948),(1,p 0x5494a4294a)] ?_
  decide +kernel

theorem step210360 : Forces 13 101 12 [1,4,0,3,10,0,7,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step210361 : Forces 13 101 12 [1,4,11,3,10,0,7,9,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step302776 : Forces 13 101 13 [1,4,0,3,10,11,7,9,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step302777 : Forces 13 101 13 [1,4,12,3,10,11,7,9,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step302778 : Forces 13 101 13 [1,4,0,3,10,11,7,9,12,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step302779 : Forces 13 101 13 [1,4,0,3,10,11,7,9,0,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step210362 : Forces 13 101 12 [1,4,0,3,10,11,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step302776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302777⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302778⟩, step302779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302780 : Forces 13 101 13 [1,4,0,3,10,0,7,9,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step302781 : Forces 13 101 13 [1,4,12,3,10,0,7,9,11,0,6,2] [] Required := by
  refine collision 0 4 7 9 20 ?_
  decide +kernel

theorem step418052 : Forces 13 101 15 [1,4,0,3,10,12,7,9,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step418053 : Forces 13 101 15 [1,4,14,3,10,12,7,9,11,0,6,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step418054 : Forces 13 101 15 [1,4,0,3,10,12,7,9,11,14,6,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step376777 : Forces 13 101 14 [1,4,0,3,10,12,7,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step418052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418053⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302782 : Forces 13 101 13 [1,4,0,3,10,12,7,9,11,0,6,2] [] Required := by
  refine advance 3 5 ?_ step376777
  decide +kernel

theorem step302783 : Forces 13 101 13 [1,4,0,3,10,0,7,9,11,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step210363 : Forces 13 101 12 [1,4,0,3,10,0,7,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step302780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302781⟩, True.intro⟩, True.intro⟩, step302782⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302784 : Forces 13 101 13 [1,4,0,3,10,0,7,9,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step302785 : Forces 13 101 13 [1,4,12,3,10,0,7,9,0,11,6,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step302786 : Forces 13 101 13 [1,4,0,3,10,12,7,9,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step418055 : Forces 13 101 15 [1,4,0,3,10,0,7,9,12,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step418056 : Forces 13 101 15 [1,4,14,3,10,0,7,9,12,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step418057 : Forces 13 101 15 [1,4,0,3,10,14,7,9,12,11,6,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step376778 : Forces 13 101 14 [1,4,0,3,10,0,7,9,12,11,6,2] [] Required := by
  refine splitGap ?_ step418055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418056⟩, True.intro⟩, True.intro⟩, step418057⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302787 : Forces 13 101 13 [1,4,0,3,10,0,7,9,12,11,6,2] [] Required := by
  refine advance 3 5 ?_ step376778
  decide +kernel

theorem step210364 : Forces 13 101 12 [1,4,0,3,10,0,7,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step302784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302785⟩, True.intro⟩, True.intro⟩, step302786⟩, True.intro⟩, True.intro⟩, step302787⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134234 : Forces 13 101 11 [1,4,0,3,10,0,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step210360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210361⟩, True.intro⟩, True.intro⟩, step210362⟩, True.intro⟩, True.intro⟩, step210363⟩, step210364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210365 : Forces 13 101 12 [1,4,0,3,0,10,7,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step210366 : Forces 13 101 12 [1,4,11,3,0,10,7,9,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step302788 : Forces 13 101 13 [1,4,0,3,11,10,7,9,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step302789 : Forces 13 101 13 [1,4,12,3,11,10,7,9,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step302790 : Forces 13 101 13 [1,4,0,3,11,10,7,9,12,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step376779 : Forces 13 101 14 [1,4,0,3,11,10,7,9,0,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step376780 : Forces 13 101 14 [1,4,13,3,11,10,7,9,0,12,6,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step376781 : Forces 13 101 14 [1,4,0,3,11,10,7,9,13,12,6,2] [] Required := by
  refine collision 3 7 8 11 31 ?_
  decide +kernel

theorem step302791 : Forces 13 101 13 [1,4,0,3,11,10,7,9,0,12,6,2] [] Required := by
  refine splitGap ?_ step376779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376781⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210367 : Forces 13 101 12 [1,4,0,3,11,10,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step302788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302790⟩, step302791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302792 : Forces 13 101 13 [1,4,0,3,0,10,7,9,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302793 : Forces 13 101 13 [1,4,12,3,0,10,7,9,11,0,6,2] [] Required := by
  refine collision 0 4 7 9 20 ?_
  decide +kernel

theorem step376782 : Forces 13 101 14 [1,4,0,3,12,10,7,9,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step376783 : Forces 13 101 14 [1,4,13,3,12,10,7,9,11,0,6,2] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step376784 : Forces 13 101 14 [1,4,0,3,12,10,7,9,11,13,6,2] [] Required := by
  refine collision 3 7 8 12 32 ?_
  decide +kernel

theorem step302794 : Forces 13 101 13 [1,4,0,3,12,10,7,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step376782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302795 : Forces 13 101 13 [1,4,0,3,0,10,7,9,11,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step210368 : Forces 13 101 12 [1,4,0,3,0,10,7,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step302792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302793⟩, True.intro⟩, step302794⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210369 : Forces 13 101 12 [1,4,0,3,0,10,7,9,0,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step134235 : Forces 13 101 11 [1,4,0,3,0,10,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step210365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210366⟩, True.intro⟩, step210367⟩, True.intro⟩, True.intro⟩, True.intro⟩, step210368⟩, step210369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210370 : Forces 13 101 12 [1,4,0,3,0,0,7,9,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step210371 : Forces 13 101 12 [1,4,11,3,0,0,7,9,10,0,6,2] [] Required := by
  refine collision 0 4 7 9 19 ?_
  decide +kernel

theorem step302796 : Forces 13 101 13 [1,4,0,3,11,0,7,9,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step302797 : Forces 13 101 13 [1,4,12,3,11,0,7,9,10,0,6,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step302798 : Forces 13 101 13 [1,4,0,3,11,12,7,9,10,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step376785 : Forces 13 101 14 [1,4,0,3,11,0,7,9,10,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step376786 : Forces 13 101 14 [1,4,13,3,11,0,7,9,10,12,6,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step376787 : Forces 13 101 14 [1,4,0,3,11,13,7,9,10,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step302799 : Forces 13 101 13 [1,4,0,3,11,0,7,9,10,12,6,2] [] Required := by
  refine splitGap ?_ step376785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376786⟩, True.intro⟩, True.intro⟩, step376787⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210372 : Forces 13 101 12 [1,4,0,3,11,0,7,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step302796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302797⟩, True.intro⟩, True.intro⟩, step302798⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302800 : Forces 13 101 13 [1,4,0,3,0,11,7,9,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302801 : Forces 13 101 13 [1,4,12,3,0,11,7,9,10,0,6,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step302802 : Forces 13 101 13 [1,4,0,3,12,11,7,9,10,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step302803 : Forces 13 101 13 [1,4,0,3,0,11,7,9,10,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step210373 : Forces 13 101 12 [1,4,0,3,0,11,7,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step302800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302801⟩, True.intro⟩, step302802⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210374 : Forces 13 101 12 [1,4,0,3,0,0,7,9,10,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step134236 : Forces 13 101 11 [1,4,0,3,0,0,7,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step210370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210371⟩, True.intro⟩, step210372⟩, step210373⟩, True.intro⟩, True.intro⟩, True.intro⟩, step210374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134237 : Forces 13 101 11 [1,4,0,3,0,0,7,9,0,10,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step74446 : Forces 13 101 10 [1,4,0,3,0,0,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step134232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134233⟩, True.intro⟩, step134234⟩, step134235⟩, True.intro⟩, True.intro⟩, step134236⟩, step134237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134238 : Forces 13 101 11 [1,4,0,3,0,0,7,0,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step134239 : Forces 13 101 11 [1,4,10,3,0,0,7,0,9,0,6,2] [] Required := by
  refine priced 33 [(2,p 0x193149264a0e44f18a40a51852882942),(5,p 0x3252924c941c79a2948),(1,p 0x52944c841c7962948)] ?_
  decide +kernel

theorem step210375 : Forces 13 101 12 [1,4,0,3,10,0,7,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step210376 : Forces 13 101 12 [1,4,11,3,10,0,7,0,9,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step302804 : Forces 13 101 13 [1,4,0,3,10,11,7,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step302805 : Forces 13 101 13 [1,4,12,3,10,11,7,0,9,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step302806 : Forces 13 101 13 [1,4,0,3,10,11,7,12,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step302807 : Forces 13 101 13 [1,4,0,3,10,11,7,0,9,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step210377 : Forces 13 101 12 [1,4,0,3,10,11,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step302804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302805⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302806⟩, True.intro⟩, step302807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302808 : Forces 13 101 13 [1,4,0,3,10,0,7,11,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step302809 : Forces 13 101 13 [1,4,12,3,10,0,7,11,9,0,6,2] [] Required := by
  refine collision 0 4 7 9 20 ?_
  decide +kernel

theorem step418058 : Forces 13 101 15 [1,4,0,3,10,12,7,11,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step418059 : Forces 13 101 15 [1,4,14,3,10,12,7,11,9,0,6,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step418060 : Forces 13 101 15 [1,4,0,3,10,12,7,11,9,14,6,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step376788 : Forces 13 101 14 [1,4,0,3,10,12,7,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step418058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418059⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302810 : Forces 13 101 13 [1,4,0,3,10,12,7,11,9,0,6,2] [] Required := by
  refine advance 3 5 ?_ step376788
  decide +kernel

theorem step302811 : Forces 13 101 13 [1,4,0,3,10,0,7,11,9,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step210378 : Forces 13 101 12 [1,4,0,3,10,0,7,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step302808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302809⟩, True.intro⟩, True.intro⟩, step302810⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302812 : Forces 13 101 13 [1,4,0,3,10,0,7,0,9,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step302813 : Forces 13 101 13 [1,4,12,3,10,0,7,0,9,11,6,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step302814 : Forces 13 101 13 [1,4,0,3,10,12,7,0,9,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step302815 : Forces 13 101 13 [1,4,0,3,10,0,7,12,9,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step210379 : Forces 13 101 12 [1,4,0,3,10,0,7,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step302812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302813⟩, True.intro⟩, True.intro⟩, step302814⟩, True.intro⟩, step302815⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134240 : Forces 13 101 11 [1,4,0,3,10,0,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step210375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210376⟩, True.intro⟩, True.intro⟩, step210377⟩, True.intro⟩, step210378⟩, True.intro⟩, step210379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210380 : Forces 13 101 12 [1,4,0,3,0,10,7,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step210381 : Forces 13 101 12 [1,4,11,3,0,10,7,0,9,0,6,2] [] Required := by
  refine priced 8 [(1,p 0x192949264a0e21061e3148),(1,p 0xc94a49321071a2948)] ?_
  decide +kernel

theorem step302816 : Forces 13 101 13 [1,4,0,3,11,10,7,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step302817 : Forces 13 101 13 [1,4,12,3,11,10,7,0,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step302818 : Forces 13 101 13 [1,4,0,3,11,10,7,12,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step302819 : Forces 13 101 13 [1,4,0,3,11,10,7,0,9,12,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step210382 : Forces 13 101 12 [1,4,0,3,11,10,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step302816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302817⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302818⟩, True.intro⟩, step302819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302820 : Forces 13 101 13 [1,4,0,3,0,10,7,11,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302821 : Forces 13 101 13 [1,4,12,3,0,10,7,11,9,0,6,2] [] Required := by
  refine collision 0 4 7 9 20 ?_
  decide +kernel

theorem step376789 : Forces 13 101 14 [1,4,0,3,12,10,7,11,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step376790 : Forces 13 101 14 [1,4,13,3,12,10,7,11,9,0,6,2] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step376791 : Forces 13 101 14 [1,4,0,3,12,10,7,11,9,13,6,2] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step302822 : Forces 13 101 13 [1,4,0,3,12,10,7,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step376789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376790⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302823 : Forces 13 101 13 [1,4,0,3,0,10,7,11,9,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step210383 : Forces 13 101 12 [1,4,0,3,0,10,7,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step302820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302821⟩, True.intro⟩, step302822⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210384 : Forces 13 101 12 [1,4,0,3,0,10,7,0,9,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step134241 : Forces 13 101 11 [1,4,0,3,0,10,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step210380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210381⟩, True.intro⟩, step210382⟩, True.intro⟩, True.intro⟩, step210383⟩, True.intro⟩, step210384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210385 : Forces 13 101 12 [1,4,0,3,0,0,7,10,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step210386 : Forces 13 101 12 [1,4,11,3,0,0,7,10,9,0,6,2] [] Required := by
  refine collision 0 4 7 9 19 ?_
  decide +kernel

theorem step302824 : Forces 13 101 13 [1,4,0,3,11,0,7,10,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step302825 : Forces 13 101 13 [1,4,12,3,11,0,7,10,9,0,6,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step302826 : Forces 13 101 13 [1,4,0,3,11,12,7,10,9,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step376792 : Forces 13 101 14 [1,4,0,3,11,0,7,10,9,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step376793 : Forces 13 101 14 [1,4,13,3,11,0,7,10,9,12,6,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step376794 : Forces 13 101 14 [1,4,0,3,11,13,7,10,9,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step302827 : Forces 13 101 13 [1,4,0,3,11,0,7,10,9,12,6,2] [] Required := by
  refine splitGap ?_ step376792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376793⟩, True.intro⟩, True.intro⟩, step376794⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210387 : Forces 13 101 12 [1,4,0,3,11,0,7,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step302824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302825⟩, True.intro⟩, True.intro⟩, step302826⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302828 : Forces 13 101 13 [1,4,0,3,0,11,7,10,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302829 : Forces 13 101 13 [1,4,12,3,0,11,7,10,9,0,6,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step302830 : Forces 13 101 13 [1,4,0,3,12,11,7,10,9,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step302831 : Forces 13 101 13 [1,4,0,3,0,11,7,10,9,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step210388 : Forces 13 101 12 [1,4,0,3,0,11,7,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step302828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302829⟩, True.intro⟩, step302830⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210389 : Forces 13 101 12 [1,4,0,3,0,0,7,10,9,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step134242 : Forces 13 101 11 [1,4,0,3,0,0,7,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step210385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210386⟩, True.intro⟩, step210387⟩, step210388⟩, True.intro⟩, True.intro⟩, True.intro⟩, step210389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210390 : Forces 13 101 12 [1,4,0,3,0,0,7,0,9,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step210391 : Forces 13 101 12 [1,4,11,3,0,0,7,0,9,10,6,2] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step302832 : Forces 13 101 13 [1,4,0,3,11,0,7,0,9,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step302833 : Forces 13 101 13 [1,4,12,3,11,0,7,0,9,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step302834 : Forces 13 101 13 [1,4,0,3,11,12,7,0,9,10,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step302835 : Forces 13 101 13 [1,4,0,3,11,0,7,12,9,10,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step210392 : Forces 13 101 12 [1,4,0,3,11,0,7,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step302832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302833⟩, True.intro⟩, True.intro⟩, step302834⟩, True.intro⟩, step302835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210393 : Forces 13 101 12 [1,4,0,3,0,11,7,0,9,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step210394 : Forces 13 101 12 [1,4,0,3,0,0,7,11,9,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step134243 : Forces 13 101 11 [1,4,0,3,0,0,7,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step210390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210391⟩, True.intro⟩, step210392⟩, step210393⟩, True.intro⟩, step210394⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74447 : Forces 13 101 10 [1,4,0,3,0,0,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step134238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134239⟩, True.intro⟩, step134240⟩, step134241⟩, True.intro⟩, step134242⟩, True.intro⟩, step134243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134244 : Forces 13 101 11 [1,4,0,3,0,0,7,0,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step134245 : Forces 13 101 11 [1,4,10,3,0,0,7,0,0,9,6,2] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step210395 : Forces 13 101 12 [1,4,0,3,10,0,7,0,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step210396 : Forces 13 101 12 [1,4,11,3,10,0,7,0,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step302836 : Forces 13 101 13 [1,4,0,3,10,11,7,0,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step302837 : Forces 13 101 13 [1,4,12,3,10,11,7,0,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step418061 : Forces 13 101 15 [1,4,0,3,10,11,7,12,0,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step418062 : Forces 13 101 15 [1,4,14,3,10,11,7,12,0,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step418063 : Forces 13 101 15 [1,4,0,3,10,11,7,12,14,9,6,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step376795 : Forces 13 101 14 [1,4,0,3,10,11,7,12,0,9,6,2] [] Required := by
  refine splitGap ?_ step418061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418062⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418063⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302838 : Forces 13 101 13 [1,4,0,3,10,11,7,12,0,9,6,2] [] Required := by
  refine advance 3 5 ?_ step376795
  decide +kernel

theorem step302839 : Forces 13 101 13 [1,4,0,3,10,11,7,0,12,9,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step210397 : Forces 13 101 12 [1,4,0,3,10,11,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step302836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302837⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302838⟩, step302839⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302840 : Forces 13 101 13 [1,4,0,3,10,0,7,11,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step302841 : Forces 13 101 13 [1,4,12,3,10,0,7,11,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step418064 : Forces 13 101 15 [1,4,0,3,10,12,7,11,0,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step418065 : Forces 13 101 15 [1,4,14,3,10,12,7,11,0,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step418066 : Forces 13 101 15 [1,4,0,3,10,12,7,11,14,9,6,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step376796 : Forces 13 101 14 [1,4,0,3,10,12,7,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step418064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418065⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418066⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302842 : Forces 13 101 13 [1,4,0,3,10,12,7,11,0,9,6,2] [] Required := by
  refine advance 3 5 ?_ step376796
  decide +kernel

theorem step418067 : Forces 13 101 15 [1,4,0,3,10,0,7,11,12,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step418068 : Forces 13 101 15 [1,4,14,3,10,0,7,11,12,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step418069 : Forces 13 101 15 [1,4,0,3,10,14,7,11,12,9,6,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step376797 : Forces 13 101 14 [1,4,0,3,10,0,7,11,12,9,6,2] [] Required := by
  refine splitGap ?_ step418067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418068⟩, True.intro⟩, True.intro⟩, step418069⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302843 : Forces 13 101 13 [1,4,0,3,10,0,7,11,12,9,6,2] [] Required := by
  refine advance 3 5 ?_ step376797
  decide +kernel

theorem step210398 : Forces 13 101 12 [1,4,0,3,10,0,7,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step302840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302841⟩, True.intro⟩, True.intro⟩, step302842⟩, True.intro⟩, True.intro⟩, step302843⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302844 : Forces 13 101 13 [1,4,0,3,10,0,7,0,11,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step302845 : Forces 13 101 13 [1,4,12,3,10,0,7,0,11,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step418070 : Forces 13 101 15 [1,4,0,3,10,12,7,0,11,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step418071 : Forces 13 101 15 [1,4,14,3,10,12,7,0,11,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step418072 : Forces 13 101 15 [1,4,0,3,10,12,7,14,11,9,6,2] [] Required := by
  refine collision 3 6 7 9 25 ?_
  decide +kernel

theorem step376798 : Forces 13 101 14 [1,4,0,3,10,12,7,0,11,9,6,2] [] Required := by
  refine splitGap ?_ step418070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302846 : Forces 13 101 13 [1,4,0,3,10,12,7,0,11,9,6,2] [] Required := by
  refine advance 3 5 ?_ step376798
  decide +kernel

theorem step418073 : Forces 13 101 15 [1,4,0,3,10,0,7,12,11,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step418074 : Forces 13 101 15 [1,4,14,3,10,0,7,12,11,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step446618 : Forces 13 101 17 [1,4,0,3,10,14,7,12,11,9,6,2] [16] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step446619 : Forces 13 101 17 [1,4,16,3,10,14,7,12,11,9,6,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step438461 : Forces 13 101 16 [1,4,0,3,10,14,7,12,11,9,6,2] [] Required := by
  refine splitGap ?_ step446618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446619⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418075 : Forces 13 101 15 [1,4,0,3,10,14,7,12,11,9,6,2] [] Required := by
  refine advance 9 11 ?_ step438461
  decide +kernel

theorem step376799 : Forces 13 101 14 [1,4,0,3,10,0,7,12,11,9,6,2] [] Required := by
  refine splitGap ?_ step418073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418074⟩, True.intro⟩, True.intro⟩, step418075⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302847 : Forces 13 101 13 [1,4,0,3,10,0,7,12,11,9,6,2] [] Required := by
  refine advance 3 5 ?_ step376799
  decide +kernel

theorem step210399 : Forces 13 101 12 [1,4,0,3,10,0,7,0,11,9,6,2] [] Required := by
  refine splitGap ?_ step302844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302845⟩, True.intro⟩, True.intro⟩, step302846⟩, True.intro⟩, step302847⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134246 : Forces 13 101 11 [1,4,0,3,10,0,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step210395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210396⟩, True.intro⟩, True.intro⟩, step210397⟩, True.intro⟩, step210398⟩, step210399⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134247 : Forces 13 101 11 [1,4,0,3,0,10,7,0,0,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step134248 : Forces 13 101 11 [1,4,0,3,0,0,7,10,0,9,6,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step210400 : Forces 13 101 12 [1,4,0,3,0,0,7,0,10,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step210401 : Forces 13 101 12 [1,4,11,3,0,0,7,0,10,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step302848 : Forces 13 101 13 [1,4,0,3,11,0,7,0,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step302849 : Forces 13 101 13 [1,4,12,3,11,0,7,0,10,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step302850 : Forces 13 101 13 [1,4,0,3,11,12,7,0,10,9,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step302851 : Forces 13 101 13 [1,4,0,3,11,0,7,12,10,9,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step210402 : Forces 13 101 12 [1,4,0,3,11,0,7,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step302848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302849⟩, True.intro⟩, True.intro⟩, step302850⟩, True.intro⟩, step302851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302852 : Forces 13 101 13 [1,4,0,3,0,11,7,0,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step302853 : Forces 13 101 13 [1,4,12,3,0,11,7,0,10,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step302854 : Forces 13 101 13 [1,4,0,3,12,11,7,0,10,9,6,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step302855 : Forces 13 101 13 [1,4,0,3,0,11,7,12,10,9,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step210403 : Forces 13 101 12 [1,4,0,3,0,11,7,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step302852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302853⟩, True.intro⟩, step302854⟩, True.intro⟩, True.intro⟩, step302855⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302856 : Forces 13 101 13 [1,4,0,3,0,0,7,11,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step302857 : Forces 13 101 13 [1,4,12,3,0,0,7,11,10,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step302858 : Forces 13 101 13 [1,4,0,3,12,0,7,11,10,9,6,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step302859 : Forces 13 101 13 [1,4,0,3,0,12,7,11,10,9,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step210404 : Forces 13 101 12 [1,4,0,3,0,0,7,11,10,9,6,2] [] Required := by
  refine splitGap ?_ step302856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302857⟩, True.intro⟩, step302858⟩, step302859⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134249 : Forces 13 101 11 [1,4,0,3,0,0,7,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step210400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210401⟩, True.intro⟩, step210402⟩, step210403⟩, True.intro⟩, step210404⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74448 : Forces 13 101 10 [1,4,0,3,0,0,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step134244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134245⟩, True.intro⟩, step134246⟩, step134247⟩, True.intro⟩, step134248⟩, step134249⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34880 : Forces 13 101 9 [1,4,0,3,0,0,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step74442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74443⟩, True.intro⟩, step74444⟩, step74445⟩, True.intro⟩, step74446⟩, step74447⟩, step74448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15512 : Forces 13 101 8 [1,4,0,3,0,0,7,0,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step34880
  decide +kernel

end Pure13L101
