import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step70239 : Forces 13 101 10 [1,3,0,7,0,0,5,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step70240 : Forces 13 101 10 [1,3,9,7,0,0,5,0,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x6534c841c79a2948)] ?_
  decide +kernel

theorem step127679 : Forces 13 101 11 [1,3,0,7,9,0,5,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step127680 : Forces 13 101 11 [1,3,10,7,9,0,5,0,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x19653250722398a),(1,p 0x19553250722398a)] ?_
  decide +kernel

theorem step201795 : Forces 13 101 12 [1,3,0,7,9,10,5,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step201796 : Forces 13 101 12 [1,3,11,7,9,10,5,0,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step201797 : Forces 13 101 12 [1,3,0,7,9,10,5,11,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step292279 : Forces 13 101 13 [1,3,0,7,9,10,5,0,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step292280 : Forces 13 101 13 [1,3,12,7,9,10,5,0,11,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step370967 : Forces 13 101 14 [1,3,0,7,9,10,5,12,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step370968 : Forces 13 101 14 [1,3,13,7,9,10,5,12,11,0,6,2] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step370969 : Forces 13 101 14 [1,3,0,7,9,10,5,12,11,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step292281 : Forces 13 101 13 [1,3,0,7,9,10,5,12,11,0,6,2] [] Required := by
  refine splitGap ?_ step370967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370968⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292282 : Forces 13 101 13 [1,3,0,7,9,10,5,0,11,12,6,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step201798 : Forces 13 101 12 [1,3,0,7,9,10,5,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step292279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292281⟩, True.intro⟩, step292282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201799 : Forces 13 101 12 [1,3,0,7,9,10,5,0,0,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step127681 : Forces 13 101 11 [1,3,0,7,9,10,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step201795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201797⟩, step201798⟩, step201799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201800 : Forces 13 101 12 [1,3,0,7,9,0,5,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step201801 : Forces 13 101 12 [1,3,11,7,9,0,5,10,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step201802 : Forces 13 101 12 [1,3,0,7,9,11,5,10,0,0,6,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step292283 : Forces 13 101 13 [1,3,0,7,9,0,5,10,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step292284 : Forces 13 101 13 [1,3,12,7,9,0,5,10,11,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step292285 : Forces 13 101 13 [1,3,0,7,9,12,5,10,11,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step370970 : Forces 13 101 14 [1,3,0,7,9,0,5,10,11,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step370971 : Forces 13 101 14 [1,3,13,7,9,0,5,10,11,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step370972 : Forces 13 101 14 [1,3,0,7,9,13,5,10,11,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step292286 : Forces 13 101 13 [1,3,0,7,9,0,5,10,11,12,6,2] [] Required := by
  refine splitGap ?_ step370970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370971⟩, True.intro⟩, True.intro⟩, step370972⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201803 : Forces 13 101 12 [1,3,0,7,9,0,5,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step292283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292284⟩, True.intro⟩, True.intro⟩, step292285⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292287 : Forces 13 101 13 [1,3,0,7,9,0,5,10,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step292288 : Forces 13 101 13 [1,3,12,7,9,0,5,10,0,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step292289 : Forces 13 101 13 [1,3,0,7,9,12,5,10,0,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step370973 : Forces 13 101 14 [1,3,0,7,9,0,5,10,12,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step370974 : Forces 13 101 14 [1,3,13,7,9,0,5,10,12,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step370975 : Forces 13 101 14 [1,3,0,7,9,13,5,10,12,11,6,2] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step292290 : Forces 13 101 13 [1,3,0,7,9,0,5,10,12,11,6,2] [] Required := by
  refine splitGap ?_ step370973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370974⟩, True.intro⟩, True.intro⟩, step370975⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201804 : Forces 13 101 12 [1,3,0,7,9,0,5,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step292287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292288⟩, True.intro⟩, True.intro⟩, step292289⟩, True.intro⟩, True.intro⟩, step292290⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127682 : Forces 13 101 11 [1,3,0,7,9,0,5,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step201800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201801⟩, True.intro⟩, True.intro⟩, step201802⟩, True.intro⟩, True.intro⟩, step201803⟩, step201804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201805 : Forces 13 101 12 [1,3,0,7,9,0,5,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step201806 : Forces 13 101 12 [1,3,11,7,9,0,5,0,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step201807 : Forces 13 101 12 [1,3,0,7,9,11,5,0,10,0,6,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step201808 : Forces 13 101 12 [1,3,0,7,9,0,5,11,10,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step292291 : Forces 13 101 13 [1,3,0,7,9,0,5,0,10,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step292292 : Forces 13 101 13 [1,3,12,7,9,0,5,0,10,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step292293 : Forces 13 101 13 [1,3,0,7,9,12,5,0,10,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step292294 : Forces 13 101 13 [1,3,0,7,9,0,5,12,10,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step201809 : Forces 13 101 12 [1,3,0,7,9,0,5,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step292291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292292⟩, True.intro⟩, True.intro⟩, step292293⟩, True.intro⟩, step292294⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127683 : Forces 13 101 11 [1,3,0,7,9,0,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step201805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201806⟩, True.intro⟩, True.intro⟩, step201807⟩, True.intro⟩, step201808⟩, True.intro⟩, step201809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127684 : Forces 13 101 11 [1,3,0,7,9,0,5,0,0,10,6,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step70241 : Forces 13 101 10 [1,3,0,7,9,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step127679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127680⟩, True.intro⟩, True.intro⟩, step127681⟩, True.intro⟩, step127682⟩, step127683⟩, step127684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127685 : Forces 13 101 11 [1,3,0,7,0,9,5,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step127686 : Forces 13 101 11 [1,3,10,7,0,9,5,0,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step201810 : Forces 13 101 12 [1,3,0,7,10,9,5,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step201811 : Forces 13 101 12 [1,3,11,7,10,9,5,0,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step292295 : Forces 13 101 13 [1,3,0,7,10,9,5,11,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step292296 : Forces 13 101 13 [1,3,12,7,10,9,5,11,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step370976 : Forces 13 101 14 [1,3,0,7,10,9,5,11,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step370977 : Forces 13 101 14 [1,3,13,7,10,9,5,11,12,0,6,2] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step370978 : Forces 13 101 14 [1,3,0,7,10,9,5,11,12,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step292297 : Forces 13 101 13 [1,3,0,7,10,9,5,11,12,0,6,2] [] Required := by
  refine splitGap ?_ step370976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370977⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370979 : Forces 13 101 14 [1,3,0,7,10,9,5,11,0,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step370980 : Forces 13 101 14 [1,3,13,7,10,9,5,11,0,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step370981 : Forces 13 101 14 [1,3,0,7,10,9,5,11,13,12,6,2] [] Required := by
  refine collision 3 7 8 11 31 ?_
  decide +kernel

theorem step292298 : Forces 13 101 13 [1,3,0,7,10,9,5,11,0,12,6,2] [] Required := by
  refine splitGap ?_ step370979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370980⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370981⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201812 : Forces 13 101 12 [1,3,0,7,10,9,5,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step292295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292296⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292297⟩, step292298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292299 : Forces 13 101 13 [1,3,0,7,10,9,5,0,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step292300 : Forces 13 101 13 [1,3,12,7,10,9,5,0,11,0,6,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step292301 : Forces 13 101 13 [1,3,0,7,10,9,5,12,11,0,6,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step292302 : Forces 13 101 13 [1,3,0,7,10,9,5,0,11,12,6,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step201813 : Forces 13 101 12 [1,3,0,7,10,9,5,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step292299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292300⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292301⟩, True.intro⟩, step292302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201814 : Forces 13 101 12 [1,3,0,7,10,9,5,0,0,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step127687 : Forces 13 101 11 [1,3,0,7,10,9,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step201810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201812⟩, step201813⟩, step201814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201815 : Forces 13 101 12 [1,3,0,7,0,9,5,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step201816 : Forces 13 101 12 [1,3,11,7,0,9,5,10,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step292303 : Forces 13 101 13 [1,3,0,7,11,9,5,10,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step292304 : Forces 13 101 13 [1,3,12,7,11,9,5,10,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step292305 : Forces 13 101 13 [1,3,0,7,11,9,5,10,12,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step292306 : Forces 13 101 13 [1,3,0,7,11,9,5,10,0,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step201817 : Forces 13 101 12 [1,3,0,7,11,9,5,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step292303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292304⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292305⟩, step292306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292307 : Forces 13 101 13 [1,3,0,7,0,9,5,10,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step292308 : Forces 13 101 13 [1,3,12,7,0,9,5,10,11,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step292309 : Forces 13 101 13 [1,3,0,7,12,9,5,10,11,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step370982 : Forces 13 101 14 [1,3,0,7,0,9,5,10,11,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step370983 : Forces 13 101 14 [1,3,13,7,0,9,5,10,11,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step370984 : Forces 13 101 14 [1,3,0,7,13,9,5,10,11,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step292310 : Forces 13 101 13 [1,3,0,7,0,9,5,10,11,12,6,2] [] Required := by
  refine splitGap ?_ step370982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370983⟩, True.intro⟩, step370984⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201818 : Forces 13 101 12 [1,3,0,7,0,9,5,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step292307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292308⟩, True.intro⟩, step292309⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292311 : Forces 13 101 13 [1,3,0,7,0,9,5,10,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step292312 : Forces 13 101 13 [1,3,12,7,0,9,5,10,0,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step292313 : Forces 13 101 13 [1,3,0,7,12,9,5,10,0,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step370985 : Forces 13 101 14 [1,3,0,7,0,9,5,10,12,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step370986 : Forces 13 101 14 [1,3,13,7,0,9,5,10,12,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step370987 : Forces 13 101 14 [1,3,0,7,13,9,5,10,12,11,6,2] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step292314 : Forces 13 101 13 [1,3,0,7,0,9,5,10,12,11,6,2] [] Required := by
  refine splitGap ?_ step370985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370986⟩, True.intro⟩, step370987⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201819 : Forces 13 101 12 [1,3,0,7,0,9,5,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step292311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292312⟩, True.intro⟩, step292313⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292314⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127688 : Forces 13 101 11 [1,3,0,7,0,9,5,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step201815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201816⟩, True.intro⟩, step201817⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201818⟩, step201819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201820 : Forces 13 101 12 [1,3,0,7,0,9,5,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step201821 : Forces 13 101 12 [1,3,11,7,0,9,5,0,10,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step292315 : Forces 13 101 13 [1,3,0,7,11,9,5,0,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step292316 : Forces 13 101 13 [1,3,12,7,11,9,5,0,10,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step292317 : Forces 13 101 13 [1,3,0,7,11,9,5,12,10,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step292318 : Forces 13 101 13 [1,3,0,7,11,9,5,0,10,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step201822 : Forces 13 101 12 [1,3,0,7,11,9,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step292315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292316⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292317⟩, True.intro⟩, step292318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292319 : Forces 13 101 13 [1,3,0,7,0,9,5,11,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step292320 : Forces 13 101 13 [1,3,12,7,0,9,5,11,10,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step292321 : Forces 13 101 13 [1,3,0,7,12,9,5,11,10,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step370988 : Forces 13 101 14 [1,3,0,7,0,9,5,11,10,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step370989 : Forces 13 101 14 [1,3,13,7,0,9,5,11,10,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step370990 : Forces 13 101 14 [1,3,0,7,13,9,5,11,10,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step292322 : Forces 13 101 13 [1,3,0,7,0,9,5,11,10,12,6,2] [] Required := by
  refine splitGap ?_ step370988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370989⟩, True.intro⟩, step370990⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201823 : Forces 13 101 12 [1,3,0,7,0,9,5,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step292319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292320⟩, True.intro⟩, step292321⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292323 : Forces 13 101 13 [1,3,0,7,0,9,5,0,10,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step292324 : Forces 13 101 13 [1,3,12,7,0,9,5,0,10,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step292325 : Forces 13 101 13 [1,3,0,7,12,9,5,0,10,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step292326 : Forces 13 101 13 [1,3,0,7,0,9,5,12,10,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step201824 : Forces 13 101 12 [1,3,0,7,0,9,5,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step292323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292324⟩, True.intro⟩, step292325⟩, True.intro⟩, True.intro⟩, step292326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127689 : Forces 13 101 11 [1,3,0,7,0,9,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step201820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201821⟩, True.intro⟩, step201822⟩, True.intro⟩, True.intro⟩, step201823⟩, True.intro⟩, step201824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201825 : Forces 13 101 12 [1,3,0,7,0,9,5,0,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step201826 : Forces 13 101 12 [1,3,11,7,0,9,5,0,0,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step201827 : Forces 13 101 12 [1,3,0,7,11,9,5,0,0,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step201828 : Forces 13 101 12 [1,3,0,7,0,9,5,11,0,10,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step292327 : Forces 13 101 13 [1,3,0,7,0,9,5,0,11,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step292328 : Forces 13 101 13 [1,3,12,7,0,9,5,0,11,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step292329 : Forces 13 101 13 [1,3,0,7,12,9,5,0,11,10,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step370991 : Forces 13 101 14 [1,3,0,7,0,9,5,12,11,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step370992 : Forces 13 101 14 [1,3,13,7,0,9,5,12,11,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step370993 : Forces 13 101 14 [1,3,0,7,13,9,5,12,11,10,6,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step292330 : Forces 13 101 13 [1,3,0,7,0,9,5,12,11,10,6,2] [] Required := by
  refine splitGap ?_ step370991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370992⟩, True.intro⟩, step370993⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201829 : Forces 13 101 12 [1,3,0,7,0,9,5,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step292327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292328⟩, True.intro⟩, step292329⟩, True.intro⟩, True.intro⟩, step292330⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127690 : Forces 13 101 11 [1,3,0,7,0,9,5,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step201825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201826⟩, True.intro⟩, step201827⟩, True.intro⟩, True.intro⟩, step201828⟩, step201829⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70242 : Forces 13 101 10 [1,3,0,7,0,9,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step127685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127686⟩, True.intro⟩, step127687⟩, True.intro⟩, True.intro⟩, step127688⟩, step127689⟩, step127690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127691 : Forces 13 101 11 [1,3,0,7,0,0,5,9,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step127692 : Forces 13 101 11 [1,3,10,7,0,0,5,9,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step201830 : Forces 13 101 12 [1,3,0,7,10,0,5,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step201831 : Forces 13 101 12 [1,3,11,7,10,0,5,9,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step292331 : Forces 13 101 13 [1,3,0,7,10,11,5,9,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step292332 : Forces 13 101 13 [1,3,12,7,10,11,5,9,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step292333 : Forces 13 101 13 [1,3,0,7,10,11,5,9,12,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step370994 : Forces 13 101 14 [1,3,0,7,10,11,5,9,0,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step370995 : Forces 13 101 14 [1,3,13,7,10,11,5,9,0,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step370996 : Forces 13 101 14 [1,3,0,7,10,11,5,9,13,12,6,2] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step292334 : Forces 13 101 13 [1,3,0,7,10,11,5,9,0,12,6,2] [] Required := by
  refine splitGap ?_ step370994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370995⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370996⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201832 : Forces 13 101 12 [1,3,0,7,10,11,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step292331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292332⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292333⟩, step292334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292335 : Forces 13 101 13 [1,3,0,7,10,0,5,9,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step370997 : Forces 13 101 14 [1,3,12,7,10,0,5,9,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step370998 : Forces 13 101 14 [1,3,12,7,10,13,5,9,11,0,6,2] [] Required := by
  refine collision 0 4 4 6 23 ?_
  decide +kernel

theorem step370999 : Forces 13 101 14 [1,3,12,7,10,0,5,9,11,13,6,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step292336 : Forces 13 101 13 [1,3,12,7,10,0,5,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step370997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370998⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292337 : Forces 13 101 13 [1,3,0,7,10,12,5,9,11,0,6,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step292338 : Forces 13 101 13 [1,3,0,7,10,0,5,9,11,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step201833 : Forces 13 101 12 [1,3,0,7,10,0,5,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step292335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292336⟩, True.intro⟩, True.intro⟩, step292337⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201834 : Forces 13 101 12 [1,3,0,7,10,0,5,9,0,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step127693 : Forces 13 101 11 [1,3,0,7,10,0,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step201830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201831⟩, True.intro⟩, True.intro⟩, step201832⟩, True.intro⟩, True.intro⟩, step201833⟩, step201834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201835 : Forces 13 101 12 [1,3,0,7,0,10,5,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step201836 : Forces 13 101 12 [1,3,11,7,0,10,5,9,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step292339 : Forces 13 101 13 [1,3,0,7,11,10,5,9,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step292340 : Forces 13 101 13 [1,3,12,7,11,10,5,9,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step292341 : Forces 13 101 13 [1,3,0,7,11,10,5,9,12,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step292342 : Forces 13 101 13 [1,3,0,7,11,10,5,9,0,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step201837 : Forces 13 101 12 [1,3,0,7,11,10,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step292339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292340⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292341⟩, step292342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292343 : Forces 13 101 13 [1,3,0,7,0,10,5,9,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step292344 : Forces 13 101 13 [1,3,12,7,0,10,5,9,11,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step371000 : Forces 13 101 14 [1,3,0,7,12,10,5,9,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step371001 : Forces 13 101 14 [1,3,13,7,12,10,5,9,11,0,6,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step371002 : Forces 13 101 14 [1,3,0,7,12,10,5,9,11,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step292345 : Forces 13 101 13 [1,3,0,7,12,10,5,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step371000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371001⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292346 : Forces 13 101 13 [1,3,0,7,0,10,5,9,11,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step201838 : Forces 13 101 12 [1,3,0,7,0,10,5,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step292343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292344⟩, True.intro⟩, step292345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292347 : Forces 13 101 13 [1,3,0,7,0,10,5,9,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step292348 : Forces 13 101 13 [1,3,12,7,0,10,5,9,0,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step292349 : Forces 13 101 13 [1,3,0,7,12,10,5,9,0,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step371003 : Forces 13 101 14 [1,3,0,7,0,10,5,9,12,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step371004 : Forces 13 101 14 [1,3,13,7,0,10,5,9,12,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step371005 : Forces 13 101 14 [1,3,0,7,13,10,5,9,12,11,6,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step292350 : Forces 13 101 13 [1,3,0,7,0,10,5,9,12,11,6,2] [] Required := by
  refine splitGap ?_ step371003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371004⟩, True.intro⟩, step371005⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201839 : Forces 13 101 12 [1,3,0,7,0,10,5,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step292347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292348⟩, True.intro⟩, step292349⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292350⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127694 : Forces 13 101 11 [1,3,0,7,0,10,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step201835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201836⟩, True.intro⟩, step201837⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201838⟩, step201839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201840 : Forces 13 101 12 [1,3,0,7,0,0,5,9,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step201841 : Forces 13 101 12 [1,3,11,7,0,0,5,9,10,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step292351 : Forces 13 101 13 [1,3,0,7,11,0,5,9,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step292352 : Forces 13 101 13 [1,3,12,7,11,0,5,9,10,0,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step371006 : Forces 13 101 14 [1,3,0,7,11,12,5,9,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step371007 : Forces 13 101 14 [1,3,13,7,11,12,5,9,10,0,6,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step371008 : Forces 13 101 14 [1,3,0,7,11,12,5,9,10,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step292353 : Forces 13 101 13 [1,3,0,7,11,12,5,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step371006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371007⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292354 : Forces 13 101 13 [1,3,0,7,11,0,5,9,10,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step201842 : Forces 13 101 12 [1,3,0,7,11,0,5,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step292351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292352⟩, True.intro⟩, True.intro⟩, step292353⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292355 : Forces 13 101 13 [1,3,0,7,0,11,5,9,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step292356 : Forces 13 101 13 [1,3,12,7,0,11,5,9,10,0,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step292357 : Forces 13 101 13 [1,3,0,7,12,11,5,9,10,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step371009 : Forces 13 101 14 [1,3,0,7,0,11,5,9,10,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step371010 : Forces 13 101 14 [1,3,13,7,0,11,5,9,10,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step371011 : Forces 13 101 14 [1,3,0,7,13,11,5,9,10,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step292358 : Forces 13 101 13 [1,3,0,7,0,11,5,9,10,12,6,2] [] Required := by
  refine splitGap ?_ step371009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371010⟩, True.intro⟩, step371011⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201843 : Forces 13 101 12 [1,3,0,7,0,11,5,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step292355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292356⟩, True.intro⟩, step292357⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201844 : Forces 13 101 12 [1,3,0,7,0,0,5,9,10,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step127695 : Forces 13 101 11 [1,3,0,7,0,0,5,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step201840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201841⟩, True.intro⟩, step201842⟩, step201843⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201845 : Forces 13 101 12 [1,3,0,7,0,0,5,9,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step201846 : Forces 13 101 12 [1,3,11,7,0,0,5,9,0,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step201847 : Forces 13 101 12 [1,3,0,7,11,0,5,9,0,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step201848 : Forces 13 101 12 [1,3,0,7,0,11,5,9,0,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step292359 : Forces 13 101 13 [1,3,0,7,0,0,5,9,11,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step292360 : Forces 13 101 13 [1,3,12,7,0,0,5,9,11,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step371012 : Forces 13 101 14 [1,3,0,7,12,0,5,9,11,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step371013 : Forces 13 101 14 [1,3,13,7,12,0,5,9,11,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step371014 : Forces 13 101 14 [1,3,0,7,12,13,5,9,11,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step292361 : Forces 13 101 13 [1,3,0,7,12,0,5,9,11,10,6,2] [] Required := by
  refine splitGap ?_ step371012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371013⟩, True.intro⟩, True.intro⟩, step371014⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371015 : Forces 13 101 14 [1,3,0,7,0,12,5,9,11,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step371016 : Forces 13 101 14 [1,3,13,7,0,12,5,9,11,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step371017 : Forces 13 101 14 [1,3,0,7,13,12,5,9,11,10,6,2] [] Required := by
  refine collision 4 7 7 10 30 ?_
  decide +kernel

theorem step292362 : Forces 13 101 13 [1,3,0,7,0,12,5,9,11,10,6,2] [] Required := by
  refine splitGap ?_ step371015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371016⟩, True.intro⟩, step371017⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201849 : Forces 13 101 12 [1,3,0,7,0,0,5,9,11,10,6,2] [] Required := by
  refine splitGap ?_ step292359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292360⟩, True.intro⟩, step292361⟩, step292362⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127696 : Forces 13 101 11 [1,3,0,7,0,0,5,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step201845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201846⟩, True.intro⟩, step201847⟩, step201848⟩, True.intro⟩, True.intro⟩, step201849⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70243 : Forces 13 101 10 [1,3,0,7,0,0,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step127691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127692⟩, True.intro⟩, step127693⟩, step127694⟩, True.intro⟩, True.intro⟩, step127695⟩, step127696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127697 : Forces 13 101 11 [1,3,0,7,0,0,5,0,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step201850 : Forces 13 101 12 [1,3,10,7,0,0,5,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step201851 : Forces 13 101 12 [1,3,10,7,11,0,5,0,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step292363 : Forces 13 101 13 [1,3,10,7,0,11,5,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step292364 : Forces 13 101 13 [1,3,10,7,12,11,5,0,9,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e),(3333,p 0x4210)] ?_
  decide +kernel

theorem step292365 : Forces 13 101 13 [1,3,10,7,0,11,5,12,9,0,6,2] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step292366 : Forces 13 101 13 [1,3,10,7,0,11,5,0,9,12,6,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step201852 : Forces 13 101 12 [1,3,10,7,0,11,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step292363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292364⟩, True.intro⟩, True.intro⟩, step292365⟩, True.intro⟩, step292366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201853 : Forces 13 101 12 [1,3,10,7,0,0,5,11,9,0,6,2] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step201854 : Forces 13 101 12 [1,3,10,7,0,0,5,0,9,11,6,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step127698 : Forces 13 101 11 [1,3,10,7,0,0,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step201850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201851⟩, step201852⟩, True.intro⟩, step201853⟩, True.intro⟩, step201854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201855 : Forces 13 101 12 [1,3,0,7,10,0,5,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step201856 : Forces 13 101 12 [1,3,11,7,10,0,5,0,9,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step292367 : Forces 13 101 13 [1,3,0,7,10,11,5,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step292368 : Forces 13 101 13 [1,3,12,7,10,11,5,0,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step292369 : Forces 13 101 13 [1,3,0,7,10,11,5,12,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step292370 : Forces 13 101 13 [1,3,0,7,10,11,5,0,9,12,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step201857 : Forces 13 101 12 [1,3,0,7,10,11,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step292367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292368⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292369⟩, True.intro⟩, step292370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292371 : Forces 13 101 13 [1,3,0,7,10,0,5,11,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step292372 : Forces 13 101 13 [1,3,12,7,10,0,5,11,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step292373 : Forces 13 101 13 [1,3,0,7,10,12,5,11,9,0,6,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step292374 : Forces 13 101 13 [1,3,0,7,10,0,5,11,9,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step201858 : Forces 13 101 12 [1,3,0,7,10,0,5,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step292371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292372⟩, True.intro⟩, True.intro⟩, step292373⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201859 : Forces 13 101 12 [1,3,0,7,10,0,5,0,9,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step127699 : Forces 13 101 11 [1,3,0,7,10,0,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step201855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201856⟩, True.intro⟩, True.intro⟩, step201857⟩, True.intro⟩, step201858⟩, True.intro⟩, step201859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201860 : Forces 13 101 12 [1,3,0,7,0,10,5,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step201861 : Forces 13 101 12 [1,3,11,7,0,10,5,0,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step292375 : Forces 13 101 13 [1,3,0,7,11,10,5,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step292376 : Forces 13 101 13 [1,3,12,7,11,10,5,0,9,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step292377 : Forces 13 101 13 [1,3,0,7,11,10,5,12,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step292378 : Forces 13 101 13 [1,3,0,7,11,10,5,0,9,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step201862 : Forces 13 101 12 [1,3,0,7,11,10,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step292375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292377⟩, True.intro⟩, step292378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292379 : Forces 13 101 13 [1,3,0,7,0,10,5,11,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step292380 : Forces 13 101 13 [1,3,12,7,0,10,5,11,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step371018 : Forces 13 101 14 [1,3,0,7,12,10,5,11,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step371019 : Forces 13 101 14 [1,3,13,7,12,10,5,11,9,0,6,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step371020 : Forces 13 101 14 [1,3,0,7,12,10,5,11,9,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step292381 : Forces 13 101 13 [1,3,0,7,12,10,5,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step371018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371019⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292382 : Forces 13 101 13 [1,3,0,7,0,10,5,11,9,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step201863 : Forces 13 101 12 [1,3,0,7,0,10,5,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step292379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292380⟩, True.intro⟩, step292381⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292383 : Forces 13 101 13 [1,3,0,7,0,10,5,0,9,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step292384 : Forces 13 101 13 [1,3,12,7,0,10,5,0,9,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step292385 : Forces 13 101 13 [1,3,0,7,12,10,5,0,9,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step292386 : Forces 13 101 13 [1,3,0,7,0,10,5,12,9,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step201864 : Forces 13 101 12 [1,3,0,7,0,10,5,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step292383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292384⟩, True.intro⟩, step292385⟩, True.intro⟩, True.intro⟩, step292386⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127700 : Forces 13 101 11 [1,3,0,7,0,10,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step201860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201861⟩, True.intro⟩, step201862⟩, True.intro⟩, True.intro⟩, step201863⟩, True.intro⟩, step201864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201865 : Forces 13 101 12 [1,3,0,7,0,0,5,10,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step201866 : Forces 13 101 12 [1,3,11,7,0,0,5,10,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step292387 : Forces 13 101 13 [1,3,0,7,11,0,5,10,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step292388 : Forces 13 101 13 [1,3,12,7,11,0,5,10,9,0,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step371021 : Forces 13 101 14 [1,3,0,7,11,12,5,10,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step371022 : Forces 13 101 14 [1,3,13,7,11,12,5,10,9,0,6,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step371023 : Forces 13 101 14 [1,3,0,7,11,12,5,10,9,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step292389 : Forces 13 101 13 [1,3,0,7,11,12,5,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step371021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371022⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292390 : Forces 13 101 13 [1,3,0,7,11,0,5,10,9,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step201867 : Forces 13 101 12 [1,3,0,7,11,0,5,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step292387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292388⟩, True.intro⟩, True.intro⟩, step292389⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292391 : Forces 13 101 13 [1,3,0,7,0,11,5,10,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step292392 : Forces 13 101 13 [1,3,12,7,0,11,5,10,9,0,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step292393 : Forces 13 101 13 [1,3,0,7,12,11,5,10,9,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step371024 : Forces 13 101 14 [1,3,0,7,0,11,5,10,9,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step371025 : Forces 13 101 14 [1,3,13,7,0,11,5,10,9,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step371026 : Forces 13 101 14 [1,3,0,7,13,11,5,10,9,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step292394 : Forces 13 101 13 [1,3,0,7,0,11,5,10,9,12,6,2] [] Required := by
  refine splitGap ?_ step371024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371025⟩, True.intro⟩, step371026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201868 : Forces 13 101 12 [1,3,0,7,0,11,5,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step292391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292392⟩, True.intro⟩, step292393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201869 : Forces 13 101 12 [1,3,0,7,0,0,5,10,9,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step127701 : Forces 13 101 11 [1,3,0,7,0,0,5,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step201865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201866⟩, True.intro⟩, step201867⟩, step201868⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201870 : Forces 13 101 12 [1,3,0,7,0,0,5,0,9,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step201871 : Forces 13 101 12 [1,3,11,7,0,0,5,0,9,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step201872 : Forces 13 101 12 [1,3,0,7,11,0,5,0,9,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step201873 : Forces 13 101 12 [1,3,0,7,0,11,5,0,9,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step201874 : Forces 13 101 12 [1,3,0,7,0,0,5,11,9,10,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step127702 : Forces 13 101 11 [1,3,0,7,0,0,5,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step201870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201871⟩, True.intro⟩, step201872⟩, step201873⟩, True.intro⟩, step201874⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70244 : Forces 13 101 10 [1,3,0,7,0,0,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step127697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127698⟩, True.intro⟩, step127699⟩, step127700⟩, True.intro⟩, step127701⟩, True.intro⟩, step127702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127703 : Forces 13 101 11 [1,3,0,7,0,0,5,0,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step127704 : Forces 13 101 11 [1,3,10,7,0,0,5,0,0,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step127705 : Forces 13 101 11 [1,3,0,7,10,0,5,0,0,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step127706 : Forces 13 101 11 [1,3,0,7,0,10,5,0,0,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step127707 : Forces 13 101 11 [1,3,0,7,0,0,5,10,0,9,6,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step201875 : Forces 13 101 12 [1,3,0,7,0,0,5,0,10,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step201876 : Forces 13 101 12 [1,3,11,7,0,0,5,0,10,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step292395 : Forces 13 101 13 [1,3,0,7,11,0,5,0,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step292396 : Forces 13 101 13 [1,3,12,7,11,0,5,0,10,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step292397 : Forces 13 101 13 [1,3,0,7,11,12,5,0,10,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step292398 : Forces 13 101 13 [1,3,0,7,11,0,5,12,10,9,6,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step201877 : Forces 13 101 12 [1,3,0,7,11,0,5,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step292395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292396⟩, True.intro⟩, True.intro⟩, step292397⟩, True.intro⟩, step292398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292399 : Forces 13 101 13 [1,3,0,7,0,11,5,0,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step292400 : Forces 13 101 13 [1,3,12,7,0,11,5,0,10,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step292401 : Forces 13 101 13 [1,3,0,7,12,11,5,0,10,9,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step292402 : Forces 13 101 13 [1,3,0,7,0,11,5,12,10,9,6,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step201878 : Forces 13 101 12 [1,3,0,7,0,11,5,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step292399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292400⟩, True.intro⟩, step292401⟩, True.intro⟩, True.intro⟩, step292402⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292403 : Forces 13 101 13 [1,3,0,7,0,0,5,11,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step292404 : Forces 13 101 13 [1,3,12,7,0,0,5,11,10,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step292405 : Forces 13 101 13 [1,3,0,7,12,0,5,11,10,9,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step292406 : Forces 13 101 13 [1,3,0,7,0,12,5,11,10,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step201879 : Forces 13 101 12 [1,3,0,7,0,0,5,11,10,9,6,2] [] Required := by
  refine splitGap ?_ step292403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292404⟩, True.intro⟩, step292405⟩, step292406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127708 : Forces 13 101 11 [1,3,0,7,0,0,5,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step201875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201876⟩, True.intro⟩, step201877⟩, step201878⟩, True.intro⟩, step201879⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70245 : Forces 13 101 10 [1,3,0,7,0,0,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step127703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127704⟩, True.intro⟩, step127705⟩, step127706⟩, True.intro⟩, step127707⟩, step127708⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32770 : Forces 13 101 9 [1,3,0,7,0,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step70239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70240⟩, True.intro⟩, step70241⟩, step70242⟩, True.intro⟩, step70243⟩, step70244⟩, step70245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14565 : Forces 13 101 8 [1,3,0,7,0,0,5,0,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step32770
  decide +kernel

end Pure13L101
