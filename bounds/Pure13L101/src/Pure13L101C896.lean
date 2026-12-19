import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32763 : Forces 13 101 9 [1,3,0,0,0,0,5,0,0,6,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step32764 : Forces 13 101 9 [1,3,8,0,0,0,5,0,0,6,7,2] [] Required := by
  refine priced 1 [(1,p 0x4c84206962108)] ?_
  decide +kernel

theorem step127667 : Forces 13 101 11 [1,3,0,8,0,0,5,0,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step127668 : Forces 13 101 11 [1,3,10,8,0,0,5,0,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step201775 : Forces 13 101 12 [1,3,0,8,10,0,5,0,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step201776 : Forces 13 101 12 [1,3,11,8,10,0,5,0,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step292247 : Forces 13 101 13 [1,3,0,8,10,11,5,0,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step292248 : Forces 13 101 13 [1,3,12,8,10,11,5,0,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step415100 : Forces 13 101 15 [1,3,0,8,10,11,5,12,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415101 : Forces 13 101 15 [1,3,14,8,10,11,5,12,0,6,7,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step415102 : Forces 13 101 15 [1,3,0,8,10,11,5,12,14,6,7,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step370963 : Forces 13 101 14 [1,3,0,8,10,11,5,12,0,6,7,2] [] Required := by
  refine splitGap ?_ step415100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415101⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415102⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292249 : Forces 13 101 13 [1,3,0,8,10,11,5,12,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step370963
  decide +kernel

theorem step292250 : Forces 13 101 13 [1,3,0,8,10,11,5,0,12,6,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step201777 : Forces 13 101 12 [1,3,0,8,10,11,5,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step292247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292248⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292249⟩, step292250⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292251 : Forces 13 101 13 [1,3,0,8,10,0,5,11,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step292252 : Forces 13 101 13 [1,3,12,8,10,0,5,11,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step415103 : Forces 13 101 15 [1,3,0,8,10,12,5,11,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415104 : Forces 13 101 15 [1,3,14,8,10,12,5,11,0,6,7,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step415105 : Forces 13 101 15 [1,3,0,8,10,12,5,11,14,6,7,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step370964 : Forces 13 101 14 [1,3,0,8,10,12,5,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step415103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415104⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415105⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292253 : Forces 13 101 13 [1,3,0,8,10,12,5,11,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step370964
  decide +kernel

theorem step292254 : Forces 13 101 13 [1,3,0,8,10,0,5,11,12,6,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step201778 : Forces 13 101 12 [1,3,0,8,10,0,5,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step292251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292252⟩, True.intro⟩, True.intro⟩, step292253⟩, True.intro⟩, True.intro⟩, step292254⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292255 : Forces 13 101 13 [1,3,0,8,10,0,5,0,11,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step292256 : Forces 13 101 13 [1,3,12,8,10,0,5,0,11,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step292257 : Forces 13 101 13 [1,3,0,8,10,12,5,0,11,6,7,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step292258 : Forces 13 101 13 [1,3,0,8,10,0,5,12,11,6,7,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step201779 : Forces 13 101 12 [1,3,0,8,10,0,5,0,11,6,7,2] [] Required := by
  refine splitGap ?_ step292255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292256⟩, True.intro⟩, True.intro⟩, step292257⟩, True.intro⟩, step292258⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127669 : Forces 13 101 11 [1,3,0,8,10,0,5,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step201775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201776⟩, True.intro⟩, True.intro⟩, step201777⟩, True.intro⟩, step201778⟩, step201779⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127670 : Forces 13 101 11 [1,3,0,8,0,10,5,0,0,6,7,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step127671 : Forces 13 101 11 [1,3,0,8,0,0,5,10,0,6,7,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step201780 : Forces 13 101 12 [1,3,0,8,0,0,5,0,10,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step201781 : Forces 13 101 12 [1,3,11,8,0,0,5,0,10,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step292259 : Forces 13 101 13 [1,3,0,8,11,0,5,0,10,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step292260 : Forces 13 101 13 [1,3,12,8,11,0,5,0,10,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step292261 : Forces 13 101 13 [1,3,0,8,11,12,5,0,10,6,7,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step292262 : Forces 13 101 13 [1,3,0,8,11,0,5,12,10,6,7,2] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step201782 : Forces 13 101 12 [1,3,0,8,11,0,5,0,10,6,7,2] [] Required := by
  refine splitGap ?_ step292259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292260⟩, True.intro⟩, True.intro⟩, step292261⟩, True.intro⟩, step292262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201783 : Forces 13 101 12 [1,3,0,8,0,11,5,0,10,6,7,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step201784 : Forces 13 101 12 [1,3,0,8,0,0,5,11,10,6,7,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step127672 : Forces 13 101 11 [1,3,0,8,0,0,5,0,10,6,7,2] [] Required := by
  refine splitGap ?_ step201780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201781⟩, True.intro⟩, step201782⟩, step201783⟩, True.intro⟩, step201784⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70237 : Forces 13 101 10 [1,3,0,8,0,0,5,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step127667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127668⟩, True.intro⟩, step127669⟩, step127670⟩, True.intro⟩, step127671⟩, step127672⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32765 : Forces 13 101 9 [1,3,0,8,0,0,5,0,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step70237
  decide +kernel

theorem step127673 : Forces 13 101 11 [1,3,0,0,8,0,5,0,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step127674 : Forces 13 101 11 [1,3,10,0,8,0,5,0,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step201785 : Forces 13 101 12 [1,3,0,10,8,0,5,0,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step201786 : Forces 13 101 12 [1,3,11,10,8,0,5,0,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step292263 : Forces 13 101 13 [1,3,0,10,8,11,5,0,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step292264 : Forces 13 101 13 [1,3,12,10,8,11,5,0,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step415106 : Forces 13 101 15 [1,3,0,10,8,11,5,12,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415107 : Forces 13 101 15 [1,3,14,10,8,11,5,12,0,6,7,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step415108 : Forces 13 101 15 [1,3,0,10,8,11,5,12,14,6,7,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step370965 : Forces 13 101 14 [1,3,0,10,8,11,5,12,0,6,7,2] [] Required := by
  refine splitGap ?_ step415106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292265 : Forces 13 101 13 [1,3,0,10,8,11,5,12,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step370965
  decide +kernel

theorem step292266 : Forces 13 101 13 [1,3,0,10,8,11,5,0,12,6,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step201787 : Forces 13 101 12 [1,3,0,10,8,11,5,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step292263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292264⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292265⟩, step292266⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292267 : Forces 13 101 13 [1,3,0,10,8,0,5,11,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step292268 : Forces 13 101 13 [1,3,12,10,8,0,5,11,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step415109 : Forces 13 101 15 [1,3,0,10,8,12,5,11,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415110 : Forces 13 101 15 [1,3,14,10,8,12,5,11,0,6,7,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step415111 : Forces 13 101 15 [1,3,0,10,8,12,5,11,14,6,7,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step370966 : Forces 13 101 14 [1,3,0,10,8,12,5,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step415109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415110⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415111⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292269 : Forces 13 101 13 [1,3,0,10,8,12,5,11,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step370966
  decide +kernel

theorem step292270 : Forces 13 101 13 [1,3,0,10,8,0,5,11,12,6,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step201788 : Forces 13 101 12 [1,3,0,10,8,0,5,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step292267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292268⟩, True.intro⟩, True.intro⟩, step292269⟩, True.intro⟩, True.intro⟩, step292270⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292271 : Forces 13 101 13 [1,3,0,10,8,0,5,0,11,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step292272 : Forces 13 101 13 [1,3,12,10,8,0,5,0,11,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step292273 : Forces 13 101 13 [1,3,0,10,8,12,5,0,11,6,7,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step292274 : Forces 13 101 13 [1,3,0,10,8,0,5,12,11,6,7,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step201789 : Forces 13 101 12 [1,3,0,10,8,0,5,0,11,6,7,2] [] Required := by
  refine splitGap ?_ step292271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292272⟩, True.intro⟩, True.intro⟩, step292273⟩, True.intro⟩, step292274⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127675 : Forces 13 101 11 [1,3,0,10,8,0,5,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step201785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201786⟩, True.intro⟩, True.intro⟩, step201787⟩, True.intro⟩, step201788⟩, step201789⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127676 : Forces 13 101 11 [1,3,0,0,8,10,5,0,0,6,7,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step127677 : Forces 13 101 11 [1,3,0,0,8,0,5,10,0,6,7,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step201790 : Forces 13 101 12 [1,3,0,0,8,0,5,0,10,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step201791 : Forces 13 101 12 [1,3,11,0,8,0,5,0,10,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step292275 : Forces 13 101 13 [1,3,0,11,8,0,5,0,10,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step292276 : Forces 13 101 13 [1,3,12,11,8,0,5,0,10,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step292277 : Forces 13 101 13 [1,3,0,11,8,12,5,0,10,6,7,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step292278 : Forces 13 101 13 [1,3,0,11,8,0,5,12,10,6,7,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step201792 : Forces 13 101 12 [1,3,0,11,8,0,5,0,10,6,7,2] [] Required := by
  refine splitGap ?_ step292275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292276⟩, True.intro⟩, True.intro⟩, step292277⟩, True.intro⟩, step292278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201793 : Forces 13 101 12 [1,3,0,0,8,11,5,0,10,6,7,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step201794 : Forces 13 101 12 [1,3,0,0,8,0,5,11,10,6,7,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step127678 : Forces 13 101 11 [1,3,0,0,8,0,5,0,10,6,7,2] [] Required := by
  refine splitGap ?_ step201790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201791⟩, step201792⟩, True.intro⟩, step201793⟩, True.intro⟩, step201794⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70238 : Forces 13 101 10 [1,3,0,0,8,0,5,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step127673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127674⟩, step127675⟩, True.intro⟩, step127676⟩, True.intro⟩, step127677⟩, step127678⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32766 : Forces 13 101 9 [1,3,0,0,8,0,5,0,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step70238
  decide +kernel

theorem step32767 : Forces 13 101 9 [1,3,0,0,0,8,5,0,0,6,7,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step32768 : Forces 13 101 9 [1,3,0,0,0,0,5,8,0,6,7,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step32769 : Forces 13 101 9 [1,3,0,0,0,0,5,0,8,6,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x990838f34b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step14562 : Forces 13 101 8 [1,3,0,0,0,0,5,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step32763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32764⟩, step32765⟩, step32766⟩, step32767⟩, True.intro⟩, step32768⟩, step32769⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14563 : Forces 13 101 8 [1,3,0,0,0,0,5,0,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c92839344f2c518828c2),(1,p 0xcb299283913cd24418820c2),(1,p 0xca6990838f34b1c318818c2)] ?_
  decide +kernel

theorem step14564 : Forces 13 101 8 [1,3,7,0,0,0,5,0,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x154c84206962108)] ?_
  decide +kernel

end Pure13L101
