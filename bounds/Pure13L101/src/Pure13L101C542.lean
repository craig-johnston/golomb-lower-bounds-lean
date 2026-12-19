import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step62747 : Forces 13 101 10 [1,3,0,6,0,0,8,0,0,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step62748 : Forces 13 101 10 [1,3,9,6,0,0,8,0,0,0,2,5] [] Required := by
  refine priced 10 [(1,p 0xcb299283913c52902946),(1,p 0xcaa99283913c52902946)] ?_
  decide +kernel

theorem step115906 : Forces 13 101 11 [1,3,0,6,9,0,8,0,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step115907 : Forces 13 101 11 [1,3,10,6,9,0,8,0,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step184264 : Forces 13 101 12 [1,3,0,6,9,10,8,0,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step184265 : Forces 13 101 12 [1,3,11,6,9,10,8,0,0,0,2,5] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step184266 : Forces 13 101 12 [1,3,0,6,9,10,8,11,0,0,2,5] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step271997 : Forces 13 101 13 [1,3,0,6,9,10,8,0,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step271998 : Forces 13 101 13 [1,3,12,6,9,10,8,0,11,0,2,5] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step359649 : Forces 13 101 14 [1,3,0,6,9,10,8,12,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359650 : Forces 13 101 14 [1,3,13,6,9,10,8,12,11,0,2,5] [] Required := by
  refine collision 0 4 7 9 23 ?_
  decide +kernel

theorem step359651 : Forces 13 101 14 [1,3,0,6,9,10,8,12,11,13,2,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step271999 : Forces 13 101 13 [1,3,0,6,9,10,8,12,11,0,2,5] [] Required := by
  refine splitGap ?_ step359649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272000 : Forces 13 101 13 [1,3,0,6,9,10,8,0,11,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step184267 : Forces 13 101 12 [1,3,0,6,9,10,8,0,11,0,2,5] [] Required := by
  refine splitGap ?_ step271997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271998⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271999⟩, True.intro⟩, step272000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184268 : Forces 13 101 12 [1,3,0,6,9,10,8,0,0,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step115908 : Forces 13 101 11 [1,3,0,6,9,10,8,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step184264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184266⟩, step184267⟩, step184268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184269 : Forces 13 101 12 [1,3,0,6,9,0,8,10,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step184270 : Forces 13 101 12 [1,3,11,6,9,0,8,10,0,0,2,5] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step272001 : Forces 13 101 13 [1,3,0,6,9,11,8,10,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step272002 : Forces 13 101 13 [1,3,12,6,9,11,8,10,0,0,2,5] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step359652 : Forces 13 101 14 [1,3,0,6,9,11,8,10,12,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359653 : Forces 13 101 14 [1,3,13,6,9,11,8,10,12,0,2,5] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step359654 : Forces 13 101 14 [1,3,0,6,9,11,8,10,12,13,2,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step272003 : Forces 13 101 13 [1,3,0,6,9,11,8,10,12,0,2,5] [] Required := by
  refine splitGap ?_ step359652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272004 : Forces 13 101 13 [1,3,0,6,9,11,8,10,0,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step184271 : Forces 13 101 12 [1,3,0,6,9,11,8,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step272001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272003⟩, step272004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272005 : Forces 13 101 13 [1,3,0,6,9,0,8,10,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step272006 : Forces 13 101 13 [1,3,12,6,9,0,8,10,11,0,2,5] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step272007 : Forces 13 101 13 [1,3,0,6,9,12,8,10,11,0,2,5] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step359655 : Forces 13 101 14 [1,3,0,6,9,0,8,10,11,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step359656 : Forces 13 101 14 [1,3,13,6,9,0,8,10,11,12,2,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step359657 : Forces 13 101 14 [1,3,0,6,9,13,8,10,11,12,2,5] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step272008 : Forces 13 101 13 [1,3,0,6,9,0,8,10,11,12,2,5] [] Required := by
  refine splitGap ?_ step359655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359656⟩, True.intro⟩, True.intro⟩, step359657⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184272 : Forces 13 101 12 [1,3,0,6,9,0,8,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step272005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272006⟩, True.intro⟩, True.intro⟩, step272007⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184273 : Forces 13 101 12 [1,3,0,6,9,0,8,10,0,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step115909 : Forces 13 101 11 [1,3,0,6,9,0,8,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step184269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184270⟩, True.intro⟩, True.intro⟩, step184271⟩, True.intro⟩, True.intro⟩, step184272⟩, step184273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184274 : Forces 13 101 12 [1,3,0,6,9,0,8,0,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step184275 : Forces 13 101 12 [1,3,11,6,9,0,8,0,10,0,2,5] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step272009 : Forces 13 101 13 [1,3,0,6,9,11,8,0,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step272010 : Forces 13 101 13 [1,3,12,6,9,11,8,0,10,0,2,5] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step272011 : Forces 13 101 13 [1,3,0,6,9,11,8,12,10,0,2,5] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step272012 : Forces 13 101 13 [1,3,0,6,9,11,8,0,10,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step184276 : Forces 13 101 12 [1,3,0,6,9,11,8,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step272009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272010⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272011⟩, True.intro⟩, step272012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272013 : Forces 13 101 13 [1,3,0,6,9,0,8,11,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step272014 : Forces 13 101 13 [1,3,12,6,9,0,8,11,10,0,2,5] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step272015 : Forces 13 101 13 [1,3,0,6,9,12,8,11,10,0,2,5] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step272016 : Forces 13 101 13 [1,3,0,6,9,0,8,11,10,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step184277 : Forces 13 101 12 [1,3,0,6,9,0,8,11,10,0,2,5] [] Required := by
  refine splitGap ?_ step272013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272014⟩, True.intro⟩, True.intro⟩, step272015⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272017 : Forces 13 101 13 [1,3,0,6,9,0,8,0,10,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step272018 : Forces 13 101 13 [1,3,12,6,9,0,8,0,10,11,2,5] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step272019 : Forces 13 101 13 [1,3,0,6,9,12,8,0,10,11,2,5] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step409378 : Forces 13 101 15 [1,3,0,6,9,0,8,12,10,11,2,5] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step409379 : Forces 13 101 15 [1,3,14,6,9,0,8,12,10,11,2,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step409380 : Forces 13 101 15 [1,3,0,6,9,14,8,12,10,11,2,5] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step359658 : Forces 13 101 14 [1,3,0,6,9,0,8,12,10,11,2,5] [] Required := by
  refine splitGap ?_ step409378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409379⟩, True.intro⟩, True.intro⟩, step409380⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272020 : Forces 13 101 13 [1,3,0,6,9,0,8,12,10,11,2,5] [] Required := by
  refine advance 9 11 ?_ step359658
  decide +kernel

theorem step184278 : Forces 13 101 12 [1,3,0,6,9,0,8,0,10,11,2,5] [] Required := by
  refine splitGap ?_ step272017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272018⟩, True.intro⟩, True.intro⟩, step272019⟩, True.intro⟩, step272020⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115910 : Forces 13 101 11 [1,3,0,6,9,0,8,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step184274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184275⟩, True.intro⟩, True.intro⟩, step184276⟩, True.intro⟩, step184277⟩, True.intro⟩, step184278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184279 : Forces 13 101 12 [1,3,0,6,9,0,8,0,0,10,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step184280 : Forces 13 101 12 [1,3,11,6,9,0,8,0,0,10,2,5] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step359659 : Forces 13 101 14 [1,3,0,6,9,11,8,0,0,10,2,5] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step359660 : Forces 13 101 14 [1,3,13,6,9,11,8,0,0,10,2,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step409381 : Forces 13 101 15 [1,3,0,6,9,11,8,13,0,10,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409382 : Forces 13 101 15 [1,3,14,6,9,11,8,13,0,10,2,5] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step409383 : Forces 13 101 15 [1,3,0,6,9,11,8,13,14,10,2,5] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step359661 : Forces 13 101 14 [1,3,0,6,9,11,8,13,0,10,2,5] [] Required := by
  refine splitGap ?_ step409381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409382⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409383⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409384 : Forces 13 101 15 [1,3,0,6,9,11,8,0,13,10,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step409385 : Forces 13 101 15 [1,3,14,6,9,11,8,0,13,10,2,5] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step445321 : Forces 13 101 17 [1,3,0,6,9,11,8,14,13,10,2,5] [16] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step445322 : Forces 13 101 17 [1,3,16,6,9,11,8,14,13,10,2,5] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step434531 : Forces 13 101 16 [1,3,0,6,9,11,8,14,13,10,2,5] [] Required := by
  refine splitGap ?_ step445321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445322⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409386 : Forces 13 101 15 [1,3,0,6,9,11,8,14,13,10,2,5] [] Required := by
  refine advance 3 5 ?_ step434531
  decide +kernel

theorem step359662 : Forces 13 101 14 [1,3,0,6,9,11,8,0,13,10,2,5] [] Required := by
  refine splitGap ?_ step409384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409385⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409386⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272021 : Forces 13 101 13 [1,3,0,6,9,11,8,0,0,10,2,5] [] Required := by
  refine splitGap ?_ step359659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359660⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359661⟩, step359662⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184281 : Forces 13 101 12 [1,3,0,6,9,11,8,0,0,10,2,5] [] Required := by
  refine advance 9 11 ?_ step272021
  decide +kernel

theorem step359663 : Forces 13 101 14 [1,3,0,6,9,0,8,11,0,10,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step359664 : Forces 13 101 14 [1,3,13,6,9,0,8,11,0,10,2,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step409387 : Forces 13 101 15 [1,3,0,6,9,13,8,11,0,10,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409388 : Forces 13 101 15 [1,3,14,6,9,13,8,11,0,10,2,5] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step445323 : Forces 13 101 17 [1,3,0,6,9,13,8,11,14,10,2,5] [16] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step445324 : Forces 13 101 17 [1,3,16,6,9,13,8,11,14,10,2,5] [] Required := by
  refine collision 2 5 8 12 31 ?_
  decide +kernel

theorem step434532 : Forces 13 101 16 [1,3,0,6,9,13,8,11,14,10,2,5] [] Required := by
  refine splitGap ?_ step445323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445324⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409389 : Forces 13 101 15 [1,3,0,6,9,13,8,11,14,10,2,5] [] Required := by
  refine advance 3 5 ?_ step434532
  decide +kernel

theorem step359665 : Forces 13 101 14 [1,3,0,6,9,13,8,11,0,10,2,5] [] Required := by
  refine splitGap ?_ step409387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409388⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409389⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409390 : Forces 13 101 15 [1,3,0,6,9,0,8,11,13,10,2,5] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step409391 : Forces 13 101 15 [1,3,14,6,9,0,8,11,13,10,2,5] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step409392 : Forces 13 101 15 [1,3,0,6,9,14,8,11,13,10,2,5] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step359666 : Forces 13 101 14 [1,3,0,6,9,0,8,11,13,10,2,5] [] Required := by
  refine splitGap ?_ step409390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409391⟩, True.intro⟩, True.intro⟩, step409392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272022 : Forces 13 101 13 [1,3,0,6,9,0,8,11,0,10,2,5] [] Required := by
  refine splitGap ?_ step359663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359664⟩, True.intro⟩, True.intro⟩, step359665⟩, True.intro⟩, True.intro⟩, step359666⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184282 : Forces 13 101 12 [1,3,0,6,9,0,8,11,0,10,2,5] [] Required := by
  refine advance 9 11 ?_ step272022
  decide +kernel

theorem step184283 : Forces 13 101 12 [1,3,0,6,9,0,8,0,11,10,2,5] [] Required := by
  refine priced 9 [(1,p 0x2e4a0e44731439882c518828c2),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step115911 : Forces 13 101 11 [1,3,0,6,9,0,8,0,0,10,2,5] [] Required := by
  refine splitGap ?_ step184279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184280⟩, True.intro⟩, True.intro⟩, step184281⟩, True.intro⟩, step184282⟩, step184283⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62749 : Forces 13 101 10 [1,3,0,6,9,0,8,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step115906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115907⟩, True.intro⟩, True.intro⟩, step115908⟩, True.intro⟩, step115909⟩, step115910⟩, step115911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115912 : Forces 13 101 11 [1,3,0,6,0,9,8,0,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step115913 : Forces 13 101 11 [1,3,10,6,0,9,8,0,0,0,2,5] [] Required := by
  refine priced 3 [(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step184284 : Forces 13 101 12 [1,3,0,6,10,9,8,0,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step184285 : Forces 13 101 12 [1,3,11,6,10,9,8,0,0,0,2,5] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step184286 : Forces 13 101 12 [1,3,0,6,10,9,8,11,0,0,2,5] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step272023 : Forces 13 101 13 [1,3,0,6,10,9,8,0,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step272024 : Forces 13 101 13 [1,3,12,6,10,9,8,0,11,0,2,5] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step359667 : Forces 13 101 14 [1,3,0,6,10,9,8,12,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359668 : Forces 13 101 14 [1,3,13,6,10,9,8,12,11,0,2,5] [] Required := by
  refine collision 0 4 7 9 23 ?_
  decide +kernel

theorem step359669 : Forces 13 101 14 [1,3,0,6,10,9,8,12,11,13,2,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step272025 : Forces 13 101 13 [1,3,0,6,10,9,8,12,11,0,2,5] [] Required := by
  refine splitGap ?_ step359667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359668⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272026 : Forces 13 101 13 [1,3,0,6,10,9,8,0,11,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step184287 : Forces 13 101 12 [1,3,0,6,10,9,8,0,11,0,2,5] [] Required := by
  refine splitGap ?_ step272023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272024⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272025⟩, True.intro⟩, step272026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272027 : Forces 13 101 13 [1,3,0,6,10,9,8,0,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step272028 : Forces 13 101 13 [1,3,12,6,10,9,8,0,0,11,2,5] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step409393 : Forces 13 101 15 [1,3,0,6,10,9,8,12,0,11,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409394 : Forces 13 101 15 [1,3,14,6,10,9,8,12,0,11,2,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step409395 : Forces 13 101 15 [1,3,0,6,10,9,8,12,14,11,2,5] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step359670 : Forces 13 101 14 [1,3,0,6,10,9,8,12,0,11,2,5] [] Required := by
  refine splitGap ?_ step409393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409394⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409395⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272029 : Forces 13 101 13 [1,3,0,6,10,9,8,12,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step359670
  decide +kernel

theorem step272030 : Forces 13 101 13 [1,3,0,6,10,9,8,0,12,11,2,5] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step184288 : Forces 13 101 12 [1,3,0,6,10,9,8,0,0,11,2,5] [] Required := by
  refine splitGap ?_ step272027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272028⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272029⟩, step272030⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115914 : Forces 13 101 11 [1,3,0,6,10,9,8,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step184284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184285⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184286⟩, step184287⟩, step184288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184289 : Forces 13 101 12 [1,3,0,6,0,9,8,10,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step184290 : Forces 13 101 12 [1,3,11,6,0,9,8,10,0,0,2,5] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step184291 : Forces 13 101 12 [1,3,0,6,11,9,8,10,0,0,2,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step272031 : Forces 13 101 13 [1,3,0,6,0,9,8,10,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step272032 : Forces 13 101 13 [1,3,12,6,0,9,8,10,11,0,2,5] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step272033 : Forces 13 101 13 [1,3,0,6,12,9,8,10,11,0,2,5] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step359671 : Forces 13 101 14 [1,3,0,6,0,9,8,10,11,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step359672 : Forces 13 101 14 [1,3,13,6,0,9,8,10,11,12,2,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step359673 : Forces 13 101 14 [1,3,0,6,13,9,8,10,11,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step272034 : Forces 13 101 13 [1,3,0,6,0,9,8,10,11,12,2,5] [] Required := by
  refine splitGap ?_ step359671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359672⟩, True.intro⟩, step359673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184292 : Forces 13 101 12 [1,3,0,6,0,9,8,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step272031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272032⟩, True.intro⟩, step272033⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184293 : Forces 13 101 12 [1,3,0,6,0,9,8,10,0,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step115915 : Forces 13 101 11 [1,3,0,6,0,9,8,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step184289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184290⟩, True.intro⟩, step184291⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184292⟩, step184293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184294 : Forces 13 101 12 [1,3,0,6,0,9,8,0,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step184295 : Forces 13 101 12 [1,3,11,6,0,9,8,0,10,0,2,5] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step184296 : Forces 13 101 12 [1,3,0,6,11,9,8,0,10,0,2,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step272035 : Forces 13 101 13 [1,3,0,6,0,9,8,11,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step272036 : Forces 13 101 13 [1,3,12,6,0,9,8,11,10,0,2,5] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step272037 : Forces 13 101 13 [1,3,0,6,12,9,8,11,10,0,2,5] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step272038 : Forces 13 101 13 [1,3,0,6,0,9,8,11,10,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step184297 : Forces 13 101 12 [1,3,0,6,0,9,8,11,10,0,2,5] [] Required := by
  refine splitGap ?_ step272035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272036⟩, True.intro⟩, step272037⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272039 : Forces 13 101 13 [1,3,0,6,0,9,8,0,10,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step272040 : Forces 13 101 13 [1,3,12,6,0,9,8,0,10,11,2,5] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step272041 : Forces 13 101 13 [1,3,0,6,12,9,8,0,10,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step409396 : Forces 13 101 15 [1,3,0,6,0,9,8,12,10,11,2,5] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step409397 : Forces 13 101 15 [1,3,14,6,0,9,8,12,10,11,2,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step409398 : Forces 13 101 15 [1,3,0,6,14,9,8,12,10,11,2,5] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step359674 : Forces 13 101 14 [1,3,0,6,0,9,8,12,10,11,2,5] [] Required := by
  refine splitGap ?_ step409396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409397⟩, True.intro⟩, step409398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272042 : Forces 13 101 13 [1,3,0,6,0,9,8,12,10,11,2,5] [] Required := by
  refine advance 9 11 ?_ step359674
  decide +kernel

theorem step184298 : Forces 13 101 12 [1,3,0,6,0,9,8,0,10,11,2,5] [] Required := by
  refine splitGap ?_ step272039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272040⟩, True.intro⟩, step272041⟩, True.intro⟩, True.intro⟩, step272042⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115916 : Forces 13 101 11 [1,3,0,6,0,9,8,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step184294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184295⟩, True.intro⟩, step184296⟩, True.intro⟩, True.intro⟩, step184297⟩, True.intro⟩, step184298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115917 : Forces 13 101 11 [1,3,0,6,0,9,8,0,0,10,2,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step62750 : Forces 13 101 10 [1,3,0,6,0,9,8,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step115912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115913⟩, True.intro⟩, step115914⟩, True.intro⟩, True.intro⟩, step115915⟩, step115916⟩, step115917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115918 : Forces 13 101 11 [1,3,0,6,0,0,8,9,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step115919 : Forces 13 101 11 [1,3,10,6,0,0,8,9,0,0,2,5] [] Required := by
  refine priced 3 [(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step184299 : Forces 13 101 12 [1,3,0,6,10,0,8,9,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step184300 : Forces 13 101 12 [1,3,11,6,10,0,8,9,0,0,2,5] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step272043 : Forces 13 101 13 [1,3,0,6,10,11,8,9,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step272044 : Forces 13 101 13 [1,3,12,6,10,11,8,9,0,0,2,5] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step272045 : Forces 13 101 13 [1,3,0,6,10,11,8,9,12,0,2,5] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step272046 : Forces 13 101 13 [1,3,0,6,10,11,8,9,0,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step184301 : Forces 13 101 12 [1,3,0,6,10,11,8,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step272043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272044⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272045⟩, step272046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272047 : Forces 13 101 13 [1,3,0,6,10,0,8,9,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step272048 : Forces 13 101 13 [1,3,12,6,10,0,8,9,11,0,2,5] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step272049 : Forces 13 101 13 [1,3,0,6,10,12,8,9,11,0,2,5] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step272050 : Forces 13 101 13 [1,3,0,6,10,0,8,9,11,12,2,5] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step184302 : Forces 13 101 12 [1,3,0,6,10,0,8,9,11,0,2,5] [] Required := by
  refine splitGap ?_ step272047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272048⟩, True.intro⟩, True.intro⟩, step272049⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272051 : Forces 13 101 13 [1,3,0,6,10,0,8,9,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step272052 : Forces 13 101 13 [1,3,12,6,10,0,8,9,0,11,2,5] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step409399 : Forces 13 101 15 [1,3,0,6,10,12,8,9,0,11,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409400 : Forces 13 101 15 [1,3,14,6,10,12,8,9,0,11,2,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step409401 : Forces 13 101 15 [1,3,0,6,10,12,8,9,14,11,2,5] [] Required := by
  refine collision 3 7 7 11 36 ?_
  decide +kernel

theorem step359675 : Forces 13 101 14 [1,3,0,6,10,12,8,9,0,11,2,5] [] Required := by
  refine splitGap ?_ step409399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409400⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409401⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272053 : Forces 13 101 13 [1,3,0,6,10,12,8,9,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step359675
  decide +kernel

theorem step409402 : Forces 13 101 15 [1,3,0,6,10,0,8,9,12,11,2,5] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step409403 : Forces 13 101 15 [1,3,14,6,10,0,8,9,12,11,2,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step409404 : Forces 13 101 15 [1,3,0,6,10,14,8,9,12,11,2,5] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step359676 : Forces 13 101 14 [1,3,0,6,10,0,8,9,12,11,2,5] [] Required := by
  refine splitGap ?_ step409402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409403⟩, True.intro⟩, True.intro⟩, step409404⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272054 : Forces 13 101 13 [1,3,0,6,10,0,8,9,12,11,2,5] [] Required := by
  refine advance 9 11 ?_ step359676
  decide +kernel

theorem step184303 : Forces 13 101 12 [1,3,0,6,10,0,8,9,0,11,2,5] [] Required := by
  refine splitGap ?_ step272051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272052⟩, True.intro⟩, True.intro⟩, step272053⟩, True.intro⟩, True.intro⟩, step272054⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115920 : Forces 13 101 11 [1,3,0,6,10,0,8,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step184299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184300⟩, True.intro⟩, True.intro⟩, step184301⟩, True.intro⟩, True.intro⟩, step184302⟩, step184303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184304 : Forces 13 101 12 [1,3,0,6,0,10,8,9,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step184305 : Forces 13 101 12 [1,3,11,6,0,10,8,9,0,0,2,5] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step184306 : Forces 13 101 12 [1,3,0,6,11,10,8,9,0,0,2,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step272055 : Forces 13 101 13 [1,3,0,6,0,10,8,9,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step272056 : Forces 13 101 13 [1,3,12,6,0,10,8,9,11,0,2,5] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step272057 : Forces 13 101 13 [1,3,0,6,12,10,8,9,11,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step359677 : Forces 13 101 14 [1,3,0,6,0,10,8,9,11,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step359678 : Forces 13 101 14 [1,3,13,6,0,10,8,9,11,12,2,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step359679 : Forces 13 101 14 [1,3,0,6,13,10,8,9,11,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step272058 : Forces 13 101 13 [1,3,0,6,0,10,8,9,11,12,2,5] [] Required := by
  refine splitGap ?_ step359677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359678⟩, True.intro⟩, step359679⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184307 : Forces 13 101 12 [1,3,0,6,0,10,8,9,11,0,2,5] [] Required := by
  refine splitGap ?_ step272055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272056⟩, True.intro⟩, step272057⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184308 : Forces 13 101 12 [1,3,0,6,0,10,8,9,0,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step115921 : Forces 13 101 11 [1,3,0,6,0,10,8,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step184304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184305⟩, True.intro⟩, step184306⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184307⟩, step184308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184309 : Forces 13 101 12 [1,3,0,6,0,0,8,9,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step184310 : Forces 13 101 12 [1,3,11,6,0,0,8,9,10,0,2,5] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step184311 : Forces 13 101 12 [1,3,0,6,11,0,8,9,10,0,2,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step184312 : Forces 13 101 12 [1,3,0,6,0,11,8,9,10,0,2,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step184313 : Forces 13 101 12 [1,3,0,6,0,0,8,9,10,11,2,5] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step115922 : Forces 13 101 11 [1,3,0,6,0,0,8,9,10,0,2,5] [] Required := by
  refine splitGap ?_ step184309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184310⟩, True.intro⟩, step184311⟩, step184312⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115923 : Forces 13 101 11 [1,3,0,6,0,0,8,9,0,10,2,5] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step62751 : Forces 13 101 10 [1,3,0,6,0,0,8,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step115918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115919⟩, True.intro⟩, step115920⟩, step115921⟩, True.intro⟩, True.intro⟩, step115922⟩, step115923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115924 : Forces 13 101 11 [1,3,0,6,0,0,8,0,9,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step115925 : Forces 13 101 11 [1,3,10,6,0,0,8,0,9,0,2,5] [] Required := by
  refine priced 9998 [(1111,p 0x1931492a4a0e4cf18a40a51852882942),(370,p 0x3262924c941c79a2948),(741,p 0x8420318c)] ?_
  decide +kernel

theorem step184314 : Forces 13 101 12 [1,3,0,6,10,0,8,0,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step184315 : Forces 13 101 12 [1,3,11,6,10,0,8,0,9,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step272059 : Forces 13 101 13 [1,3,0,6,10,11,8,0,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step272060 : Forces 13 101 13 [1,3,12,6,10,11,8,0,9,0,2,5] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step272061 : Forces 13 101 13 [1,3,0,6,10,11,8,12,9,0,2,5] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step272062 : Forces 13 101 13 [1,3,0,6,10,11,8,0,9,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step184316 : Forces 13 101 12 [1,3,0,6,10,11,8,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step272059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272060⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272061⟩, True.intro⟩, step272062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272063 : Forces 13 101 13 [1,3,0,6,10,0,8,11,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step272064 : Forces 13 101 13 [1,3,12,6,10,0,8,11,9,0,2,5] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step272065 : Forces 13 101 13 [1,3,0,6,10,12,8,11,9,0,2,5] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step272066 : Forces 13 101 13 [1,3,0,6,10,0,8,11,9,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step184317 : Forces 13 101 12 [1,3,0,6,10,0,8,11,9,0,2,5] [] Required := by
  refine splitGap ?_ step272063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272064⟩, True.intro⟩, True.intro⟩, step272065⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272067 : Forces 13 101 13 [1,3,0,6,10,0,8,0,9,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step272068 : Forces 13 101 13 [1,3,12,6,10,0,8,0,9,11,2,5] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step272069 : Forces 13 101 13 [1,3,0,6,10,12,8,0,9,11,2,5] [] Required := by
  refine collision 4 6 8 11 22 ?_
  decide +kernel

theorem step272070 : Forces 13 101 13 [1,3,0,6,10,0,8,12,9,11,2,5] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step184318 : Forces 13 101 12 [1,3,0,6,10,0,8,0,9,11,2,5] [] Required := by
  refine splitGap ?_ step272067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272068⟩, True.intro⟩, True.intro⟩, step272069⟩, True.intro⟩, step272070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115926 : Forces 13 101 11 [1,3,0,6,10,0,8,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step184314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184315⟩, True.intro⟩, True.intro⟩, step184316⟩, True.intro⟩, step184317⟩, True.intro⟩, step184318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184319 : Forces 13 101 12 [1,3,0,6,0,10,8,0,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step184320 : Forces 13 101 12 [1,3,11,6,0,10,8,0,9,0,2,5] [] Required := by
  refine priced 3 [(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step272071 : Forces 13 101 13 [1,3,0,6,11,10,8,0,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step272072 : Forces 13 101 13 [1,3,12,6,11,10,8,0,9,0,2,5] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step272073 : Forces 13 101 13 [1,3,0,6,11,10,8,12,9,0,2,5] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step272074 : Forces 13 101 13 [1,3,0,6,11,10,8,0,9,12,2,5] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step184321 : Forces 13 101 12 [1,3,0,6,11,10,8,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step272071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272073⟩, True.intro⟩, step272074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272075 : Forces 13 101 13 [1,3,0,6,0,10,8,11,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step272076 : Forces 13 101 13 [1,3,12,6,0,10,8,11,9,0,2,5] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step272077 : Forces 13 101 13 [1,3,0,6,12,10,8,11,9,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step272078 : Forces 13 101 13 [1,3,0,6,0,10,8,11,9,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step184322 : Forces 13 101 12 [1,3,0,6,0,10,8,11,9,0,2,5] [] Required := by
  refine splitGap ?_ step272075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272076⟩, True.intro⟩, step272077⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184323 : Forces 13 101 12 [1,3,0,6,0,10,8,0,9,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step115927 : Forces 13 101 11 [1,3,0,6,0,10,8,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step184319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184320⟩, True.intro⟩, step184321⟩, True.intro⟩, True.intro⟩, step184322⟩, True.intro⟩, step184323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184324 : Forces 13 101 12 [1,3,0,6,0,0,8,10,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step184325 : Forces 13 101 12 [1,3,11,6,0,0,8,10,9,0,2,5] [] Required := by
  refine priced 3 [(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step272079 : Forces 13 101 13 [1,3,0,6,11,0,8,10,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step272080 : Forces 13 101 13 [1,3,12,6,11,0,8,10,9,0,2,5] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step359680 : Forces 13 101 14 [1,3,0,6,11,12,8,10,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359681 : Forces 13 101 14 [1,3,13,6,11,12,8,10,9,0,2,5] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step359682 : Forces 13 101 14 [1,3,0,6,11,12,8,10,9,13,2,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step272081 : Forces 13 101 13 [1,3,0,6,11,12,8,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step359680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359681⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272082 : Forces 13 101 13 [1,3,0,6,11,0,8,10,9,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step184326 : Forces 13 101 12 [1,3,0,6,11,0,8,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step272079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272080⟩, True.intro⟩, True.intro⟩, step272081⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184327 : Forces 13 101 12 [1,3,0,6,0,11,8,10,9,0,2,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step184328 : Forces 13 101 12 [1,3,0,6,0,0,8,10,9,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step115928 : Forces 13 101 11 [1,3,0,6,0,0,8,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step184324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184325⟩, True.intro⟩, step184326⟩, step184327⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184329 : Forces 13 101 12 [1,3,0,6,0,0,8,0,9,10,2,5] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step184330 : Forces 13 101 12 [1,3,11,6,0,0,8,0,9,10,2,5] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step184331 : Forces 13 101 12 [1,3,0,6,11,0,8,0,9,10,2,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step184332 : Forces 13 101 12 [1,3,0,6,0,11,8,0,9,10,2,5] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step184333 : Forces 13 101 12 [1,3,0,6,0,0,8,11,9,10,2,5] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step115929 : Forces 13 101 11 [1,3,0,6,0,0,8,0,9,10,2,5] [] Required := by
  refine splitGap ?_ step184329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184330⟩, True.intro⟩, step184331⟩, step184332⟩, True.intro⟩, step184333⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62752 : Forces 13 101 10 [1,3,0,6,0,0,8,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step115924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115925⟩, True.intro⟩, step115926⟩, step115927⟩, True.intro⟩, step115928⟩, True.intro⟩, step115929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115930 : Forces 13 101 11 [1,3,0,6,0,0,8,0,0,9,2,5] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step115931 : Forces 13 101 11 [1,3,10,6,0,0,8,0,0,9,2,5] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step115932 : Forces 13 101 11 [1,3,0,6,10,0,8,0,0,9,2,5] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step272083 : Forces 13 101 13 [1,3,0,6,0,10,8,0,0,9,2,5] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step272084 : Forces 13 101 13 [1,3,12,6,0,10,8,0,0,9,2,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step272085 : Forces 13 101 13 [1,3,0,6,12,10,8,0,0,9,2,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step359683 : Forces 13 101 14 [1,3,0,6,0,10,8,12,0,9,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step359684 : Forces 13 101 14 [1,3,13,6,0,10,8,12,0,9,2,5] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step409405 : Forces 13 101 15 [1,3,0,6,13,10,8,12,0,9,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409406 : Forces 13 101 15 [1,3,14,6,13,10,8,12,0,9,2,5] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step409407 : Forces 13 101 15 [1,3,0,6,13,10,8,12,14,9,2,5] [] Required := by
  refine collision 5 8 8 12 30 ?_
  decide +kernel

theorem step359685 : Forces 13 101 14 [1,3,0,6,13,10,8,12,0,9,2,5] [] Required := by
  refine splitGap ?_ step409405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409407⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409408 : Forces 13 101 15 [1,3,0,6,0,10,8,12,13,9,2,5] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step409409 : Forces 13 101 15 [1,3,14,6,0,10,8,12,13,9,2,5] [] Required := by
  refine collision 0 4 8 11 24 ?_
  decide +kernel

theorem step409410 : Forces 13 101 15 [1,3,0,6,14,10,8,12,13,9,2,5] [] Required := by
  refine collision 4 6 8 11 24 ?_
  decide +kernel

theorem step359686 : Forces 13 101 14 [1,3,0,6,0,10,8,12,13,9,2,5] [] Required := by
  refine splitGap ?_ step409408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409409⟩, True.intro⟩, step409410⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272086 : Forces 13 101 13 [1,3,0,6,0,10,8,12,0,9,2,5] [] Required := by
  refine splitGap ?_ step359683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359684⟩, True.intro⟩, step359685⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359686⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359687 : Forces 13 101 14 [1,3,0,6,0,10,8,0,12,9,2,5] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step359688 : Forces 13 101 14 [1,3,13,6,0,10,8,0,12,9,2,5] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step359689 : Forces 13 101 14 [1,3,0,6,13,10,8,0,12,9,2,5] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step359690 : Forces 13 101 14 [1,3,0,6,0,10,8,13,12,9,2,5] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step272087 : Forces 13 101 13 [1,3,0,6,0,10,8,0,12,9,2,5] [] Required := by
  refine splitGap ?_ step359687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359688⟩, True.intro⟩, step359689⟩, True.intro⟩, True.intro⟩, step359690⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184334 : Forces 13 101 12 [1,3,0,6,0,10,8,0,0,9,2,5] [] Required := by
  refine splitGap ?_ step272083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272084⟩, True.intro⟩, step272085⟩, True.intro⟩, True.intro⟩, step272086⟩, step272087⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115933 : Forces 13 101 11 [1,3,0,6,0,10,8,0,0,9,2,5] [] Required := by
  refine advance 9 11 ?_ step184334
  decide +kernel

theorem step272088 : Forces 13 101 13 [1,3,0,6,0,0,8,10,0,9,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step272089 : Forces 13 101 13 [1,3,12,6,0,0,8,10,0,9,2,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step272090 : Forces 13 101 13 [1,3,0,6,12,0,8,10,0,9,2,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step359691 : Forces 13 101 14 [1,3,0,6,0,12,8,10,0,9,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step359692 : Forces 13 101 14 [1,3,13,6,0,12,8,10,0,9,2,5] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step409411 : Forces 13 101 15 [1,3,0,6,13,12,8,10,0,9,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409412 : Forces 13 101 15 [1,3,14,6,13,12,8,10,0,9,2,5] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step409413 : Forces 13 101 15 [1,3,0,6,13,12,8,10,14,9,2,5] [] Required := by
  refine collision 5 8 8 12 30 ?_
  decide +kernel

theorem step359693 : Forces 13 101 14 [1,3,0,6,13,12,8,10,0,9,2,5] [] Required := by
  refine splitGap ?_ step409411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409412⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409413⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409414 : Forces 13 101 15 [1,3,0,6,0,12,8,10,13,9,2,5] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step409415 : Forces 13 101 15 [1,3,14,6,0,12,8,10,13,9,2,5] [] Required := by
  refine collision 0 4 8 11 24 ?_
  decide +kernel

theorem step409416 : Forces 13 101 15 [1,3,0,6,14,12,8,10,13,9,2,5] [] Required := by
  refine collision 4 7 7 11 34 ?_
  decide +kernel

theorem step359694 : Forces 13 101 14 [1,3,0,6,0,12,8,10,13,9,2,5] [] Required := by
  refine splitGap ?_ step409414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409415⟩, True.intro⟩, step409416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272091 : Forces 13 101 13 [1,3,0,6,0,12,8,10,0,9,2,5] [] Required := by
  refine splitGap ?_ step359691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359692⟩, True.intro⟩, step359693⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359694⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272092 : Forces 13 101 13 [1,3,0,6,0,0,8,10,12,9,2,5] [] Required := by
  refine priced 6 [(1,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step184335 : Forces 13 101 12 [1,3,0,6,0,0,8,10,0,9,2,5] [] Required := by
  refine splitGap ?_ step272088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272089⟩, True.intro⟩, step272090⟩, step272091⟩, True.intro⟩, True.intro⟩, step272092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115934 : Forces 13 101 11 [1,3,0,6,0,0,8,10,0,9,2,5] [] Required := by
  refine advance 9 11 ?_ step184335
  decide +kernel

theorem step115935 : Forces 13 101 11 [1,3,0,6,0,0,8,0,10,9,2,5] [] Required := by
  refine priced 10002 [(1667,p 0x4c841c79a294824418820c2),(5000,p 0x21081a294a)] ?_
  decide +kernel

theorem step62753 : Forces 13 101 10 [1,3,0,6,0,0,8,0,0,9,2,5] [] Required := by
  refine splitGap ?_ step115930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115931⟩, True.intro⟩, step115932⟩, step115933⟩, True.intro⟩, step115934⟩, step115935⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29496 : Forces 13 101 9 [1,3,0,6,0,0,8,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step62747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62748⟩, True.intro⟩, step62749⟩, step62750⟩, True.intro⟩, step62751⟩, step62752⟩, step62753⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
