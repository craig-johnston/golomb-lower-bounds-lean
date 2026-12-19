import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37803 : Forces 13 101 9 [1,4,0,7,0,0,3,6,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c9a239482c518828c2),(1,p 0xcb2c92940949c89e314824418820c2),(1,p 0x6594c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step37804 : Forces 13 101 9 [1,4,8,7,0,0,3,6,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x1965925281293913c52902946),(1,p 0x1965525281293913c52902946)] ?_
  decide +kernel

theorem step37805 : Forces 13 101 9 [1,4,0,7,8,0,3,6,0,0,0,2] [] Required := by
  refine priced 10000 [(278,p 0x65964c4a05a4e4c831441882c518828c2),(555,p 0x65964a4a0524e44831441882c518828c2),(278,p 0x65964a4a0524e44831439882c518828c2),(278,p 0x325294),(1944,p 0x5ad6)] ?_
  decide +kernel

theorem step37806 : Forces 13 101 9 [1,4,0,7,0,8,3,6,0,0,0,2] [] Required := by
  refine priced 10000 [(526,p 0x65964a4a0524e25262239482c418820c2),(263,p 0x65954a4a04a4e252622394824418820c2),(790,p 0x32caa4a5025271e314824418820c2),(526,p 0xcaa4a52),(790,p 0x325294)] ?_
  decide +kernel

theorem step37807 : Forces 13 101 9 [1,4,0,7,0,0,3,6,8,0,0,2] [] Required := by
  refine priced 9999 [(474,p 0x659314918a40c51caa6414834518828c2),(219,p 0x659314918a40c51c9a239482c518828c2),(110,p 0x32c94a48a52099a294824418820c2),(657,p 0x64a528796294824318818c2),(1314,p 0x5ad6)] ?_
  decide +kernel

theorem step139941 : Forces 13 101 11 [1,4,0,7,0,0,3,6,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step139942 : Forces 13 101 11 [1,4,10,7,0,0,3,6,0,8,0,2] [] Required := by
  refine priced 10002 [(556,p 0x3262d464a4a0524e4d11ca40a51852882942),(833,p 0x64c5a8a92940949c89a2948),(833,p 0x3262d44c94a07962948)] ?_
  decide +kernel

theorem step139943 : Forces 13 101 11 [1,4,0,7,10,0,3,6,0,8,0,2] [] Required := by
  refine priced 10000 [(556,p 0x3262d464b4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step217316 : Forces 13 101 12 [1,4,0,7,0,10,3,6,0,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step217317 : Forces 13 101 12 [1,4,11,7,0,10,3,6,0,8,0,2] [] Required := by
  refine priced 10002 [(938,p 0x3262d454a4a04a4e2526223948),(312,p 0xc98b51525281a2948),(937,p 0x3262d45494a0314a),(313,p 0x3262d44c94a0314a)] ?_
  decide +kernel

theorem step217318 : Forces 13 101 12 [1,4,0,7,11,10,3,6,0,8,0,2] [] Required := by
  refine priced 10008 [(333,p 0x19316a326250312718930a494524844818840c2),(223,p 0xc98b519312818938a4984a4a44818840c2)] ?_
  decide +kernel

theorem step217319 : Forces 13 101 12 [1,4,0,7,0,10,3,6,11,8,0,2] [] Required := by
  refine collision 5 8 8 10 19 ?_
  decide +kernel

theorem step217320 : Forces 13 101 12 [1,4,0,7,0,10,3,6,0,8,11,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step139944 : Forces 13 101 11 [1,4,0,7,0,10,3,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step217316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217317⟩, True.intro⟩, step217318⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217319⟩, True.intro⟩, step217320⟩, True.intro⟩
  decide +kernel

theorem step139945 : Forces 13 101 11 [1,4,0,7,0,0,3,6,10,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step217321 : Forces 13 101 12 [1,4,0,7,0,0,3,6,0,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step217322 : Forces 13 101 12 [1,4,11,7,0,0,3,6,0,8,10,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step217323 : Forces 13 101 12 [1,4,0,7,11,0,3,6,0,8,10,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step217324 : Forces 13 101 12 [1,4,0,7,0,11,3,6,0,8,10,2] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step217325 : Forces 13 101 12 [1,4,0,7,0,0,3,6,11,8,10,2] [] Required := by
  refine collision 6 9 9 12 20 ?_
  decide +kernel

theorem step139946 : Forces 13 101 11 [1,4,0,7,0,0,3,6,0,8,10,2] [] Required := by
  refine splitGap ?_ step217321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217322⟩, True.intro⟩, step217323⟩, step217324⟩, True.intro⟩, True.intro⟩, step217325⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79471 : Forces 13 101 10 [1,4,0,7,0,0,3,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step139941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139942⟩, True.intro⟩, step139943⟩, step139944⟩, True.intro⟩, True.intro⟩, step139945⟩, True.intro⟩, step139946⟩, True.intro⟩
  decide +kernel

theorem step37808 : Forces 13 101 9 [1,4,0,7,0,0,3,6,0,8,0,2] [] Required := by
  refine advance 6 8 ?_ step79471
  decide +kernel

theorem step217326 : Forces 13 101 12 [1,4,0,7,0,0,3,6,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step217327 : Forces 13 101 12 [1,4,11,7,0,0,3,6,0,0,8,2] [] Required := by
  refine priced 11 [(1,p 0x32a92940949c89e2948),(1,p 0x32a92940949c8962948),(1,p 0x32992940949c8962948)] ?_
  decide +kernel

theorem step310286 : Forces 13 101 13 [1,4,0,7,11,0,3,6,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step381857 : Forces 13 101 14 [1,4,12,7,11,0,3,6,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step381858 : Forces 13 101 14 [1,4,12,7,11,13,3,6,0,0,8,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step381859 : Forces 13 101 14 [1,4,12,7,11,0,3,6,13,0,8,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step381860 : Forces 13 101 14 [1,4,12,7,11,0,3,6,0,13,8,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step310287 : Forces 13 101 13 [1,4,12,7,11,0,3,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step381857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381858⟩, True.intro⟩, True.intro⟩, step381859⟩, step381860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381861 : Forces 13 101 14 [1,4,0,7,11,12,3,6,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step381862 : Forces 13 101 14 [1,4,13,7,11,12,3,6,0,0,8,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step381863 : Forces 13 101 14 [1,4,0,7,11,12,3,6,13,0,8,2] [] Required := by
  refine priced 10000 [(278,p 0xc98a48c520628e2c518828c2),(833,p 0xc98a48a520528e2c518828c2)] ?_
  decide +kernel

theorem step381864 : Forces 13 101 14 [1,4,0,7,11,12,3,6,0,13,8,2] [] Required := by
  refine collision 4 6 9 12 23 ?_
  decide +kernel

theorem step310288 : Forces 13 101 13 [1,4,0,7,11,12,3,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step381861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381862⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381863⟩, step381864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310289 : Forces 13 101 13 [1,4,0,7,11,0,3,6,12,0,8,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step381865 : Forces 13 101 14 [1,4,0,7,11,0,3,6,0,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step381866 : Forces 13 101 14 [1,4,13,7,11,0,3,6,0,12,8,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step381867 : Forces 13 101 14 [1,4,0,7,11,13,3,6,0,12,8,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step381868 : Forces 13 101 14 [1,4,0,7,11,0,3,6,13,12,8,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step310290 : Forces 13 101 13 [1,4,0,7,11,0,3,6,0,12,8,2] [] Required := by
  refine splitGap ?_ step381865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381866⟩, True.intro⟩, True.intro⟩, step381867⟩, True.intro⟩, True.intro⟩, step381868⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217328 : Forces 13 101 12 [1,4,0,7,11,0,3,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step310286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310287⟩, True.intro⟩, True.intro⟩, step310288⟩, True.intro⟩, True.intro⟩, step310289⟩, step310290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310291 : Forces 13 101 13 [1,4,0,7,0,11,3,6,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step310292 : Forces 13 101 13 [1,4,12,7,0,11,3,6,0,0,8,2] [] Required := by
  refine priced 11 [(1,p 0xca64a5025271e2948),(1,p 0xca64a5025271a2948),(1,p 0xca64a502527162948),(1,p 0x5d32528162948)] ?_
  decide +kernel

theorem step381869 : Forces 13 101 14 [1,4,0,7,12,11,3,6,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step381870 : Forces 13 101 14 [1,4,13,7,12,11,3,6,0,0,8,2] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step381871 : Forces 13 101 14 [1,4,0,7,12,11,3,6,13,0,8,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step381872 : Forces 13 101 14 [1,4,0,7,12,11,3,6,0,13,8,2] [] Required := by
  refine collision 4 6 9 12 23 ?_
  decide +kernel

theorem step310293 : Forces 13 101 13 [1,4,0,7,12,11,3,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step381869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381870⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381871⟩, step381872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381873 : Forces 13 101 14 [1,4,0,7,0,11,3,6,12,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step381874 : Forces 13 101 14 [1,4,13,7,0,11,3,6,12,0,8,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step381875 : Forces 13 101 14 [1,4,0,7,13,11,3,6,12,0,8,2] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step381876 : Forces 13 101 14 [1,4,0,7,0,11,3,6,12,13,8,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step310294 : Forces 13 101 13 [1,4,0,7,0,11,3,6,12,0,8,2] [] Required := by
  refine splitGap ?_ step381873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381874⟩, True.intro⟩, step381875⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310295 : Forces 13 101 13 [1,4,0,7,0,11,3,6,0,12,8,2] [] Required := by
  refine collision 5 8 9 11 20 ?_
  decide +kernel

theorem step217329 : Forces 13 101 12 [1,4,0,7,0,11,3,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step310291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310292⟩, True.intro⟩, step310293⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310294⟩, step310295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310296 : Forces 13 101 13 [1,4,0,7,0,0,3,6,11,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step310297 : Forces 13 101 13 [1,4,12,7,0,0,3,6,11,0,8,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step381877 : Forces 13 101 14 [1,4,0,7,12,0,3,6,11,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step381878 : Forces 13 101 14 [1,4,13,7,12,0,3,6,11,0,8,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step420923 : Forces 13 101 15 [1,4,0,7,12,13,3,6,11,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step420924 : Forces 13 101 15 [1,4,14,7,12,13,3,6,11,0,8,2] [] Required := by
  refine collision 2 5 5 9 33 ?_
  decide +kernel

theorem step420925 : Forces 13 101 15 [1,4,0,7,12,13,3,6,11,14,8,2] [] Required := by
  refine collision 5 8 9 11 22 ?_
  decide +kernel

theorem step381879 : Forces 13 101 14 [1,4,0,7,12,13,3,6,11,0,8,2] [] Required := by
  refine splitGap ?_ step420923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420924⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381880 : Forces 13 101 14 [1,4,0,7,12,0,3,6,11,13,8,2] [] Required := by
  refine priced 100 [(1,p 0x4c831441883c718828c2),(8,p 0x4c831439882c518828c2),(1,p 0x44831439882c518828c2),(1,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step310298 : Forces 13 101 13 [1,4,0,7,12,0,3,6,11,0,8,2] [] Required := by
  refine splitGap ?_ step381877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381878⟩, True.intro⟩, True.intro⟩, step381879⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381881 : Forces 13 101 14 [1,4,0,7,0,12,3,6,11,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step381882 : Forces 13 101 14 [1,4,13,7,0,12,3,6,11,0,8,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step381883 : Forces 13 101 14 [1,4,0,7,13,12,3,6,11,0,8,2] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step381884 : Forces 13 101 14 [1,4,0,7,0,12,3,6,11,13,8,2] [] Required := by
  refine collision 5 8 9 11 21 ?_
  decide +kernel

theorem step310299 : Forces 13 101 13 [1,4,0,7,0,12,3,6,11,0,8,2] [] Required := by
  refine splitGap ?_ step381881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381882⟩, True.intro⟩, step381883⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310300 : Forces 13 101 13 [1,4,0,7,0,0,3,6,11,12,8,2] [] Required := by
  refine collision 6 9 9 11 20 ?_
  decide +kernel

theorem step217330 : Forces 13 101 12 [1,4,0,7,0,0,3,6,11,0,8,2] [] Required := by
  refine splitGap ?_ step310296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310297⟩, True.intro⟩, step310298⟩, step310299⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310301 : Forces 13 101 13 [1,4,0,7,0,0,3,6,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step310302 : Forces 13 101 13 [1,4,12,7,0,0,3,6,0,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step310303 : Forces 13 101 13 [1,4,0,7,12,0,3,6,0,11,8,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step310304 : Forces 13 101 13 [1,4,0,7,0,12,3,6,0,11,8,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step310305 : Forces 13 101 13 [1,4,0,7,0,0,3,6,12,11,8,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step217331 : Forces 13 101 12 [1,4,0,7,0,0,3,6,0,11,8,2] [] Required := by
  refine splitGap ?_ step310301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310302⟩, True.intro⟩, step310303⟩, step310304⟩, True.intro⟩, True.intro⟩, step310305⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139947 : Forces 13 101 11 [1,4,0,7,0,0,3,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step217326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217327⟩, True.intro⟩, step217328⟩, step217329⟩, True.intro⟩, True.intro⟩, step217330⟩, step217331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79472 : Forces 13 101 10 [1,4,0,7,0,0,3,6,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step139947
  decide +kernel

theorem step37809 : Forces 13 101 9 [1,4,0,7,0,0,3,6,0,0,8,2] [] Required := by
  refine advance 6 8 ?_ step79472
  decide +kernel

theorem step16940 : Forces 13 101 8 [1,4,0,7,0,0,3,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step37803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37804⟩, True.intro⟩, step37805⟩, step37806⟩, True.intro⟩, True.intro⟩, step37807⟩, step37808⟩, step37809⟩, True.intro⟩
  decide +kernel

theorem step37810 : Forces 13 101 9 [1,4,0,0,7,0,3,6,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step37811 : Forces 13 101 9 [1,4,8,0,7,0,3,6,0,0,0,2] [] Required := by
  refine priced 8 [(1,p 0x65954a4a0524e44831458a41842082102),(2,p 0x32a9294863182108)] ?_
  decide +kernel

theorem step37812 : Forces 13 101 9 [1,4,0,8,7,0,3,6,0,0,0,2] [] Required := by
  refine priced 10000 [(278,p 0x65964c4a05a4e4c831441882c518828c2),(555,p 0x65964a4a0524e44831441882c518828c2),(278,p 0x65964a4a0524e44831439882c518828c2),(278,p 0x325294),(1944,p 0x5ad6)] ?_
  decide +kernel

theorem step37813 : Forces 13 101 9 [1,4,0,0,7,8,3,6,0,0,0,2] [] Required := by
  refine priced 9999 [(1333,p 0x32cae5250252712930f24418820c2),(667,p 0x32c9294891c318818c2)] ?_
  decide +kernel

theorem step37814 : Forces 13 101 9 [1,4,0,0,7,0,3,6,8,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x659314918a40c51c992629134518828c2),(834,p 0xc5ac18c6)] ?_
  decide +kernel

theorem step139948 : Forces 13 101 11 [1,4,0,0,7,0,3,6,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step217332 : Forces 13 101 12 [1,4,10,0,7,0,3,6,0,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step217333 : Forces 13 101 12 [1,4,10,11,7,0,3,6,0,8,0,2] [] Required := by
  refine priced 9998 [(345,p 0x3262d464a4a0524e4483143988),(689,p 0x3262d464a4a0524e4483143188),(345,p 0x3262d454a4a04a4e4483143188)] ?_
  decide +kernel

theorem step217334 : Forces 13 101 12 [1,4,10,0,7,11,3,6,0,8,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step217335 : Forces 13 101 12 [1,4,10,0,7,0,3,6,11,8,0,2] [] Required := by
  refine priced 20 [(1,p 0x19316a18b48c5a062ce54931478a41852082902),(1,p 0xc98b50c5a462d04c831478a41852082902)] ?_
  decide +kernel

theorem step310306 : Forces 13 101 13 [1,4,10,0,7,0,3,6,0,8,11,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step310307 : Forces 13 101 13 [1,4,10,12,7,0,3,6,0,8,11,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step310308 : Forces 13 101 13 [1,4,10,0,7,12,3,6,0,8,11,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step310309 : Forces 13 101 13 [1,4,10,0,7,0,3,6,12,8,11,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step217336 : Forces 13 101 12 [1,4,10,0,7,0,3,6,0,8,11,2] [] Required := by
  refine splitGap ?_ step310306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step310307⟩, True.intro⟩, step310308⟩, True.intro⟩, True.intro⟩, step310309⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139949 : Forces 13 101 11 [1,4,10,0,7,0,3,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step217332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step217333⟩, True.intro⟩, step217334⟩, True.intro⟩, True.intro⟩, step217335⟩, True.intro⟩, step217336⟩, True.intro⟩
  decide +kernel

theorem step139950 : Forces 13 101 11 [1,4,0,10,7,0,3,6,0,8,0,2] [] Required := by
  refine priced 10000 [(556,p 0x3262d464b4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step139951 : Forces 13 101 11 [1,4,0,0,7,10,3,6,0,8,0,2] [] Required := by
  refine priced 9994 [(120,p 0x3262d464c4a0624e312618929544818840c2),(121,p 0x3262d464c4a0624e312618929544718838c2),(120,p 0x3262d464c4a0624e292614929344718838c2),(1326,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step139952 : Forces 13 101 11 [1,4,0,0,7,0,3,6,10,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step217337 : Forces 13 101 12 [1,4,0,0,7,0,3,6,0,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step381885 : Forces 13 101 14 [1,4,11,0,7,0,3,6,0,8,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step381886 : Forces 13 101 14 [1,4,11,13,7,0,3,6,0,8,10,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step381887 : Forces 13 101 14 [1,4,11,0,7,13,3,6,0,8,10,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step381888 : Forces 13 101 14 [1,4,11,0,7,0,3,6,13,8,10,2] [] Required := by
  refine priced 11 [(1,p 0x4c831478a41852082902),(1,p 0x73182108)] ?_
  decide +kernel

theorem step310310 : Forces 13 101 13 [1,4,11,0,7,0,3,6,0,8,10,2] [] Required := by
  refine splitGap ?_ step381885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381886⟩, True.intro⟩, step381887⟩, True.intro⟩, True.intro⟩, step381888⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217338 : Forces 13 101 12 [1,4,11,0,7,0,3,6,0,8,10,2] [] Required := by
  refine advance 10 12 ?_ step310310
  decide +kernel

theorem step217339 : Forces 13 101 12 [1,4,0,11,7,0,3,6,0,8,10,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step217340 : Forces 13 101 12 [1,4,0,0,7,11,3,6,0,8,10,2] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step217341 : Forces 13 101 12 [1,4,0,0,7,0,3,6,11,8,10,2] [] Required := by
  refine collision 6 9 9 12 20 ?_
  decide +kernel

theorem step139953 : Forces 13 101 11 [1,4,0,0,7,0,3,6,0,8,10,2] [] Required := by
  refine splitGap ?_ step217337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217338⟩, step217339⟩, True.intro⟩, step217340⟩, True.intro⟩, True.intro⟩, step217341⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79473 : Forces 13 101 10 [1,4,0,0,7,0,3,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step139948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139949⟩, step139950⟩, True.intro⟩, step139951⟩, True.intro⟩, True.intro⟩, step139952⟩, True.intro⟩, step139953⟩, True.intro⟩
  decide +kernel

theorem step37815 : Forces 13 101 9 [1,4,0,0,7,0,3,6,0,8,0,2] [] Required := by
  refine advance 6 8 ?_ step79473
  decide +kernel

theorem step217342 : Forces 13 101 12 [1,4,0,0,7,0,3,6,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step310311 : Forces 13 101 13 [1,4,11,0,7,0,3,6,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step381889 : Forces 13 101 14 [1,4,11,12,7,0,3,6,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step381890 : Forces 13 101 14 [1,4,11,12,7,13,3,6,0,0,8,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step381891 : Forces 13 101 14 [1,4,11,12,7,0,3,6,13,0,8,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step381892 : Forces 13 101 14 [1,4,11,12,7,0,3,6,0,13,8,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step310312 : Forces 13 101 13 [1,4,11,12,7,0,3,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step381889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381890⟩, True.intro⟩, True.intro⟩, step381891⟩, step381892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310313 : Forces 13 101 13 [1,4,11,0,7,12,3,6,0,0,8,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step381893 : Forces 13 101 14 [1,4,11,0,7,0,3,6,12,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step420926 : Forces 13 101 15 [1,4,11,13,7,0,3,6,12,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step420927 : Forces 13 101 15 [1,4,11,13,7,14,3,6,12,0,8,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step420928 : Forces 13 101 15 [1,4,11,13,7,0,3,6,12,14,8,2] [] Required := by
  refine collision 2 4 9 12 24 ?_
  decide +kernel

theorem step381894 : Forces 13 101 14 [1,4,11,13,7,0,3,6,12,0,8,2] [] Required := by
  refine splitGap ?_ step420926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420927⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381895 : Forces 13 101 14 [1,4,11,0,7,13,3,6,12,0,8,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step381896 : Forces 13 101 14 [1,4,11,0,7,0,3,6,12,13,8,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step310314 : Forces 13 101 13 [1,4,11,0,7,0,3,6,12,0,8,2] [] Required := by
  refine splitGap ?_ step381893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381894⟩, True.intro⟩, step381895⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381897 : Forces 13 101 14 [1,4,11,0,7,0,3,6,0,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step381898 : Forces 13 101 14 [1,4,11,13,7,0,3,6,0,12,8,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step381899 : Forces 13 101 14 [1,4,11,0,7,13,3,6,0,12,8,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step381900 : Forces 13 101 14 [1,4,11,0,7,0,3,6,13,12,8,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step310315 : Forces 13 101 13 [1,4,11,0,7,0,3,6,0,12,8,2] [] Required := by
  refine splitGap ?_ step381897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381898⟩, True.intro⟩, step381899⟩, True.intro⟩, True.intro⟩, step381900⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217343 : Forces 13 101 12 [1,4,11,0,7,0,3,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step310311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step310312⟩, True.intro⟩, step310313⟩, True.intro⟩, True.intro⟩, step310314⟩, step310315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310316 : Forces 13 101 13 [1,4,0,11,7,0,3,6,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step381901 : Forces 13 101 14 [1,4,12,11,7,0,3,6,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step381902 : Forces 13 101 14 [1,4,12,11,7,13,3,6,0,0,8,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step420929 : Forces 13 101 15 [1,4,12,11,7,0,3,6,13,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step420930 : Forces 13 101 15 [1,4,12,11,7,14,3,6,13,0,8,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step420931 : Forces 13 101 15 [1,4,12,11,7,0,3,6,13,14,8,2] [] Required := by
  refine collision 6 9 9 11 22 ?_
  decide +kernel

theorem step381903 : Forces 13 101 14 [1,4,12,11,7,0,3,6,13,0,8,2] [] Required := by
  refine splitGap ?_ step420929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420930⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381904 : Forces 13 101 14 [1,4,12,11,7,0,3,6,0,13,8,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step310317 : Forces 13 101 13 [1,4,12,11,7,0,3,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step381901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381902⟩, True.intro⟩, True.intro⟩, step381903⟩, step381904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381905 : Forces 13 101 14 [1,4,0,11,7,12,3,6,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step381906 : Forces 13 101 14 [1,4,13,11,7,12,3,6,0,0,8,2] [] Required := by
  refine collision 1 4 4 8 28 ?_
  decide +kernel

theorem step381907 : Forces 13 101 14 [1,4,0,11,7,12,3,6,13,0,8,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step381908 : Forces 13 101 14 [1,4,0,11,7,12,3,6,0,13,8,2] [] Required := by
  refine collision 5 8 9 11 21 ?_
  decide +kernel

theorem step310318 : Forces 13 101 13 [1,4,0,11,7,12,3,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step381905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381906⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381907⟩, step381908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310319 : Forces 13 101 13 [1,4,0,11,7,0,3,6,12,0,8,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step381909 : Forces 13 101 14 [1,4,0,11,7,0,3,6,0,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step381910 : Forces 13 101 14 [1,4,13,11,7,0,3,6,0,12,8,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step381911 : Forces 13 101 14 [1,4,0,11,7,13,3,6,0,12,8,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step381912 : Forces 13 101 14 [1,4,0,11,7,0,3,6,13,12,8,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step310320 : Forces 13 101 13 [1,4,0,11,7,0,3,6,0,12,8,2] [] Required := by
  refine splitGap ?_ step381909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381910⟩, True.intro⟩, True.intro⟩, step381911⟩, True.intro⟩, True.intro⟩, step381912⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217344 : Forces 13 101 12 [1,4,0,11,7,0,3,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step310316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310317⟩, True.intro⟩, True.intro⟩, step310318⟩, True.intro⟩, True.intro⟩, step310319⟩, step310320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217345 : Forces 13 101 12 [1,4,0,0,7,11,3,6,0,0,8,2] [] Required := by
  refine priced 3 [(1,p 0x653252812938b1c318818c2)] ?_
  decide +kernel

theorem step310321 : Forces 13 101 13 [1,4,0,0,7,0,3,6,11,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step310322 : Forces 13 101 13 [1,4,12,0,7,0,3,6,11,0,8,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step381913 : Forces 13 101 14 [1,4,0,12,7,0,3,6,11,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step381914 : Forces 13 101 14 [1,4,13,12,7,0,3,6,11,0,8,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step381915 : Forces 13 101 14 [1,4,0,12,7,13,3,6,11,0,8,2] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step381916 : Forces 13 101 14 [1,4,0,12,7,0,3,6,11,13,8,2] [] Required := by
  refine priced 100 [(1,p 0x4c831441883c718828c2),(8,p 0x4c831439882c518828c2),(1,p 0x44831439882c518828c2),(1,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step310323 : Forces 13 101 13 [1,4,0,12,7,0,3,6,11,0,8,2] [] Required := by
  refine splitGap ?_ step381913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381914⟩, True.intro⟩, True.intro⟩, step381915⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310324 : Forces 13 101 13 [1,4,0,0,7,12,3,6,11,0,8,2] [] Required := by
  refine priced 10004 [(667,p 0x64c5246290314714a3112c518828c2),(1333,p 0x14a50b1c318818c2)] ?_
  decide +kernel

theorem step310325 : Forces 13 101 13 [1,4,0,0,7,0,3,6,11,12,8,2] [] Required := by
  refine collision 6 9 9 11 20 ?_
  decide +kernel

theorem step217346 : Forces 13 101 12 [1,4,0,0,7,0,3,6,11,0,8,2] [] Required := by
  refine splitGap ?_ step310321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310322⟩, step310323⟩, True.intro⟩, step310324⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310326 : Forces 13 101 13 [1,4,0,0,7,0,3,6,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step381917 : Forces 13 101 14 [1,4,12,0,7,0,3,6,0,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step420932 : Forces 13 101 15 [1,4,12,13,7,0,3,6,0,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step420933 : Forces 13 101 15 [1,4,12,13,7,14,3,6,0,11,8,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step420934 : Forces 13 101 15 [1,4,12,13,7,0,3,6,14,11,8,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step381918 : Forces 13 101 14 [1,4,12,13,7,0,3,6,0,11,8,2] [] Required := by
  refine splitGap ?_ step420932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420933⟩, True.intro⟩, True.intro⟩, step420934⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381919 : Forces 13 101 14 [1,4,12,0,7,13,3,6,0,11,8,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step381920 : Forces 13 101 14 [1,4,12,0,7,0,3,6,13,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step310327 : Forces 13 101 13 [1,4,12,0,7,0,3,6,0,11,8,2] [] Required := by
  refine splitGap ?_ step381917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381918⟩, True.intro⟩, step381919⟩, True.intro⟩, True.intro⟩, step381920⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310328 : Forces 13 101 13 [1,4,0,12,7,0,3,6,0,11,8,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step310329 : Forces 13 101 13 [1,4,0,0,7,12,3,6,0,11,8,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step310330 : Forces 13 101 13 [1,4,0,0,7,0,3,6,12,11,8,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step217347 : Forces 13 101 12 [1,4,0,0,7,0,3,6,0,11,8,2] [] Required := by
  refine splitGap ?_ step310326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310327⟩, step310328⟩, True.intro⟩, step310329⟩, True.intro⟩, True.intro⟩, step310330⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139954 : Forces 13 101 11 [1,4,0,0,7,0,3,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step217342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217343⟩, step217344⟩, True.intro⟩, step217345⟩, True.intro⟩, True.intro⟩, step217346⟩, step217347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79474 : Forces 13 101 10 [1,4,0,0,7,0,3,6,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step139954
  decide +kernel

theorem step37816 : Forces 13 101 9 [1,4,0,0,7,0,3,6,0,0,8,2] [] Required := by
  refine advance 6 8 ?_ step79474
  decide +kernel

theorem step16941 : Forces 13 101 8 [1,4,0,0,7,0,3,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step37810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37811⟩, step37812⟩, True.intro⟩, step37813⟩, True.intro⟩, True.intro⟩, step37814⟩, step37815⟩, step37816⟩, True.intro⟩
  decide +kernel

theorem step16942 : Forces 13 101 8 [1,4,0,0,0,7,3,6,0,0,0,2] [] Required := by
  refine priced 10004 [(62,p 0xcb2c98940c49c624c55344718838c2),(432,p 0xcb2c94940a49c4a4c44f24418820c2),(741,p 0x6595494a04a4e44b24418820c2),(493,p 0x6595494a04a4e3cb24318818c2),(618,p 0x64a5282108)] ?_
  decide +kernel

theorem step16943 : Forces 13 101 8 [1,4,0,0,0,0,3,6,7,0,0,2] [] Required := by
  refine priced 73 [(3,p 0xcb26292314818a3934d12c518828c2),(3,p 0xcb26292314816a39344f2c518828c2),(1,p 0xc94a5112cb24318818c2),(2,p 0xc94a5112c91c318818c2),(1,p 0xc94a50f2c91c318818c2),(2,p 0x18b58d2c91c318818c2),(2,p 0xc5ac2108)] ?_
  decide +kernel

end Pure13L101
