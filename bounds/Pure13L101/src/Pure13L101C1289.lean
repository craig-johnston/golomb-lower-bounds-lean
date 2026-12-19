import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step79754 : Forces 13 101 10 [1,4,0,0,0,7,3,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step79755 : Forces 13 101 10 [1,4,9,0,0,7,3,0,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5532108162108)] ?_
  decide +kernel

theorem step217842 : Forces 13 101 12 [1,4,0,9,0,7,3,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step310872 : Forces 13 101 13 [1,4,11,9,0,7,3,0,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step310873 : Forces 13 101 13 [1,4,11,9,12,7,3,0,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x6594c941c420c),(1,p 0x6554c941c420c)] ?_
  decide +kernel

theorem step310874 : Forces 13 101 13 [1,4,11,9,0,7,3,12,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step382240 : Forces 13 101 14 [1,4,11,9,0,7,3,0,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step382241 : Forces 13 101 14 [1,4,11,9,13,7,3,0,12,0,6,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step382242 : Forces 13 101 14 [1,4,11,9,0,7,3,13,12,0,6,2] [] Required := by
  refine collision 0 4 7 9 25 ?_
  decide +kernel

theorem step382243 : Forces 13 101 14 [1,4,11,9,0,7,3,0,12,13,6,2] [] Required := by
  refine collision 0 4 8 10 25 ?_
  decide +kernel

theorem step310875 : Forces 13 101 13 [1,4,11,9,0,7,3,0,12,0,6,2] [] Required := by
  refine splitGap ?_ step382240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382241⟩, True.intro⟩, True.intro⟩, step382242⟩, True.intro⟩, step382243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310876 : Forces 13 101 13 [1,4,11,9,0,7,3,0,0,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step217843 : Forces 13 101 12 [1,4,11,9,0,7,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step310872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310873⟩, True.intro⟩, True.intro⟩, step310874⟩, step310875⟩, step310876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310877 : Forces 13 101 13 [1,4,0,9,11,7,3,0,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step310878 : Forces 13 101 13 [1,4,12,9,11,7,3,0,0,0,6,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step382244 : Forces 13 101 14 [1,4,0,9,11,7,3,12,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step382245 : Forces 13 101 14 [1,4,13,9,11,7,3,12,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step421153 : Forces 13 101 15 [1,4,0,9,11,7,3,12,13,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step421154 : Forces 13 101 15 [1,4,14,9,11,7,3,12,13,0,6,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step421155 : Forces 13 101 15 [1,4,0,9,11,7,3,12,13,14,6,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step382246 : Forces 13 101 14 [1,4,0,9,11,7,3,12,13,0,6,2] [] Required := by
  refine splitGap ?_ step421153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421154⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382247 : Forces 13 101 14 [1,4,0,9,11,7,3,12,0,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step310879 : Forces 13 101 13 [1,4,0,9,11,7,3,12,0,0,6,2] [] Required := by
  refine splitGap ?_ step382244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382245⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382246⟩, step382247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382248 : Forces 13 101 14 [1,4,0,9,11,7,3,0,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step382249 : Forces 13 101 14 [1,4,13,9,11,7,3,0,12,0,6,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step421156 : Forces 13 101 15 [1,4,0,9,11,7,3,13,12,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step421157 : Forces 13 101 15 [1,4,14,9,11,7,3,13,12,0,6,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step421158 : Forces 13 101 15 [1,4,0,9,11,7,3,13,12,14,6,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step382250 : Forces 13 101 14 [1,4,0,9,11,7,3,13,12,0,6,2] [] Required := by
  refine splitGap ?_ step421156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421157⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382251 : Forces 13 101 14 [1,4,0,9,11,7,3,0,12,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step310880 : Forces 13 101 13 [1,4,0,9,11,7,3,0,12,0,6,2] [] Required := by
  refine splitGap ?_ step382248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382249⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382250⟩, True.intro⟩, step382251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310881 : Forces 13 101 13 [1,4,0,9,11,7,3,0,0,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step217844 : Forces 13 101 12 [1,4,0,9,11,7,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step310877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310878⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310879⟩, step310880⟩, step310881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310882 : Forces 13 101 13 [1,4,0,9,0,7,3,11,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step310883 : Forces 13 101 13 [1,4,12,9,0,7,3,11,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step310884 : Forces 13 101 13 [1,4,0,9,12,7,3,11,0,0,6,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step382252 : Forces 13 101 14 [1,4,0,9,0,7,3,11,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step382253 : Forces 13 101 14 [1,4,13,9,0,7,3,11,12,0,6,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step382254 : Forces 13 101 14 [1,4,0,9,13,7,3,11,12,0,6,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step382255 : Forces 13 101 14 [1,4,0,9,0,7,3,11,12,13,6,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step310885 : Forces 13 101 13 [1,4,0,9,0,7,3,11,12,0,6,2] [] Required := by
  refine splitGap ?_ step382252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382253⟩, True.intro⟩, step382254⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382256 : Forces 13 101 14 [1,4,0,9,0,7,3,11,0,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step382257 : Forces 13 101 14 [1,4,13,9,0,7,3,11,0,12,6,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step382258 : Forces 13 101 14 [1,4,0,9,13,7,3,11,0,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step439749 : Forces 13 101 16 [1,4,0,9,0,7,3,11,13,12,6,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step439750 : Forces 13 101 16 [1,4,15,9,0,7,3,11,13,12,6,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step439751 : Forces 13 101 16 [1,4,0,9,15,7,3,11,13,12,6,2] [] Required := by
  refine collision 3 6 8 11 31 ?_
  decide +kernel

theorem step421159 : Forces 13 101 15 [1,4,0,9,0,7,3,11,13,12,6,2] [] Required := by
  refine splitGap ?_ step439749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439750⟩, True.intro⟩, step439751⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382259 : Forces 13 101 14 [1,4,0,9,0,7,3,11,13,12,6,2] [] Required := by
  refine advance 6 8 ?_ step421159
  decide +kernel

theorem step310886 : Forces 13 101 13 [1,4,0,9,0,7,3,11,0,12,6,2] [] Required := by
  refine splitGap ?_ step382256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382257⟩, True.intro⟩, step382258⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382259⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217845 : Forces 13 101 12 [1,4,0,9,0,7,3,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step310882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310883⟩, True.intro⟩, step310884⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310885⟩, step310886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310887 : Forces 13 101 13 [1,4,0,9,0,7,3,0,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step382260 : Forces 13 101 14 [1,4,12,9,0,7,3,0,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step421160 : Forces 13 101 15 [1,4,12,9,13,7,3,0,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step421161 : Forces 13 101 15 [1,4,12,9,13,7,3,14,11,0,6,2] [] Required := by
  refine collision 1 4 7 9 25 ?_
  decide +kernel

theorem step421162 : Forces 13 101 15 [1,4,12,9,13,7,3,0,11,14,6,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step382261 : Forces 13 101 14 [1,4,12,9,13,7,3,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step421160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421161⟩, True.intro⟩, step421162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382262 : Forces 13 101 14 [1,4,12,9,0,7,3,13,11,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step382263 : Forces 13 101 14 [1,4,12,9,0,7,3,0,11,13,6,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step310888 : Forces 13 101 13 [1,4,12,9,0,7,3,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step382260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382261⟩, True.intro⟩, True.intro⟩, step382262⟩, True.intro⟩, step382263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382264 : Forces 13 101 14 [1,4,0,9,12,7,3,0,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step382265 : Forces 13 101 14 [1,4,13,9,12,7,3,0,11,0,6,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step421163 : Forces 13 101 15 [1,4,0,9,12,7,3,13,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step421164 : Forces 13 101 15 [1,4,14,9,12,7,3,13,11,0,6,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step421165 : Forces 13 101 15 [1,4,0,9,12,7,3,13,11,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step382266 : Forces 13 101 14 [1,4,0,9,12,7,3,13,11,0,6,2] [] Required := by
  refine splitGap ?_ step421163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421164⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382267 : Forces 13 101 14 [1,4,0,9,12,7,3,0,11,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step310889 : Forces 13 101 13 [1,4,0,9,12,7,3,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step382264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382266⟩, True.intro⟩, step382267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382268 : Forces 13 101 14 [1,4,0,9,0,7,3,12,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step382269 : Forces 13 101 14 [1,4,13,9,0,7,3,12,11,0,6,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step382270 : Forces 13 101 14 [1,4,0,9,13,7,3,12,11,0,6,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step421166 : Forces 13 101 15 [1,4,0,9,0,7,3,12,11,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step421167 : Forces 13 101 15 [1,4,14,9,0,7,3,12,11,13,6,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step421168 : Forces 13 101 15 [1,4,0,9,14,7,3,12,11,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step382271 : Forces 13 101 14 [1,4,0,9,0,7,3,12,11,13,6,2] [] Required := by
  refine splitGap ?_ step421166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421167⟩, True.intro⟩, step421168⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310890 : Forces 13 101 13 [1,4,0,9,0,7,3,12,11,0,6,2] [] Required := by
  refine splitGap ?_ step382268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382269⟩, True.intro⟩, step382270⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382272 : Forces 13 101 14 [1,4,0,9,0,7,3,0,11,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step382273 : Forces 13 101 14 [1,4,13,9,0,7,3,0,11,12,6,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step382274 : Forces 13 101 14 [1,4,0,9,13,7,3,0,11,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step382275 : Forces 13 101 14 [1,4,0,9,0,7,3,13,11,12,6,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step310891 : Forces 13 101 13 [1,4,0,9,0,7,3,0,11,12,6,2] [] Required := by
  refine splitGap ?_ step382272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382273⟩, True.intro⟩, step382274⟩, True.intro⟩, True.intro⟩, step382275⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217846 : Forces 13 101 12 [1,4,0,9,0,7,3,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step310887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310888⟩, True.intro⟩, step310889⟩, True.intro⟩, True.intro⟩, step310890⟩, True.intro⟩, step310891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310892 : Forces 13 101 13 [1,4,0,9,0,7,3,0,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step310893 : Forces 13 101 13 [1,4,12,9,0,7,3,0,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step310894 : Forces 13 101 13 [1,4,0,9,12,7,3,0,0,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step382276 : Forces 13 101 14 [1,4,0,9,0,7,3,12,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step382277 : Forces 13 101 14 [1,4,13,9,0,7,3,12,0,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step382278 : Forces 13 101 14 [1,4,0,9,13,7,3,12,0,11,6,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step421169 : Forces 13 101 15 [1,4,0,9,0,7,3,12,13,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step421170 : Forces 13 101 15 [1,4,14,9,0,7,3,12,13,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step421171 : Forces 13 101 15 [1,4,0,9,14,7,3,12,13,11,6,2] [] Required := by
  refine collision 3 6 8 11 30 ?_
  decide +kernel

theorem step382279 : Forces 13 101 14 [1,4,0,9,0,7,3,12,13,11,6,2] [] Required := by
  refine splitGap ?_ step421169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421170⟩, True.intro⟩, step421171⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310895 : Forces 13 101 13 [1,4,0,9,0,7,3,12,0,11,6,2] [] Required := by
  refine splitGap ?_ step382276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382277⟩, True.intro⟩, step382278⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382279⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382280 : Forces 13 101 14 [1,4,0,9,0,7,3,0,12,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step382281 : Forces 13 101 14 [1,4,13,9,0,7,3,0,12,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step382282 : Forces 13 101 14 [1,4,0,9,13,7,3,0,12,11,6,2] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step382283 : Forces 13 101 14 [1,4,0,9,0,7,3,13,12,11,6,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step310896 : Forces 13 101 13 [1,4,0,9,0,7,3,0,12,11,6,2] [] Required := by
  refine splitGap ?_ step382280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382281⟩, True.intro⟩, step382282⟩, True.intro⟩, True.intro⟩, step382283⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217847 : Forces 13 101 12 [1,4,0,9,0,7,3,0,0,11,6,2] [] Required := by
  refine splitGap ?_ step310892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310893⟩, True.intro⟩, step310894⟩, True.intro⟩, True.intro⟩, step310895⟩, step310896⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140291 : Forces 13 101 11 [1,4,0,9,0,7,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step217842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217843⟩, True.intro⟩, step217844⟩, True.intro⟩, True.intro⟩, step217845⟩, step217846⟩, step217847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79756 : Forces 13 101 10 [1,4,0,9,0,7,3,0,0,0,6,2] [] Required := by
  refine advance 5 7 ?_ step140291
  decide +kernel

theorem step217848 : Forces 13 101 12 [1,4,0,0,9,7,3,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step217849 : Forces 13 101 12 [1,4,11,0,9,7,3,0,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step310897 : Forces 13 101 13 [1,4,0,11,9,7,3,0,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step310898 : Forces 13 101 13 [1,4,12,11,9,7,3,0,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step382284 : Forces 13 101 14 [1,4,0,11,9,7,3,12,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step382285 : Forces 13 101 14 [1,4,13,11,9,7,3,12,0,0,6,2] [] Required := by
  refine priced 4 [(1,p 0xca64a50),(1,p 0xaa64a50)] ?_
  decide +kernel

theorem step421172 : Forces 13 101 15 [1,4,0,11,9,7,3,12,13,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step421173 : Forces 13 101 15 [1,4,14,11,9,7,3,12,13,0,6,2] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step421174 : Forces 13 101 15 [1,4,0,11,9,7,3,12,13,14,6,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step382286 : Forces 13 101 14 [1,4,0,11,9,7,3,12,13,0,6,2] [] Required := by
  refine splitGap ?_ step421172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421173⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382287 : Forces 13 101 14 [1,4,0,11,9,7,3,12,0,13,6,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step310899 : Forces 13 101 13 [1,4,0,11,9,7,3,12,0,0,6,2] [] Required := by
  refine splitGap ?_ step382284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382285⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382286⟩, step382287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382288 : Forces 13 101 14 [1,4,0,11,9,7,3,0,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step421175 : Forces 13 101 15 [1,4,13,11,9,7,3,0,12,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step421176 : Forces 13 101 15 [1,4,13,11,9,7,3,14,12,0,6,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step421177 : Forces 13 101 15 [1,4,13,11,9,7,3,0,12,14,6,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step382289 : Forces 13 101 14 [1,4,13,11,9,7,3,0,12,0,6,2] [] Required := by
  refine splitGap ?_ step421175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421176⟩, True.intro⟩, step421177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382290 : Forces 13 101 14 [1,4,0,11,9,7,3,13,12,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step382291 : Forces 13 101 14 [1,4,0,11,9,7,3,0,12,13,6,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step310900 : Forces 13 101 13 [1,4,0,11,9,7,3,0,12,0,6,2] [] Required := by
  refine splitGap ?_ step382288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382289⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382290⟩, True.intro⟩, step382291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310901 : Forces 13 101 13 [1,4,0,11,9,7,3,0,0,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step217850 : Forces 13 101 12 [1,4,0,11,9,7,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step310897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310899⟩, step310900⟩, step310901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310902 : Forces 13 101 13 [1,4,0,0,9,7,3,11,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step310903 : Forces 13 101 13 [1,4,12,0,9,7,3,11,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step310904 : Forces 13 101 13 [1,4,0,12,9,7,3,11,0,0,6,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step382292 : Forces 13 101 14 [1,4,0,0,9,7,3,11,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step382293 : Forces 13 101 14 [1,4,13,0,9,7,3,11,12,0,6,2] [] Required := by
  refine priced 3 [(1,p 0xc5282908)] ?_
  decide +kernel

theorem step439752 : Forces 13 101 16 [1,4,0,13,9,7,3,11,12,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439753 : Forces 13 101 16 [1,4,15,13,9,7,3,11,12,0,6,2] [] Required := by
  refine collision 0 4 5 9 33 ?_
  decide +kernel

theorem step439754 : Forces 13 101 16 [1,4,0,13,9,7,3,11,12,15,6,2] [] Required := by
  refine collision 7 9 9 12 23 ?_
  decide +kernel

theorem step421178 : Forces 13 101 15 [1,4,0,13,9,7,3,11,12,0,6,2] [] Required := by
  refine splitGap ?_ step439752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439753⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382294 : Forces 13 101 14 [1,4,0,13,9,7,3,11,12,0,6,2] [] Required := by
  refine advance 6 8 ?_ step421178
  decide +kernel

theorem step382295 : Forces 13 101 14 [1,4,0,0,9,7,3,11,12,13,6,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step310905 : Forces 13 101 13 [1,4,0,0,9,7,3,11,12,0,6,2] [] Required := by
  refine splitGap ?_ step382292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382293⟩, step382294⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310906 : Forces 13 101 13 [1,4,0,0,9,7,3,11,0,12,6,2] [] Required := by
  refine priced 3 [(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step217851 : Forces 13 101 12 [1,4,0,0,9,7,3,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step310902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310903⟩, step310904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310905⟩, step310906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310907 : Forces 13 101 13 [1,4,0,0,9,7,3,0,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step310908 : Forces 13 101 13 [1,4,12,0,9,7,3,0,11,0,6,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step382296 : Forces 13 101 14 [1,4,0,12,9,7,3,0,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step421179 : Forces 13 101 15 [1,4,13,12,9,7,3,0,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step421180 : Forces 13 101 15 [1,4,13,12,9,7,3,14,11,0,6,2] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step421181 : Forces 13 101 15 [1,4,13,12,9,7,3,0,11,14,6,2] [] Required := by
  refine collision 3 7 8 11 31 ?_
  decide +kernel

theorem step382297 : Forces 13 101 14 [1,4,13,12,9,7,3,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step421179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421180⟩, True.intro⟩, step421181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382298 : Forces 13 101 14 [1,4,0,12,9,7,3,13,11,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step382299 : Forces 13 101 14 [1,4,0,12,9,7,3,0,11,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step310909 : Forces 13 101 13 [1,4,0,12,9,7,3,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step382296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382298⟩, True.intro⟩, step382299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382300 : Forces 13 101 14 [1,4,0,0,9,7,3,12,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step382301 : Forces 13 101 14 [1,4,13,0,9,7,3,12,11,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step382302 : Forces 13 101 14 [1,4,0,13,9,7,3,12,11,0,6,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step382303 : Forces 13 101 14 [1,4,0,0,9,7,3,12,11,13,6,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step310910 : Forces 13 101 13 [1,4,0,0,9,7,3,12,11,0,6,2] [] Required := by
  refine splitGap ?_ step382300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382301⟩, step382302⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382304 : Forces 13 101 14 [1,4,0,0,9,7,3,0,11,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step382305 : Forces 13 101 14 [1,4,13,0,9,7,3,0,11,12,6,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step382306 : Forces 13 101 14 [1,4,0,13,9,7,3,0,11,12,6,2] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step382307 : Forces 13 101 14 [1,4,0,0,9,7,3,13,11,12,6,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step310911 : Forces 13 101 13 [1,4,0,0,9,7,3,0,11,12,6,2] [] Required := by
  refine splitGap ?_ step382304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382305⟩, step382306⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217852 : Forces 13 101 12 [1,4,0,0,9,7,3,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step310907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310908⟩, step310909⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310910⟩, True.intro⟩, step310911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217853 : Forces 13 101 12 [1,4,0,0,9,7,3,0,0,11,6,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step140292 : Forces 13 101 11 [1,4,0,0,9,7,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step217848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217849⟩, step217850⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217851⟩, step217852⟩, step217853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79757 : Forces 13 101 10 [1,4,0,0,9,7,3,0,0,0,6,2] [] Required := by
  refine advance 5 7 ?_ step140292
  decide +kernel

theorem step79758 : Forces 13 101 10 [1,4,0,0,0,7,3,9,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5494a459218c6)] ?_
  decide +kernel

theorem step217854 : Forces 13 101 12 [1,4,0,0,0,7,3,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step310912 : Forces 13 101 13 [1,4,11,0,0,7,3,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step382308 : Forces 13 101 14 [1,4,11,12,0,7,3,0,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step382309 : Forces 13 101 14 [1,4,11,12,13,7,3,0,9,0,6,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step382310 : Forces 13 101 14 [1,4,11,12,0,7,3,13,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step382311 : Forces 13 101 14 [1,4,11,12,0,7,3,0,9,13,6,2] [] Required := by
  refine collision 0 4 8 11 28 ?_
  decide +kernel

theorem step310913 : Forces 13 101 13 [1,4,11,12,0,7,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step382308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382309⟩, True.intro⟩, True.intro⟩, step382310⟩, True.intro⟩, step382311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382312 : Forces 13 101 14 [1,4,11,0,12,7,3,0,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step421182 : Forces 13 101 15 [1,4,11,13,12,7,3,0,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step421183 : Forces 13 101 15 [1,4,11,13,12,7,3,14,9,0,6,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step421184 : Forces 13 101 15 [1,4,11,13,12,7,3,0,9,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step382313 : Forces 13 101 14 [1,4,11,13,12,7,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step421182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421183⟩, True.intro⟩, step421184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382314 : Forces 13 101 14 [1,4,11,0,12,7,3,13,9,0,6,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step382315 : Forces 13 101 14 [1,4,11,0,12,7,3,0,9,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step310914 : Forces 13 101 13 [1,4,11,0,12,7,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step382312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step382313⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382314⟩, True.intro⟩, step382315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310915 : Forces 13 101 13 [1,4,11,0,0,7,3,12,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step382316 : Forces 13 101 14 [1,4,11,0,0,7,3,0,9,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062278a41852082902),(1,p 0x264a0e21061e68841842082102),(1,p 0x1321071a2908)] ?_
  decide +kernel

theorem step382317 : Forces 13 101 14 [1,4,11,13,0,7,3,0,9,12,6,2] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step382318 : Forces 13 101 14 [1,4,11,0,13,7,3,0,9,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step382319 : Forces 13 101 14 [1,4,11,0,0,7,3,13,9,12,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step310916 : Forces 13 101 13 [1,4,11,0,0,7,3,0,9,12,6,2] [] Required := by
  refine splitGap ?_ step382316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step382317⟩, step382318⟩, True.intro⟩, True.intro⟩, step382319⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217855 : Forces 13 101 12 [1,4,11,0,0,7,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step310912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step310913⟩, step310914⟩, True.intro⟩, True.intro⟩, step310915⟩, True.intro⟩, step310916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310917 : Forces 13 101 13 [1,4,0,11,0,7,3,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step382320 : Forces 13 101 14 [1,4,12,11,0,7,3,0,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step382321 : Forces 13 101 14 [1,4,12,11,13,7,3,0,9,0,6,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step382322 : Forces 13 101 14 [1,4,12,11,0,7,3,13,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step382323 : Forces 13 101 14 [1,4,12,11,0,7,3,0,9,13,6,2] [] Required := by
  refine collision 0 4 8 11 28 ?_
  decide +kernel

theorem step310918 : Forces 13 101 13 [1,4,12,11,0,7,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step382320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382321⟩, True.intro⟩, True.intro⟩, step382322⟩, True.intro⟩, step382323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382324 : Forces 13 101 14 [1,4,0,11,12,7,3,0,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step421185 : Forces 13 101 15 [1,4,13,11,12,7,3,0,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step421186 : Forces 13 101 15 [1,4,13,11,12,7,3,14,9,0,6,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step421187 : Forces 13 101 15 [1,4,13,11,12,7,3,0,9,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step382325 : Forces 13 101 14 [1,4,13,11,12,7,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step421185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421186⟩, True.intro⟩, step421187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382326 : Forces 13 101 14 [1,4,0,11,12,7,3,13,9,0,6,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step382327 : Forces 13 101 14 [1,4,0,11,12,7,3,0,9,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step310919 : Forces 13 101 13 [1,4,0,11,12,7,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step382324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382325⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382326⟩, True.intro⟩, step382327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382328 : Forces 13 101 14 [1,4,0,11,0,7,3,12,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step382329 : Forces 13 101 14 [1,4,13,11,0,7,3,12,9,0,6,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step382330 : Forces 13 101 14 [1,4,0,11,13,7,3,12,9,0,6,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step382331 : Forces 13 101 14 [1,4,0,11,0,7,3,12,9,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step310920 : Forces 13 101 13 [1,4,0,11,0,7,3,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step382328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382329⟩, True.intro⟩, step382330⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382332 : Forces 13 101 14 [1,4,0,11,0,7,3,0,9,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step382333 : Forces 13 101 14 [1,4,13,11,0,7,3,0,9,12,6,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step382334 : Forces 13 101 14 [1,4,0,11,13,7,3,0,9,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step421188 : Forces 13 101 15 [1,4,0,11,0,7,3,13,9,12,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step421189 : Forces 13 101 15 [1,4,14,11,0,7,3,13,9,12,6,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step421190 : Forces 13 101 15 [1,4,0,11,14,7,3,13,9,12,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step382335 : Forces 13 101 14 [1,4,0,11,0,7,3,13,9,12,6,2] [] Required := by
  refine splitGap ?_ step421188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421189⟩, True.intro⟩, step421190⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310921 : Forces 13 101 13 [1,4,0,11,0,7,3,0,9,12,6,2] [] Required := by
  refine splitGap ?_ step382332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382333⟩, True.intro⟩, step382334⟩, True.intro⟩, True.intro⟩, step382335⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217856 : Forces 13 101 12 [1,4,0,11,0,7,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step310917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310918⟩, True.intro⟩, step310919⟩, True.intro⟩, True.intro⟩, step310920⟩, True.intro⟩, step310921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310922 : Forces 13 101 13 [1,4,0,0,11,7,3,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step382336 : Forces 13 101 14 [1,4,12,0,11,7,3,0,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step421191 : Forces 13 101 15 [1,4,12,13,11,7,3,0,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step421192 : Forces 13 101 15 [1,4,12,13,11,7,3,14,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step421193 : Forces 13 101 15 [1,4,12,13,11,7,3,0,9,14,6,2] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step382337 : Forces 13 101 14 [1,4,12,13,11,7,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step421191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421192⟩, True.intro⟩, step421193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382338 : Forces 13 101 14 [1,4,12,0,11,7,3,13,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step382339 : Forces 13 101 14 [1,4,12,0,11,7,3,0,9,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step310923 : Forces 13 101 13 [1,4,12,0,11,7,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step382336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step382337⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382338⟩, True.intro⟩, step382339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382340 : Forces 13 101 14 [1,4,0,12,11,7,3,0,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step382341 : Forces 13 101 14 [1,4,13,12,11,7,3,0,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step382342 : Forces 13 101 14 [1,4,0,12,11,7,3,13,9,0,6,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step382343 : Forces 13 101 14 [1,4,0,12,11,7,3,0,9,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step310924 : Forces 13 101 13 [1,4,0,12,11,7,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step382340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382341⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382342⟩, True.intro⟩, step382343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310925 : Forces 13 101 13 [1,4,0,0,11,7,3,12,9,0,6,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step310926 : Forces 13 101 13 [1,4,0,0,11,7,3,0,9,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step217857 : Forces 13 101 12 [1,4,0,0,11,7,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step310922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310923⟩, step310924⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310925⟩, True.intro⟩, step310926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310927 : Forces 13 101 13 [1,4,0,0,0,7,3,11,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step310928 : Forces 13 101 13 [1,4,12,0,0,7,3,11,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step382344 : Forces 13 101 14 [1,4,0,12,0,7,3,11,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step382345 : Forces 13 101 14 [1,4,13,12,0,7,3,11,9,0,6,2] [] Required := by
  refine collision 0 4 5 9 30 ?_
  decide +kernel

theorem step382346 : Forces 13 101 14 [1,4,0,12,13,7,3,11,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step382347 : Forces 13 101 14 [1,4,0,12,0,7,3,11,9,13,6,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step310929 : Forces 13 101 13 [1,4,0,12,0,7,3,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step382344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382345⟩, True.intro⟩, step382346⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382348 : Forces 13 101 14 [1,4,0,0,12,7,3,11,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step439755 : Forces 13 101 16 [1,4,13,0,12,7,3,11,9,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step439756 : Forces 13 101 16 [1,4,13,15,12,7,3,11,9,0,6,2] [] Required := by
  refine collision 0 4 4 8 33 ?_
  decide +kernel

theorem step439757 : Forces 13 101 16 [1,4,13,0,12,7,3,11,9,15,6,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step421194 : Forces 13 101 15 [1,4,13,0,12,7,3,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step439755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439756⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382349 : Forces 13 101 14 [1,4,13,0,12,7,3,11,9,0,6,2] [] Required := by
  refine advance 6 8 ?_ step421194
  decide +kernel

theorem step439758 : Forces 13 101 16 [1,4,0,13,12,7,3,11,9,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439759 : Forces 13 101 16 [1,4,15,13,12,7,3,11,9,0,6,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step439760 : Forces 13 101 16 [1,4,0,13,12,7,3,11,9,15,6,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step421195 : Forces 13 101 15 [1,4,0,13,12,7,3,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step439758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439759⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382350 : Forces 13 101 14 [1,4,0,13,12,7,3,11,9,0,6,2] [] Required := by
  refine advance 6 8 ?_ step421195
  decide +kernel

theorem step382351 : Forces 13 101 14 [1,4,0,0,12,7,3,11,9,13,6,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step310930 : Forces 13 101 13 [1,4,0,0,12,7,3,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step382348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382349⟩, step382350⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310931 : Forces 13 101 13 [1,4,0,0,0,7,3,11,9,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step217858 : Forces 13 101 12 [1,4,0,0,0,7,3,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step310927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310928⟩, step310929⟩, step310930⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310932 : Forces 13 101 13 [1,4,0,0,0,7,3,0,9,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step310933 : Forces 13 101 13 [1,4,12,0,0,7,3,0,9,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step382352 : Forces 13 101 14 [1,4,0,12,0,7,3,0,9,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step382353 : Forces 13 101 14 [1,4,13,12,0,7,3,0,9,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step382354 : Forces 13 101 14 [1,4,0,12,13,7,3,0,9,11,6,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step421196 : Forces 13 101 15 [1,4,0,12,0,7,3,13,9,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step421197 : Forces 13 101 15 [1,4,14,12,0,7,3,13,9,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step421198 : Forces 13 101 15 [1,4,0,12,14,7,3,13,9,11,6,2] [] Required := by
  refine collision 3 5 8 11 26 ?_
  decide +kernel

theorem step382355 : Forces 13 101 14 [1,4,0,12,0,7,3,13,9,11,6,2] [] Required := by
  refine splitGap ?_ step421196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421197⟩, True.intro⟩, step421198⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310934 : Forces 13 101 13 [1,4,0,12,0,7,3,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step382352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382353⟩, True.intro⟩, step382354⟩, True.intro⟩, True.intro⟩, step382355⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310935 : Forces 13 101 13 [1,4,0,0,12,7,3,0,9,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step310936 : Forces 13 101 13 [1,4,0,0,0,7,3,12,9,11,6,2] [] Required := by
  refine priced 9 [(1,p 0x3cd24418820c2),(1,p 0x3cb1c318818c2)] ?_
  decide +kernel

theorem step217859 : Forces 13 101 12 [1,4,0,0,0,7,3,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step310932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310933⟩, step310934⟩, step310935⟩, True.intro⟩, True.intro⟩, step310936⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140293 : Forces 13 101 11 [1,4,0,0,0,7,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step217854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217855⟩, step217856⟩, step217857⟩, True.intro⟩, True.intro⟩, step217858⟩, True.intro⟩, step217859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79759 : Forces 13 101 10 [1,4,0,0,0,7,3,0,9,0,6,2] [] Required := by
  refine advance 5 7 ?_ step140293
  decide +kernel

theorem step217860 : Forces 13 101 12 [1,4,0,0,0,7,3,0,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step217861 : Forces 13 101 12 [1,4,11,0,0,7,3,0,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step310937 : Forces 13 101 13 [1,4,0,11,0,7,3,0,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step310938 : Forces 13 101 13 [1,4,12,11,0,7,3,0,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step382356 : Forces 13 101 14 [1,4,0,11,12,7,3,0,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step382357 : Forces 13 101 14 [1,4,13,11,12,7,3,0,0,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step382358 : Forces 13 101 14 [1,4,0,11,12,7,3,13,0,9,6,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step382359 : Forces 13 101 14 [1,4,0,11,12,7,3,0,13,9,6,2] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step310939 : Forces 13 101 13 [1,4,0,11,12,7,3,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step382356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382357⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382358⟩, step382359⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310940 : Forces 13 101 13 [1,4,0,11,0,7,3,12,0,9,6,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step382360 : Forces 13 101 14 [1,4,0,11,0,7,3,0,12,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step382361 : Forces 13 101 14 [1,4,13,11,0,7,3,0,12,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step421199 : Forces 13 101 15 [1,4,0,11,13,7,3,0,12,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step421200 : Forces 13 101 15 [1,4,14,11,13,7,3,0,12,9,6,2] [] Required := by
  refine collision 1 4 8 12 29 ?_
  decide +kernel

theorem step421201 : Forces 13 101 15 [1,4,0,11,13,7,3,14,12,9,6,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step382362 : Forces 13 101 14 [1,4,0,11,13,7,3,0,12,9,6,2] [] Required := by
  refine splitGap ?_ step421199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421200⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421201⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421202 : Forces 13 101 15 [1,4,0,11,0,7,3,13,12,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step421203 : Forces 13 101 15 [1,4,14,11,0,7,3,13,12,9,6,2] [] Required := by
  refine collision 1 4 8 12 29 ?_
  decide +kernel

theorem step421204 : Forces 13 101 15 [1,4,0,11,14,7,3,13,12,9,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step382363 : Forces 13 101 14 [1,4,0,11,0,7,3,13,12,9,6,2] [] Required := by
  refine splitGap ?_ step421202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421203⟩, True.intro⟩, step421204⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310941 : Forces 13 101 13 [1,4,0,11,0,7,3,0,12,9,6,2] [] Required := by
  refine splitGap ?_ step382360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382361⟩, True.intro⟩, step382362⟩, True.intro⟩, True.intro⟩, step382363⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217862 : Forces 13 101 12 [1,4,0,11,0,7,3,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step310937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310938⟩, True.intro⟩, step310939⟩, True.intro⟩, True.intro⟩, step310940⟩, step310941⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310942 : Forces 13 101 13 [1,4,0,0,11,7,3,0,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e250610828f2c518828c2),(1,p 0x653250710830d24418820c2),(1,p 0x26990838b1c318818c2)] ?_
  decide +kernel

theorem step310943 : Forces 13 101 13 [1,4,12,0,11,7,3,0,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step382364 : Forces 13 101 14 [1,4,0,12,11,7,3,0,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step382365 : Forces 13 101 14 [1,4,13,12,11,7,3,0,0,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step382366 : Forces 13 101 14 [1,4,0,12,11,7,3,13,0,9,6,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step382367 : Forces 13 101 14 [1,4,0,12,11,7,3,0,13,9,6,2] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step310944 : Forces 13 101 13 [1,4,0,12,11,7,3,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step382364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382365⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382366⟩, step382367⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310945 : Forces 13 101 13 [1,4,0,0,11,7,3,12,0,9,6,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step310946 : Forces 13 101 13 [1,4,0,0,11,7,3,0,12,9,6,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step217863 : Forces 13 101 12 [1,4,0,0,11,7,3,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step310942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310943⟩, step310944⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310945⟩, step310946⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217864 : Forces 13 101 12 [1,4,0,0,0,7,3,11,0,9,6,2] [] Required := by
  refine priced 1 [(1,p 0x94a459218c6)] ?_
  decide +kernel

theorem step310947 : Forces 13 101 13 [1,4,0,0,0,7,3,0,11,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step310948 : Forces 13 101 13 [1,4,12,0,0,7,3,0,11,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step382368 : Forces 13 101 14 [1,4,0,12,0,7,3,0,11,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step382369 : Forces 13 101 14 [1,4,13,12,0,7,3,0,11,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step382370 : Forces 13 101 14 [1,4,0,12,13,7,3,0,11,9,6,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step421205 : Forces 13 101 15 [1,4,0,12,0,7,3,13,11,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step421206 : Forces 13 101 15 [1,4,14,12,0,7,3,13,11,9,6,2] [] Required := by
  refine collision 2 4 8 11 26 ?_
  decide +kernel

theorem step421207 : Forces 13 101 15 [1,4,0,12,14,7,3,13,11,9,6,2] [] Required := by
  refine collision 3 5 8 11 26 ?_
  decide +kernel

theorem step382371 : Forces 13 101 14 [1,4,0,12,0,7,3,13,11,9,6,2] [] Required := by
  refine splitGap ?_ step421205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421206⟩, True.intro⟩, step421207⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310949 : Forces 13 101 13 [1,4,0,12,0,7,3,0,11,9,6,2] [] Required := by
  refine splitGap ?_ step382368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382369⟩, True.intro⟩, step382370⟩, True.intro⟩, True.intro⟩, step382371⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382372 : Forces 13 101 14 [1,4,0,0,12,7,3,0,11,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step382373 : Forces 13 101 14 [1,4,13,0,12,7,3,0,11,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step421208 : Forces 13 101 15 [1,4,0,13,12,7,3,0,11,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step421209 : Forces 13 101 15 [1,4,14,13,12,7,3,0,11,9,6,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step421210 : Forces 13 101 15 [1,4,0,13,12,7,3,14,11,9,6,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step382374 : Forces 13 101 14 [1,4,0,13,12,7,3,0,11,9,6,2] [] Required := by
  refine splitGap ?_ step421208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421209⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421210⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382375 : Forces 13 101 14 [1,4,0,0,12,7,3,13,11,9,6,2] [] Required := by
  refine priced 3 [(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step310950 : Forces 13 101 13 [1,4,0,0,12,7,3,0,11,9,6,2] [] Required := by
  refine splitGap ?_ step382372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382373⟩, step382374⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382375⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310951 : Forces 13 101 13 [1,4,0,0,0,7,3,12,11,9,6,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step217865 : Forces 13 101 12 [1,4,0,0,0,7,3,0,11,9,6,2] [] Required := by
  refine splitGap ?_ step310947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310948⟩, step310949⟩, step310950⟩, True.intro⟩, True.intro⟩, step310951⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140294 : Forces 13 101 11 [1,4,0,0,0,7,3,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step217860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217861⟩, step217862⟩, step217863⟩, True.intro⟩, True.intro⟩, step217864⟩, step217865⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79760 : Forces 13 101 10 [1,4,0,0,0,7,3,0,0,9,6,2] [] Required := by
  refine advance 5 7 ?_ step140294
  decide +kernel

theorem step37918 : Forces 13 101 9 [1,4,0,0,0,7,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step79754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79755⟩, step79756⟩, step79757⟩, True.intro⟩, True.intro⟩, step79758⟩, step79759⟩, step79760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16966 : Forces 13 101 8 [1,4,0,0,0,7,3,0,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step37918
  decide +kernel

end Pure13L101
