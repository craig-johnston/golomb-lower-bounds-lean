import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step96871 : Forces 13 101 10 [3,1,0,6,0,0,8,0,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step96872 : Forces 13 101 10 [3,1,9,6,0,0,8,0,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xcb299283913c52902946),(1,p 0xcaa99283913c52902946)] ?_
  decide +kernel

theorem step161952 : Forces 13 101 11 [3,1,0,6,9,0,8,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step161953 : Forces 13 101 11 [3,1,10,6,9,0,8,0,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step247046 : Forces 13 101 12 [3,1,0,6,9,10,8,0,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step247047 : Forces 13 101 12 [3,1,11,6,9,10,8,0,0,0,5,2] [] Required := by
  refine collision 1 4 5 7 18 ?_
  decide +kernel

theorem step247048 : Forces 13 101 12 [3,1,0,6,9,10,8,11,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step343277 : Forces 13 101 13 [3,1,0,6,9,10,8,0,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step343278 : Forces 13 101 13 [3,1,12,6,9,10,8,0,11,0,5,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step401152 : Forces 13 101 14 [3,1,0,6,9,10,8,12,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401153 : Forces 13 101 14 [3,1,13,6,9,10,8,12,11,0,5,2] [] Required := by
  refine collision 0 4 7 9 23 ?_
  decide +kernel

theorem step401154 : Forces 13 101 14 [3,1,0,6,9,10,8,12,11,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step343279 : Forces 13 101 13 [3,1,0,6,9,10,8,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step401152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401153⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343280 : Forces 13 101 13 [3,1,0,6,9,10,8,0,11,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step247049 : Forces 13 101 12 [3,1,0,6,9,10,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step343277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343279⟩, True.intro⟩, step343280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247050 : Forces 13 101 12 [3,1,0,6,9,10,8,0,0,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step161954 : Forces 13 101 11 [3,1,0,6,9,10,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step247046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247047⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247048⟩, step247049⟩, step247050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247051 : Forces 13 101 12 [3,1,0,6,9,0,8,10,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step247052 : Forces 13 101 12 [3,1,11,6,9,0,8,10,0,0,5,2] [] Required := by
  refine collision 1 4 6 8 18 ?_
  decide +kernel

theorem step343281 : Forces 13 101 13 [3,1,0,6,9,11,8,10,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step343282 : Forces 13 101 13 [3,1,12,6,9,11,8,10,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step401155 : Forces 13 101 14 [3,1,0,6,9,11,8,10,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401156 : Forces 13 101 14 [3,1,13,6,9,11,8,10,12,0,5,2] [] Required := by
  refine collision 1 5 5 8 29 ?_
  decide +kernel

theorem step401157 : Forces 13 101 14 [3,1,0,6,9,11,8,10,12,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step343283 : Forces 13 101 13 [3,1,0,6,9,11,8,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step401155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401156⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343284 : Forces 13 101 13 [3,1,0,6,9,11,8,10,0,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step247053 : Forces 13 101 12 [3,1,0,6,9,11,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step343281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343282⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343283⟩, step343284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343285 : Forces 13 101 13 [3,1,0,6,9,0,8,10,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step343286 : Forces 13 101 13 [3,1,12,6,9,0,8,10,11,0,5,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step343287 : Forces 13 101 13 [3,1,0,6,9,12,8,10,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step401158 : Forces 13 101 14 [3,1,0,6,9,0,8,10,11,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step401159 : Forces 13 101 14 [3,1,13,6,9,0,8,10,11,12,5,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step401160 : Forces 13 101 14 [3,1,0,6,9,13,8,10,11,12,5,2] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step343288 : Forces 13 101 13 [3,1,0,6,9,0,8,10,11,12,5,2] [] Required := by
  refine splitGap ?_ step401158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401159⟩, True.intro⟩, True.intro⟩, step401160⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247054 : Forces 13 101 12 [3,1,0,6,9,0,8,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step343285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343286⟩, True.intro⟩, True.intro⟩, step343287⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247055 : Forces 13 101 12 [3,1,0,6,9,0,8,10,0,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step161955 : Forces 13 101 11 [3,1,0,6,9,0,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step247051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247052⟩, True.intro⟩, True.intro⟩, step247053⟩, True.intro⟩, True.intro⟩, step247054⟩, step247055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247056 : Forces 13 101 12 [3,1,0,6,9,0,8,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step247057 : Forces 13 101 12 [3,1,11,6,9,0,8,0,10,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step343289 : Forces 13 101 13 [3,1,0,6,9,11,8,0,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step343290 : Forces 13 101 13 [3,1,12,6,9,11,8,0,10,0,5,2] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step343291 : Forces 13 101 13 [3,1,0,6,9,11,8,12,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step343292 : Forces 13 101 13 [3,1,0,6,9,11,8,0,10,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step247058 : Forces 13 101 12 [3,1,0,6,9,11,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step343289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343290⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343291⟩, True.intro⟩, step343292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343293 : Forces 13 101 13 [3,1,0,6,9,0,8,11,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step343294 : Forces 13 101 13 [3,1,12,6,9,0,8,11,10,0,5,2] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step343295 : Forces 13 101 13 [3,1,0,6,9,12,8,11,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step343296 : Forces 13 101 13 [3,1,0,6,9,0,8,11,10,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step247059 : Forces 13 101 12 [3,1,0,6,9,0,8,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step343293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343294⟩, True.intro⟩, True.intro⟩, step343295⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343297 : Forces 13 101 13 [3,1,0,6,9,0,8,0,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step343298 : Forces 13 101 13 [3,1,12,6,9,0,8,0,10,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step343299 : Forces 13 101 13 [3,1,0,6,9,12,8,0,10,11,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step401161 : Forces 13 101 14 [3,1,0,6,9,0,8,12,10,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step401162 : Forces 13 101 14 [3,1,13,6,9,0,8,12,10,11,5,2] [] Required := by
  refine collision 2 5 8 12 28 ?_
  decide +kernel

theorem step401163 : Forces 13 101 14 [3,1,0,6,9,13,8,12,10,11,5,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step343300 : Forces 13 101 13 [3,1,0,6,9,0,8,12,10,11,5,2] [] Required := by
  refine splitGap ?_ step401161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401162⟩, True.intro⟩, True.intro⟩, step401163⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247060 : Forces 13 101 12 [3,1,0,6,9,0,8,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step343297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343298⟩, True.intro⟩, True.intro⟩, step343299⟩, True.intro⟩, step343300⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161956 : Forces 13 101 11 [3,1,0,6,9,0,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step247056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247057⟩, True.intro⟩, True.intro⟩, step247058⟩, True.intro⟩, step247059⟩, True.intro⟩, step247060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161957 : Forces 13 101 11 [3,1,0,6,9,0,8,0,0,10,5,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step96873 : Forces 13 101 10 [3,1,0,6,9,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step161952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161953⟩, True.intro⟩, True.intro⟩, step161954⟩, True.intro⟩, step161955⟩, step161956⟩, step161957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161958 : Forces 13 101 11 [3,1,0,6,0,9,8,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step161959 : Forces 13 101 11 [3,1,10,6,0,9,8,0,0,0,5,2] [] Required := by
  refine collision 1 4 5 7 17 ?_
  decide +kernel

theorem step247061 : Forces 13 101 12 [3,1,0,6,10,9,8,0,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step247062 : Forces 13 101 12 [3,1,11,6,10,9,8,0,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step247063 : Forces 13 101 12 [3,1,0,6,10,9,8,11,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step343301 : Forces 13 101 13 [3,1,0,6,10,9,8,0,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step343302 : Forces 13 101 13 [3,1,12,6,10,9,8,0,11,0,5,2] [] Required := by
  refine collision 1 4 4 6 19 ?_
  decide +kernel

theorem step401164 : Forces 13 101 14 [3,1,0,6,10,9,8,12,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401165 : Forces 13 101 14 [3,1,13,6,10,9,8,12,11,0,5,2] [] Required := by
  refine collision 0 4 7 9 23 ?_
  decide +kernel

theorem step401166 : Forces 13 101 14 [3,1,0,6,10,9,8,12,11,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step343303 : Forces 13 101 13 [3,1,0,6,10,9,8,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step401164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401165⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343304 : Forces 13 101 13 [3,1,0,6,10,9,8,0,11,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step247064 : Forces 13 101 12 [3,1,0,6,10,9,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step343301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343302⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343303⟩, True.intro⟩, step343304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247065 : Forces 13 101 12 [3,1,0,6,10,9,8,0,0,11,5,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step161960 : Forces 13 101 11 [3,1,0,6,10,9,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step247061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247062⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247063⟩, step247064⟩, step247065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247066 : Forces 13 101 12 [3,1,0,6,0,9,8,10,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step247067 : Forces 13 101 12 [3,1,11,6,0,9,8,10,0,0,5,2] [] Required := by
  refine collision 1 4 6 8 18 ?_
  decide +kernel

theorem step247068 : Forces 13 101 12 [3,1,0,6,11,9,8,10,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step343305 : Forces 13 101 13 [3,1,0,6,0,9,8,10,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step343306 : Forces 13 101 13 [3,1,12,6,0,9,8,10,11,0,5,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step343307 : Forces 13 101 13 [3,1,0,6,12,9,8,10,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step343308 : Forces 13 101 13 [3,1,0,6,0,9,8,10,11,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step247069 : Forces 13 101 12 [3,1,0,6,0,9,8,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step343305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343306⟩, True.intro⟩, step343307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247070 : Forces 13 101 12 [3,1,0,6,0,9,8,10,0,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step161961 : Forces 13 101 11 [3,1,0,6,0,9,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step247066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247067⟩, True.intro⟩, step247068⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247069⟩, step247070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247071 : Forces 13 101 12 [3,1,0,6,0,9,8,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step247072 : Forces 13 101 12 [3,1,11,6,0,9,8,0,10,0,5,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step247073 : Forces 13 101 12 [3,1,0,6,11,9,8,0,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step343309 : Forces 13 101 13 [3,1,0,6,0,9,8,11,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step343310 : Forces 13 101 13 [3,1,12,6,0,9,8,11,10,0,5,2] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step343311 : Forces 13 101 13 [3,1,0,6,12,9,8,11,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step343312 : Forces 13 101 13 [3,1,0,6,0,9,8,11,10,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step247074 : Forces 13 101 12 [3,1,0,6,0,9,8,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step343309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343310⟩, True.intro⟩, step343311⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343313 : Forces 13 101 13 [3,1,0,6,0,9,8,0,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step343314 : Forces 13 101 13 [3,1,12,6,0,9,8,0,10,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step343315 : Forces 13 101 13 [3,1,0,6,12,9,8,0,10,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step401167 : Forces 13 101 14 [3,1,0,6,0,9,8,12,10,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step401168 : Forces 13 101 14 [3,1,13,6,0,9,8,12,10,11,5,2] [] Required := by
  refine collision 1 4 6 8 20 ?_
  decide +kernel

theorem step401169 : Forces 13 101 14 [3,1,0,6,13,9,8,12,10,11,5,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step343316 : Forces 13 101 13 [3,1,0,6,0,9,8,12,10,11,5,2] [] Required := by
  refine splitGap ?_ step401167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401168⟩, True.intro⟩, step401169⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247075 : Forces 13 101 12 [3,1,0,6,0,9,8,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step343313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343314⟩, True.intro⟩, step343315⟩, True.intro⟩, True.intro⟩, step343316⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161962 : Forces 13 101 11 [3,1,0,6,0,9,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step247071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247072⟩, True.intro⟩, step247073⟩, True.intro⟩, True.intro⟩, step247074⟩, True.intro⟩, step247075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161963 : Forces 13 101 11 [3,1,0,6,0,9,8,0,0,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step96874 : Forces 13 101 10 [3,1,0,6,0,9,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step161958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161959⟩, True.intro⟩, step161960⟩, True.intro⟩, True.intro⟩, step161961⟩, step161962⟩, step161963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161964 : Forces 13 101 11 [3,1,0,6,0,0,8,9,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step161965 : Forces 13 101 11 [3,1,10,6,0,0,8,9,0,0,5,2] [] Required := by
  refine collision 1 4 6 8 17 ?_
  decide +kernel

theorem step247076 : Forces 13 101 12 [3,1,0,6,10,0,8,9,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step247077 : Forces 13 101 12 [3,1,11,6,10,0,8,9,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step343317 : Forces 13 101 13 [3,1,0,6,10,11,8,9,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step343318 : Forces 13 101 13 [3,1,12,6,10,11,8,9,0,0,5,2] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step343319 : Forces 13 101 13 [3,1,0,6,10,11,8,9,12,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step343320 : Forces 13 101 13 [3,1,0,6,10,11,8,9,0,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step247078 : Forces 13 101 12 [3,1,0,6,10,11,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step343317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343318⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343319⟩, step343320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343321 : Forces 13 101 13 [3,1,0,6,10,0,8,9,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step343322 : Forces 13 101 13 [3,1,12,6,10,0,8,9,11,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step343323 : Forces 13 101 13 [3,1,0,6,10,12,8,9,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step343324 : Forces 13 101 13 [3,1,0,6,10,0,8,9,11,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step247079 : Forces 13 101 12 [3,1,0,6,10,0,8,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step343321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343322⟩, True.intro⟩, True.intro⟩, step343323⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247080 : Forces 13 101 12 [3,1,0,6,10,0,8,9,0,11,5,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step161966 : Forces 13 101 11 [3,1,0,6,10,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step247076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247077⟩, True.intro⟩, True.intro⟩, step247078⟩, True.intro⟩, True.intro⟩, step247079⟩, step247080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247081 : Forces 13 101 12 [3,1,0,6,0,10,8,9,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step247082 : Forces 13 101 12 [3,1,11,6,0,10,8,9,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step247083 : Forces 13 101 12 [3,1,0,6,11,10,8,9,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step343325 : Forces 13 101 13 [3,1,0,6,0,10,8,9,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step343326 : Forces 13 101 13 [3,1,12,6,0,10,8,9,11,0,5,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step343327 : Forces 13 101 13 [3,1,0,6,12,10,8,9,11,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step343328 : Forces 13 101 13 [3,1,0,6,0,10,8,9,11,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step247084 : Forces 13 101 12 [3,1,0,6,0,10,8,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step343325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343326⟩, True.intro⟩, step343327⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247085 : Forces 13 101 12 [3,1,0,6,0,10,8,9,0,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step161967 : Forces 13 101 11 [3,1,0,6,0,10,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step247081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247082⟩, True.intro⟩, step247083⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247084⟩, step247085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247086 : Forces 13 101 12 [3,1,0,6,0,0,8,9,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step247087 : Forces 13 101 12 [3,1,11,6,0,0,8,9,10,0,5,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step247088 : Forces 13 101 12 [3,1,0,6,11,0,8,9,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step247089 : Forces 13 101 12 [3,1,0,6,0,11,8,9,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step343329 : Forces 13 101 13 [3,1,0,6,0,0,8,9,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step343330 : Forces 13 101 13 [3,1,12,6,0,0,8,9,10,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step343331 : Forces 13 101 13 [3,1,0,6,12,0,8,9,10,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step401170 : Forces 13 101 14 [3,1,0,6,0,12,8,9,10,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step401171 : Forces 13 101 14 [3,1,13,6,0,12,8,9,10,11,5,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step401172 : Forces 13 101 14 [3,1,0,6,13,12,8,9,10,11,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step343332 : Forces 13 101 13 [3,1,0,6,0,12,8,9,10,11,5,2] [] Required := by
  refine splitGap ?_ step401170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401171⟩, True.intro⟩, step401172⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247090 : Forces 13 101 12 [3,1,0,6,0,0,8,9,10,11,5,2] [] Required := by
  refine splitGap ?_ step343329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343330⟩, True.intro⟩, step343331⟩, step343332⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161968 : Forces 13 101 11 [3,1,0,6,0,0,8,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step247086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247087⟩, True.intro⟩, step247088⟩, step247089⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161969 : Forces 13 101 11 [3,1,0,6,0,0,8,9,0,10,5,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step96875 : Forces 13 101 10 [3,1,0,6,0,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step161964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161965⟩, True.intro⟩, step161966⟩, step161967⟩, True.intro⟩, True.intro⟩, step161968⟩, step161969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161970 : Forces 13 101 11 [3,1,0,6,0,0,8,0,9,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step161971 : Forces 13 101 11 [3,1,10,6,0,0,8,0,9,0,5,2] [] Required := by
  refine priced 5001 [(278,p 0x193149264a0e4cf1ca40a51852882942),(833,p 0x3252924c941c79a2948)] ?_
  decide +kernel

theorem step247091 : Forces 13 101 12 [3,1,0,6,10,0,8,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step247092 : Forces 13 101 12 [3,1,11,6,10,0,8,0,9,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step343333 : Forces 13 101 13 [3,1,0,6,10,11,8,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step343334 : Forces 13 101 13 [3,1,12,6,10,11,8,0,9,0,5,2] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step343335 : Forces 13 101 13 [3,1,0,6,10,11,8,12,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step343336 : Forces 13 101 13 [3,1,0,6,10,11,8,0,9,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step247093 : Forces 13 101 12 [3,1,0,6,10,11,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step343333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343334⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343335⟩, True.intro⟩, step343336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343337 : Forces 13 101 13 [3,1,0,6,10,0,8,11,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step343338 : Forces 13 101 13 [3,1,12,6,10,0,8,11,9,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step343339 : Forces 13 101 13 [3,1,0,6,10,12,8,11,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step343340 : Forces 13 101 13 [3,1,0,6,10,0,8,11,9,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step247094 : Forces 13 101 12 [3,1,0,6,10,0,8,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step343337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343338⟩, True.intro⟩, True.intro⟩, step343339⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247095 : Forces 13 101 12 [3,1,0,6,10,0,8,0,9,11,5,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step161972 : Forces 13 101 11 [3,1,0,6,10,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step247091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247092⟩, True.intro⟩, True.intro⟩, step247093⟩, True.intro⟩, step247094⟩, True.intro⟩, step247095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247096 : Forces 13 101 12 [3,1,0,6,0,10,8,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step247097 : Forces 13 101 12 [3,1,11,6,0,10,8,0,9,0,5,2] [] Required := by
  refine collision 1 4 5 7 18 ?_
  decide +kernel

theorem step343341 : Forces 13 101 13 [3,1,0,6,11,10,8,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step343342 : Forces 13 101 13 [3,1,12,6,11,10,8,0,9,0,5,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step343343 : Forces 13 101 13 [3,1,0,6,11,10,8,12,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step343344 : Forces 13 101 13 [3,1,0,6,11,10,8,0,9,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step247098 : Forces 13 101 12 [3,1,0,6,11,10,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step343341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343342⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343343⟩, True.intro⟩, step343344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343345 : Forces 13 101 13 [3,1,0,6,0,10,8,11,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step343346 : Forces 13 101 13 [3,1,12,6,0,10,8,11,9,0,5,2] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step343347 : Forces 13 101 13 [3,1,0,6,12,10,8,11,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step343348 : Forces 13 101 13 [3,1,0,6,0,10,8,11,9,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step247099 : Forces 13 101 12 [3,1,0,6,0,10,8,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step343345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343346⟩, True.intro⟩, step343347⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247100 : Forces 13 101 12 [3,1,0,6,0,10,8,0,9,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step161973 : Forces 13 101 11 [3,1,0,6,0,10,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step247096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247097⟩, True.intro⟩, step247098⟩, True.intro⟩, True.intro⟩, step247099⟩, True.intro⟩, step247100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247101 : Forces 13 101 12 [3,1,0,6,0,0,8,10,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step247102 : Forces 13 101 12 [3,1,11,6,0,0,8,10,9,0,5,2] [] Required := by
  refine collision 1 4 6 8 18 ?_
  decide +kernel

theorem step343349 : Forces 13 101 13 [3,1,0,6,11,0,8,10,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step343350 : Forces 13 101 13 [3,1,12,6,11,0,8,10,9,0,5,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step401173 : Forces 13 101 14 [3,1,0,6,11,12,8,10,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401174 : Forces 13 101 14 [3,1,13,6,11,12,8,10,9,0,5,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step401175 : Forces 13 101 14 [3,1,0,6,11,12,8,10,9,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step343351 : Forces 13 101 13 [3,1,0,6,11,12,8,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step401173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401174⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343352 : Forces 13 101 13 [3,1,0,6,11,0,8,10,9,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step247103 : Forces 13 101 12 [3,1,0,6,11,0,8,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step343349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343350⟩, True.intro⟩, True.intro⟩, step343351⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247104 : Forces 13 101 12 [3,1,0,6,0,11,8,10,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step247105 : Forces 13 101 12 [3,1,0,6,0,0,8,10,9,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step161974 : Forces 13 101 11 [3,1,0,6,0,0,8,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step247101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247102⟩, True.intro⟩, step247103⟩, step247104⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247106 : Forces 13 101 12 [3,1,0,6,0,0,8,0,9,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step247107 : Forces 13 101 12 [3,1,11,6,0,0,8,0,9,10,5,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step247108 : Forces 13 101 12 [3,1,0,6,11,0,8,0,9,10,5,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step247109 : Forces 13 101 12 [3,1,0,6,0,11,8,0,9,10,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step247110 : Forces 13 101 12 [3,1,0,6,0,0,8,11,9,10,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step161975 : Forces 13 101 11 [3,1,0,6,0,0,8,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step247106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247107⟩, True.intro⟩, step247108⟩, step247109⟩, True.intro⟩, step247110⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96876 : Forces 13 101 10 [3,1,0,6,0,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step161970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161971⟩, True.intro⟩, step161972⟩, step161973⟩, True.intro⟩, step161974⟩, True.intro⟩, step161975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161976 : Forces 13 101 11 [3,1,0,6,0,0,8,0,0,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step161977 : Forces 13 101 11 [3,1,10,6,0,0,8,0,0,9,5,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step161978 : Forces 13 101 11 [3,1,0,6,10,0,8,0,0,9,5,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step247111 : Forces 13 101 12 [3,1,0,6,0,10,8,0,0,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step247112 : Forces 13 101 12 [3,1,11,6,0,10,8,0,0,9,5,2] [] Required := by
  refine collision 1 4 5 7 18 ?_
  decide +kernel

theorem step343353 : Forces 13 101 13 [3,1,0,6,11,10,8,0,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step343354 : Forces 13 101 13 [3,1,12,6,11,10,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step401176 : Forces 13 101 14 [3,1,0,6,11,10,8,12,0,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step401177 : Forces 13 101 14 [3,1,13,6,11,10,8,12,0,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step401178 : Forces 13 101 14 [3,1,0,6,11,10,8,12,13,9,5,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step343355 : Forces 13 101 13 [3,1,0,6,11,10,8,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step401176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401177⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401178⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343356 : Forces 13 101 13 [3,1,0,6,11,10,8,0,12,9,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step247113 : Forces 13 101 12 [3,1,0,6,11,10,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step343353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343354⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343355⟩, step343356⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343357 : Forces 13 101 13 [3,1,0,6,0,10,8,11,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step343358 : Forces 13 101 13 [3,1,12,6,0,10,8,11,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step343359 : Forces 13 101 13 [3,1,0,6,12,10,8,11,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step401179 : Forces 13 101 14 [3,1,0,6,0,10,8,11,12,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step401180 : Forces 13 101 14 [3,1,13,6,0,10,8,11,12,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step401181 : Forces 13 101 14 [3,1,0,6,13,10,8,11,12,9,5,2] [] Required := by
  refine collision 3 7 7 11 37 ?_
  decide +kernel

theorem step343360 : Forces 13 101 13 [3,1,0,6,0,10,8,11,12,9,5,2] [] Required := by
  refine splitGap ?_ step401179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401180⟩, True.intro⟩, step401181⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247114 : Forces 13 101 12 [3,1,0,6,0,10,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step343357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343358⟩, True.intro⟩, step343359⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343360⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343361 : Forces 13 101 13 [3,1,0,6,0,10,8,0,11,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step343362 : Forces 13 101 13 [3,1,12,6,0,10,8,0,11,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step343363 : Forces 13 101 13 [3,1,0,6,12,10,8,0,11,9,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step343364 : Forces 13 101 13 [3,1,0,6,0,10,8,12,11,9,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step247115 : Forces 13 101 12 [3,1,0,6,0,10,8,0,11,9,5,2] [] Required := by
  refine splitGap ?_ step343361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343362⟩, True.intro⟩, step343363⟩, True.intro⟩, True.intro⟩, step343364⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161979 : Forces 13 101 11 [3,1,0,6,0,10,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step247111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247112⟩, True.intro⟩, step247113⟩, True.intro⟩, True.intro⟩, step247114⟩, step247115⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247116 : Forces 13 101 12 [3,1,0,6,0,0,8,10,0,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step247117 : Forces 13 101 12 [3,1,11,6,0,0,8,10,0,9,5,2] [] Required := by
  refine collision 1 4 6 8 18 ?_
  decide +kernel

theorem step343365 : Forces 13 101 13 [3,1,0,6,11,0,8,10,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step343366 : Forces 13 101 13 [3,1,12,6,11,0,8,10,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step401182 : Forces 13 101 14 [3,1,0,6,11,12,8,10,0,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step401183 : Forces 13 101 14 [3,1,13,6,11,12,8,10,0,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step401184 : Forces 13 101 14 [3,1,0,6,11,12,8,10,13,9,5,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step343367 : Forces 13 101 13 [3,1,0,6,11,12,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step401182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401183⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401184⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401185 : Forces 13 101 14 [3,1,0,6,11,0,8,10,12,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step401186 : Forces 13 101 14 [3,1,13,6,11,0,8,10,12,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step401187 : Forces 13 101 14 [3,1,0,6,11,13,8,10,12,9,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step343368 : Forces 13 101 13 [3,1,0,6,11,0,8,10,12,9,5,2] [] Required := by
  refine splitGap ?_ step401185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401186⟩, True.intro⟩, True.intro⟩, step401187⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247118 : Forces 13 101 12 [3,1,0,6,11,0,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step343365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343366⟩, True.intro⟩, True.intro⟩, step343367⟩, True.intro⟩, True.intro⟩, step343368⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343369 : Forces 13 101 13 [3,1,0,6,0,11,8,10,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step343370 : Forces 13 101 13 [3,1,12,6,0,11,8,10,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step343371 : Forces 13 101 13 [3,1,0,6,12,11,8,10,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step401188 : Forces 13 101 14 [3,1,0,6,0,11,8,10,12,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step401189 : Forces 13 101 14 [3,1,13,6,0,11,8,10,12,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step401190 : Forces 13 101 14 [3,1,0,6,13,11,8,10,12,9,5,2] [] Required := by
  refine collision 3 7 7 12 38 ?_
  decide +kernel

theorem step343372 : Forces 13 101 13 [3,1,0,6,0,11,8,10,12,9,5,2] [] Required := by
  refine splitGap ?_ step401188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401189⟩, True.intro⟩, step401190⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247119 : Forces 13 101 12 [3,1,0,6,0,11,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step343369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343370⟩, True.intro⟩, step343371⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343372⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343373 : Forces 13 101 13 [3,1,0,6,0,0,8,10,11,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step343374 : Forces 13 101 13 [3,1,12,6,0,0,8,10,11,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step343375 : Forces 13 101 13 [3,1,0,6,12,0,8,10,11,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step343376 : Forces 13 101 13 [3,1,0,6,0,12,8,10,11,9,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step247120 : Forces 13 101 12 [3,1,0,6,0,0,8,10,11,9,5,2] [] Required := by
  refine splitGap ?_ step343373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343374⟩, True.intro⟩, step343375⟩, step343376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161980 : Forces 13 101 11 [3,1,0,6,0,0,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step247116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247117⟩, True.intro⟩, step247118⟩, step247119⟩, True.intro⟩, True.intro⟩, step247120⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247121 : Forces 13 101 12 [3,1,0,6,0,0,8,0,10,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step247122 : Forces 13 101 12 [3,1,11,6,0,0,8,0,10,9,5,2] [] Required := by
  refine priced 18 [(1,p 0x324a0e4d11ca40a51852882942),(1,p 0x4c941c89e3148),(1,p 0x4c841c79a2948)] ?_
  decide +kernel

theorem step343377 : Forces 13 101 13 [3,1,0,6,11,0,8,0,10,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step343378 : Forces 13 101 13 [3,1,12,6,11,0,8,0,10,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step401191 : Forces 13 101 14 [3,1,0,6,11,12,8,0,10,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step401192 : Forces 13 101 14 [3,1,13,6,11,12,8,0,10,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step401193 : Forces 13 101 14 [3,1,0,6,11,12,8,13,10,9,5,2] [] Required := by
  refine collision 3 7 7 11 37 ?_
  decide +kernel

theorem step343379 : Forces 13 101 13 [3,1,0,6,11,12,8,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step401191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401193⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401194 : Forces 13 101 14 [3,1,0,6,11,0,8,12,10,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step401195 : Forces 13 101 14 [3,1,13,6,11,0,8,12,10,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step401196 : Forces 13 101 14 [3,1,0,6,11,13,8,12,10,9,5,2] [] Required := by
  refine collision 4 6 8 11 24 ?_
  decide +kernel

theorem step343380 : Forces 13 101 13 [3,1,0,6,11,0,8,12,10,9,5,2] [] Required := by
  refine splitGap ?_ step401194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401195⟩, True.intro⟩, True.intro⟩, step401196⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247123 : Forces 13 101 12 [3,1,0,6,11,0,8,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step343377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343378⟩, True.intro⟩, True.intro⟩, step343379⟩, True.intro⟩, step343380⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247124 : Forces 13 101 12 [3,1,0,6,0,11,8,0,10,9,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step247125 : Forces 13 101 12 [3,1,0,6,0,0,8,11,10,9,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step161981 : Forces 13 101 11 [3,1,0,6,0,0,8,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step247121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247122⟩, True.intro⟩, step247123⟩, step247124⟩, True.intro⟩, step247125⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96877 : Forces 13 101 10 [3,1,0,6,0,0,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step161976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161977⟩, True.intro⟩, step161978⟩, step161979⟩, True.intro⟩, step161980⟩, step161981⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47195 : Forces 13 101 9 [3,1,0,6,0,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step96871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96872⟩, True.intro⟩, step96873⟩, step96874⟩, True.intro⟩, step96875⟩, step96876⟩, step96877⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
