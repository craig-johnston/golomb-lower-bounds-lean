import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22858 : Forces 13 101 9 [1,2,0,0,0,6,7,0,0,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step22859 : Forces 13 101 9 [1,2,8,0,0,6,7,0,0,0,4,5] [] Required := by
  refine priced 10001 [(1667,p 0x32aa64a0e21061e58841842082102),(1666,p 0x5d321081a2108)] ?_
  decide +kernel

theorem step101720 : Forces 13 101 11 [1,2,0,8,0,6,7,0,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step101721 : Forces 13 101 11 [1,2,10,8,0,6,7,0,0,0,4,5] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step167219 : Forces 13 101 12 [1,2,0,8,10,6,7,0,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step167220 : Forces 13 101 12 [1,2,11,8,10,6,7,0,0,0,4,5] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step167221 : Forces 13 101 12 [1,2,0,8,10,6,7,11,0,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step254374 : Forces 13 101 13 [1,2,0,8,10,6,7,0,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step254375 : Forces 13 101 13 [1,2,12,8,10,6,7,0,11,0,4,5] [] Required := by
  refine collision 0 4 4 7 23 ?_
  decide +kernel

theorem step254376 : Forces 13 101 13 [1,2,0,8,10,6,7,12,11,0,4,5] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step254377 : Forces 13 101 13 [1,2,0,8,10,6,7,0,11,12,4,5] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step167222 : Forces 13 101 12 [1,2,0,8,10,6,7,0,11,0,4,5] [] Required := by
  refine splitGap ?_ step254374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254375⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254376⟩, True.intro⟩, step254377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254378 : Forces 13 101 13 [1,2,0,8,10,6,7,0,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step254379 : Forces 13 101 13 [1,2,12,8,10,6,7,0,0,11,4,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step404245 : Forces 13 101 15 [1,2,0,8,10,6,7,12,0,11,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404246 : Forces 13 101 15 [1,2,14,8,10,6,7,12,0,11,4,5] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step404247 : Forces 13 101 15 [1,2,0,8,10,6,7,12,14,11,4,5] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step349704 : Forces 13 101 14 [1,2,0,8,10,6,7,12,0,11,4,5] [] Required := by
  refine splitGap ?_ step404245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404246⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404247⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254380 : Forces 13 101 13 [1,2,0,8,10,6,7,12,0,11,4,5] [] Required := by
  refine advance 5 7 ?_ step349704
  decide +kernel

theorem step254381 : Forces 13 101 13 [1,2,0,8,10,6,7,0,12,11,4,5] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step167223 : Forces 13 101 12 [1,2,0,8,10,6,7,0,0,11,4,5] [] Required := by
  refine splitGap ?_ step254378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254379⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254380⟩, step254381⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101722 : Forces 13 101 11 [1,2,0,8,10,6,7,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step167219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167220⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167221⟩, step167222⟩, step167223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167224 : Forces 13 101 12 [1,2,0,8,0,6,7,10,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step167225 : Forces 13 101 12 [1,2,11,8,0,6,7,10,0,0,4,5] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step167226 : Forces 13 101 12 [1,2,0,8,11,6,7,10,0,0,4,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step254382 : Forces 13 101 13 [1,2,0,8,0,6,7,10,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step254383 : Forces 13 101 13 [1,2,12,8,0,6,7,10,11,0,4,5] [] Required := by
  refine collision 0 4 5 8 23 ?_
  decide +kernel

theorem step404248 : Forces 13 101 15 [1,2,0,8,12,6,7,10,11,0,4,5] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step404249 : Forces 13 101 15 [1,2,14,8,12,6,7,10,11,0,4,5] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step404250 : Forces 13 101 15 [1,2,0,8,12,6,7,10,11,14,4,5] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step349705 : Forces 13 101 14 [1,2,0,8,12,6,7,10,11,0,4,5] [] Required := by
  refine splitGap ?_ step404248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404249⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254384 : Forces 13 101 13 [1,2,0,8,12,6,7,10,11,0,4,5] [] Required := by
  refine advance 5 7 ?_ step349705
  decide +kernel

theorem step254385 : Forces 13 101 13 [1,2,0,8,0,6,7,10,11,12,4,5] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step167227 : Forces 13 101 12 [1,2,0,8,0,6,7,10,11,0,4,5] [] Required := by
  refine splitGap ?_ step254382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254383⟩, True.intro⟩, step254384⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254386 : Forces 13 101 13 [1,2,0,8,0,6,7,10,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step254387 : Forces 13 101 13 [1,2,12,8,0,6,7,10,0,11,4,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step254388 : Forces 13 101 13 [1,2,0,8,12,6,7,10,0,11,4,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step254389 : Forces 13 101 13 [1,2,0,8,0,6,7,10,12,11,4,5] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step167228 : Forces 13 101 12 [1,2,0,8,0,6,7,10,0,11,4,5] [] Required := by
  refine splitGap ?_ step254386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254387⟩, True.intro⟩, step254388⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254389⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101723 : Forces 13 101 11 [1,2,0,8,0,6,7,10,0,0,4,5] [] Required := by
  refine splitGap ?_ step167224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167225⟩, True.intro⟩, step167226⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167227⟩, step167228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167229 : Forces 13 101 12 [1,2,0,8,0,6,7,0,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step167230 : Forces 13 101 12 [1,2,11,8,0,6,7,0,10,0,4,5] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step254390 : Forces 13 101 13 [1,2,0,8,11,6,7,0,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step254391 : Forces 13 101 13 [1,2,12,8,11,6,7,0,10,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step254392 : Forces 13 101 13 [1,2,0,8,11,6,7,12,10,0,4,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step404251 : Forces 13 101 15 [1,2,0,8,11,6,7,0,10,12,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step404252 : Forces 13 101 15 [1,2,14,8,11,6,7,0,10,12,4,5] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step404253 : Forces 13 101 15 [1,2,0,8,11,6,7,14,10,12,4,5] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step349706 : Forces 13 101 14 [1,2,0,8,11,6,7,0,10,12,4,5] [] Required := by
  refine splitGap ?_ step404251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404252⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404253⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254393 : Forces 13 101 13 [1,2,0,8,11,6,7,0,10,12,4,5] [] Required := by
  refine advance 5 7 ?_ step349706
  decide +kernel

theorem step167231 : Forces 13 101 12 [1,2,0,8,11,6,7,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step254390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254391⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254392⟩, True.intro⟩, step254393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254394 : Forces 13 101 13 [1,2,0,8,0,6,7,11,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step254395 : Forces 13 101 13 [1,2,12,8,0,6,7,11,10,0,4,5] [] Required := by
  refine priced 10 [(1,p 0x1931491e3148),(1,p 0x1929491e3148)] ?_
  decide +kernel

theorem step254396 : Forces 13 101 13 [1,2,0,8,12,6,7,11,10,0,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step254397 : Forces 13 101 13 [1,2,0,8,0,6,7,11,10,12,4,5] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step167232 : Forces 13 101 12 [1,2,0,8,0,6,7,11,10,0,4,5] [] Required := by
  refine splitGap ?_ step254394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254395⟩, True.intro⟩, step254396⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254398 : Forces 13 101 13 [1,2,0,8,0,6,7,0,10,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step254399 : Forces 13 101 13 [1,2,12,8,0,6,7,0,10,11,4,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step254400 : Forces 13 101 13 [1,2,0,8,12,6,7,0,10,11,4,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step254401 : Forces 13 101 13 [1,2,0,8,0,6,7,12,10,11,4,5] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step167233 : Forces 13 101 12 [1,2,0,8,0,6,7,0,10,11,4,5] [] Required := by
  refine splitGap ?_ step254398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254399⟩, True.intro⟩, step254400⟩, True.intro⟩, True.intro⟩, step254401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101724 : Forces 13 101 11 [1,2,0,8,0,6,7,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step167229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167230⟩, True.intro⟩, step167231⟩, True.intro⟩, True.intro⟩, step167232⟩, True.intro⟩, step167233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167234 : Forces 13 101 12 [1,2,0,8,0,6,7,0,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step167235 : Forces 13 101 12 [1,2,11,8,0,6,7,0,0,10,4,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step167236 : Forces 13 101 12 [1,2,0,8,11,6,7,0,0,10,4,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step254402 : Forces 13 101 13 [1,2,0,8,0,6,7,11,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step254403 : Forces 13 101 13 [1,2,12,8,0,6,7,11,0,10,4,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step254404 : Forces 13 101 13 [1,2,0,8,12,6,7,11,0,10,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step432320 : Forces 13 101 16 [1,2,0,8,0,6,7,11,12,10,4,5] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step432321 : Forces 13 101 16 [1,2,15,8,0,6,7,11,12,10,4,5] [] Required := by
  refine collision 0 4 8 11 26 ?_
  decide +kernel

theorem step432322 : Forces 13 101 16 [1,2,0,8,15,6,7,11,12,10,4,5] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step404254 : Forces 13 101 15 [1,2,0,8,0,6,7,11,12,10,4,5] [] Required := by
  refine splitGap ?_ step432320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432321⟩, True.intro⟩, step432322⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349707 : Forces 13 101 14 [1,2,0,8,0,6,7,11,12,10,4,5] [] Required := by
  refine advance 9 11 ?_ step404254
  decide +kernel

theorem step254405 : Forces 13 101 13 [1,2,0,8,0,6,7,11,12,10,4,5] [] Required := by
  refine advance 5 7 ?_ step349707
  decide +kernel

theorem step167237 : Forces 13 101 12 [1,2,0,8,0,6,7,11,0,10,4,5] [] Required := by
  refine splitGap ?_ step254402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254403⟩, True.intro⟩, step254404⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254405⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254406 : Forces 13 101 13 [1,2,0,8,0,6,7,0,11,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step254407 : Forces 13 101 13 [1,2,12,8,0,6,7,0,11,10,4,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step254408 : Forces 13 101 13 [1,2,0,8,12,6,7,0,11,10,4,5] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step254409 : Forces 13 101 13 [1,2,0,8,0,6,7,12,11,10,4,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step167238 : Forces 13 101 12 [1,2,0,8,0,6,7,0,11,10,4,5] [] Required := by
  refine splitGap ?_ step254406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254407⟩, True.intro⟩, step254408⟩, True.intro⟩, True.intro⟩, step254409⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101725 : Forces 13 101 11 [1,2,0,8,0,6,7,0,0,10,4,5] [] Required := by
  refine splitGap ?_ step167234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167235⟩, True.intro⟩, step167236⟩, True.intro⟩, True.intro⟩, step167237⟩, step167238⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51285 : Forces 13 101 10 [1,2,0,8,0,6,7,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step101720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101721⟩, True.intro⟩, step101722⟩, True.intro⟩, True.intro⟩, step101723⟩, step101724⟩, step101725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22860 : Forces 13 101 9 [1,2,0,8,0,6,7,0,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51285
  decide +kernel

theorem step101726 : Forces 13 101 11 [1,2,0,0,8,6,7,0,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step101727 : Forces 13 101 11 [1,2,10,0,8,6,7,0,0,0,4,5] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step167239 : Forces 13 101 12 [1,2,0,10,8,6,7,0,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step167240 : Forces 13 101 12 [1,2,11,10,8,6,7,0,0,0,4,5] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step167241 : Forces 13 101 12 [1,2,0,10,8,6,7,11,0,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step254410 : Forces 13 101 13 [1,2,0,10,8,6,7,0,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step254411 : Forces 13 101 13 [1,2,12,10,8,6,7,0,11,0,4,5] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step254412 : Forces 13 101 13 [1,2,0,10,8,6,7,12,11,0,4,5] [] Required := by
  refine priced 10005 [(667,p 0x19314918a40c51c5a8c3c718838c2),(666,p 0x5294)] ?_
  decide +kernel

theorem step254413 : Forces 13 101 13 [1,2,0,10,8,6,7,0,11,12,4,5] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step167242 : Forces 13 101 12 [1,2,0,10,8,6,7,0,11,0,4,5] [] Required := by
  refine splitGap ?_ step254410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254411⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254412⟩, True.intro⟩, step254413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167243 : Forces 13 101 12 [1,2,0,10,8,6,7,0,0,11,4,5] [] Required := by
  refine priced 10000 [(3333,p 0xaa2420e1c318818c2),(3334,p 0x264210)] ?_
  decide +kernel

theorem step101728 : Forces 13 101 11 [1,2,0,10,8,6,7,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step167239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167240⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167241⟩, step167242⟩, step167243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167244 : Forces 13 101 12 [1,2,0,0,8,6,7,10,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step167245 : Forces 13 101 12 [1,2,11,0,8,6,7,10,0,0,4,5] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step254414 : Forces 13 101 13 [1,2,0,11,8,6,7,10,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step254415 : Forces 13 101 13 [1,2,12,11,8,6,7,10,0,0,4,5] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step254416 : Forces 13 101 13 [1,2,0,11,8,6,7,10,12,0,4,5] [] Required := by
  refine priced 10005 [(667,p 0x19314918a40c51c5a8c3c718838c2),(666,p 0x5294)] ?_
  decide +kernel

theorem step254417 : Forces 13 101 13 [1,2,0,11,8,6,7,10,0,12,4,5] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step167246 : Forces 13 101 12 [1,2,0,11,8,6,7,10,0,0,4,5] [] Required := by
  refine splitGap ?_ step254414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254415⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254416⟩, step254417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167247 : Forces 13 101 12 [1,2,0,0,8,6,7,10,11,0,4,5] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step167248 : Forces 13 101 12 [1,2,0,0,8,6,7,10,0,11,4,5] [] Required := by
  refine priced 10000 [(1111,p 0xb92940b1c318818c2),(2222,p 0x12948b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step101729 : Forces 13 101 11 [1,2,0,0,8,6,7,10,0,0,4,5] [] Required := by
  refine splitGap ?_ step167244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167245⟩, step167246⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167247⟩, step167248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167249 : Forces 13 101 12 [1,2,0,0,8,6,7,0,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step167250 : Forces 13 101 12 [1,2,11,0,8,6,7,0,10,0,4,5] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step254418 : Forces 13 101 13 [1,2,0,11,8,6,7,0,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step254419 : Forces 13 101 13 [1,2,12,11,8,6,7,0,10,0,4,5] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step254420 : Forces 13 101 13 [1,2,0,11,8,6,7,12,10,0,4,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step254421 : Forces 13 101 13 [1,2,0,11,8,6,7,0,10,12,4,5] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step167251 : Forces 13 101 12 [1,2,0,11,8,6,7,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step254418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254419⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254420⟩, True.intro⟩, step254421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167252 : Forces 13 101 12 [1,2,0,0,8,6,7,11,10,0,4,5] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step167253 : Forces 13 101 12 [1,2,0,0,8,6,7,0,10,11,4,5] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step101730 : Forces 13 101 11 [1,2,0,0,8,6,7,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step167249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167250⟩, step167251⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167252⟩, True.intro⟩, step167253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101731 : Forces 13 101 11 [1,2,0,0,8,6,7,0,0,10,4,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step51286 : Forces 13 101 10 [1,2,0,0,8,6,7,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step101726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101727⟩, step101728⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101729⟩, step101730⟩, step101731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22861 : Forces 13 101 9 [1,2,0,0,8,6,7,0,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51286
  decide +kernel

theorem step101732 : Forces 13 101 11 [1,2,0,0,0,6,7,8,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step101733 : Forces 13 101 11 [1,2,10,0,0,6,7,8,0,0,4,5] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step167254 : Forces 13 101 12 [1,2,0,10,0,6,7,8,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step167255 : Forces 13 101 12 [1,2,11,10,0,6,7,8,0,0,4,5] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step167256 : Forces 13 101 12 [1,2,0,10,11,6,7,8,0,0,4,5] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step254422 : Forces 13 101 13 [1,2,0,10,0,6,7,8,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step254423 : Forces 13 101 13 [1,2,12,10,0,6,7,8,11,0,4,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step404255 : Forces 13 101 15 [1,2,0,10,12,6,7,8,11,0,4,5] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step404256 : Forces 13 101 15 [1,2,14,10,12,6,7,8,11,0,4,5] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step404257 : Forces 13 101 15 [1,2,0,10,12,6,7,8,11,14,4,5] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step349708 : Forces 13 101 14 [1,2,0,10,12,6,7,8,11,0,4,5] [] Required := by
  refine splitGap ?_ step404255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404256⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254424 : Forces 13 101 13 [1,2,0,10,12,6,7,8,11,0,4,5] [] Required := by
  refine advance 5 7 ?_ step349708
  decide +kernel

theorem step254425 : Forces 13 101 13 [1,2,0,10,0,6,7,8,11,12,4,5] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step167257 : Forces 13 101 12 [1,2,0,10,0,6,7,8,11,0,4,5] [] Required := by
  refine splitGap ?_ step254422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254423⟩, True.intro⟩, step254424⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167258 : Forces 13 101 12 [1,2,0,10,0,6,7,8,0,11,4,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step101734 : Forces 13 101 11 [1,2,0,10,0,6,7,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step167254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167255⟩, True.intro⟩, step167256⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167257⟩, step167258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167259 : Forces 13 101 12 [1,2,0,0,10,6,7,8,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step167260 : Forces 13 101 12 [1,2,11,0,10,6,7,8,0,0,4,5] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step167261 : Forces 13 101 12 [1,2,0,11,10,6,7,8,0,0,4,5] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step254426 : Forces 13 101 13 [1,2,0,0,10,6,7,8,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step254427 : Forces 13 101 13 [1,2,12,0,10,6,7,8,11,0,4,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step404258 : Forces 13 101 15 [1,2,0,12,10,6,7,8,11,0,4,5] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step404259 : Forces 13 101 15 [1,2,14,12,10,6,7,8,11,0,4,5] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step404260 : Forces 13 101 15 [1,2,0,12,10,6,7,8,11,14,4,5] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step349709 : Forces 13 101 14 [1,2,0,12,10,6,7,8,11,0,4,5] [] Required := by
  refine splitGap ?_ step404258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404259⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254428 : Forces 13 101 13 [1,2,0,12,10,6,7,8,11,0,4,5] [] Required := by
  refine advance 5 7 ?_ step349709
  decide +kernel

theorem step254429 : Forces 13 101 13 [1,2,0,0,10,6,7,8,11,12,4,5] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step167262 : Forces 13 101 12 [1,2,0,0,10,6,7,8,11,0,4,5] [] Required := by
  refine splitGap ?_ step254426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254427⟩, step254428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167263 : Forces 13 101 12 [1,2,0,0,10,6,7,8,0,11,4,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step101735 : Forces 13 101 11 [1,2,0,0,10,6,7,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step167259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167260⟩, step167261⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167262⟩, step167263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167264 : Forces 13 101 12 [1,2,0,0,0,6,7,8,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step167265 : Forces 13 101 12 [1,2,11,0,0,6,7,8,10,0,4,5] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step254430 : Forces 13 101 13 [1,2,0,11,0,6,7,8,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step254431 : Forces 13 101 13 [1,2,12,11,0,6,7,8,10,0,4,5] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step254432 : Forces 13 101 13 [1,2,0,11,12,6,7,8,10,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step254433 : Forces 13 101 13 [1,2,0,11,0,6,7,8,10,12,4,5] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step167266 : Forces 13 101 12 [1,2,0,11,0,6,7,8,10,0,4,5] [] Required := by
  refine splitGap ?_ step254430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254431⟩, True.intro⟩, step254432⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254434 : Forces 13 101 13 [1,2,0,0,11,6,7,8,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step254435 : Forces 13 101 13 [1,2,12,0,11,6,7,8,10,0,4,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step404261 : Forces 13 101 15 [1,2,0,12,11,6,7,8,10,0,4,5] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step404262 : Forces 13 101 15 [1,2,14,12,11,6,7,8,10,0,4,5] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step404263 : Forces 13 101 15 [1,2,0,12,11,6,7,8,10,14,4,5] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step349710 : Forces 13 101 14 [1,2,0,12,11,6,7,8,10,0,4,5] [] Required := by
  refine splitGap ?_ step404261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254436 : Forces 13 101 13 [1,2,0,12,11,6,7,8,10,0,4,5] [] Required := by
  refine advance 5 7 ?_ step349710
  decide +kernel

theorem step254437 : Forces 13 101 13 [1,2,0,0,11,6,7,8,10,12,4,5] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step167267 : Forces 13 101 12 [1,2,0,0,11,6,7,8,10,0,4,5] [] Required := by
  refine splitGap ?_ step254434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254435⟩, step254436⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167268 : Forces 13 101 12 [1,2,0,0,0,6,7,8,10,11,4,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step101736 : Forces 13 101 11 [1,2,0,0,0,6,7,8,10,0,4,5] [] Required := by
  refine splitGap ?_ step167264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167265⟩, step167266⟩, step167267⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167269 : Forces 13 101 12 [1,2,0,0,0,6,7,8,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step167270 : Forces 13 101 12 [1,2,11,0,0,6,7,8,0,10,4,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step254438 : Forces 13 101 13 [1,2,0,11,0,6,7,8,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step254439 : Forces 13 101 13 [1,2,12,11,0,6,7,8,0,10,4,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step444559 : Forces 13 101 17 [1,2,0,11,12,6,7,8,0,10,4,5] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step444560 : Forces 13 101 17 [1,2,16,11,12,6,7,8,0,10,4,5] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step449276 : Forces 13 101 18 [1,2,0,11,12,6,7,8,16,10,4,5] [17] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step449277 : Forces 13 101 18 [1,2,17,11,12,6,7,8,16,10,4,5] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step444561 : Forces 13 101 17 [1,2,0,11,12,6,7,8,16,10,4,5] [] Required := by
  refine splitGap ?_ step449276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449277⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432323 : Forces 13 101 16 [1,2,0,11,12,6,7,8,0,10,4,5] [] Required := by
  refine splitGap ?_ step444559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444560⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444561⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404264 : Forces 13 101 15 [1,2,0,11,12,6,7,8,0,10,4,5] [] Required := by
  refine advance 6 8 ?_ step432323
  decide +kernel

theorem step349711 : Forces 13 101 14 [1,2,0,11,12,6,7,8,0,10,4,5] [] Required := by
  refine advance 9 11 ?_ step404264
  decide +kernel

theorem step254440 : Forces 13 101 13 [1,2,0,11,12,6,7,8,0,10,4,5] [] Required := by
  refine advance 5 7 ?_ step349711
  decide +kernel

theorem step254441 : Forces 13 101 13 [1,2,0,11,0,6,7,8,12,10,4,5] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step167271 : Forces 13 101 12 [1,2,0,11,0,6,7,8,0,10,4,5] [] Required := by
  refine splitGap ?_ step254438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254439⟩, True.intro⟩, step254440⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254441⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167272 : Forces 13 101 12 [1,2,0,0,11,6,7,8,0,10,4,5] [] Required := by
  refine priced 10000 [(1111,p 0xb92940b1c318818c2),(2222,p 0x12948b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step167273 : Forces 13 101 12 [1,2,0,0,0,6,7,8,11,10,4,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step101737 : Forces 13 101 11 [1,2,0,0,0,6,7,8,0,10,4,5] [] Required := by
  refine splitGap ?_ step167269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167270⟩, step167271⟩, step167272⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167273⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51287 : Forces 13 101 10 [1,2,0,0,0,6,7,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step101732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101733⟩, step101734⟩, step101735⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101736⟩, step101737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22862 : Forces 13 101 9 [1,2,0,0,0,6,7,8,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51287
  decide +kernel

theorem step101738 : Forces 13 101 11 [1,2,0,0,0,6,7,0,8,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step101739 : Forces 13 101 11 [1,2,10,0,0,6,7,0,8,0,4,5] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step167274 : Forces 13 101 12 [1,2,0,10,0,6,7,0,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step167275 : Forces 13 101 12 [1,2,11,10,0,6,7,0,8,0,4,5] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step254442 : Forces 13 101 13 [1,2,0,10,11,6,7,0,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step254443 : Forces 13 101 13 [1,2,12,10,11,6,7,0,8,0,4,5] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step254444 : Forces 13 101 13 [1,2,0,10,11,6,7,12,8,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step254445 : Forces 13 101 13 [1,2,0,10,11,6,7,0,8,12,4,5] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step167276 : Forces 13 101 12 [1,2,0,10,11,6,7,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step254442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254443⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254444⟩, True.intro⟩, step254445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254446 : Forces 13 101 13 [1,2,0,10,0,6,7,11,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step254447 : Forces 13 101 13 [1,2,12,10,0,6,7,11,8,0,4,5] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step254448 : Forces 13 101 13 [1,2,0,10,12,6,7,11,8,0,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step254449 : Forces 13 101 13 [1,2,0,10,0,6,7,11,8,12,4,5] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step167277 : Forces 13 101 12 [1,2,0,10,0,6,7,11,8,0,4,5] [] Required := by
  refine splitGap ?_ step254446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254447⟩, True.intro⟩, step254448⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254450 : Forces 13 101 13 [1,2,0,10,0,6,7,0,8,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step254451 : Forces 13 101 13 [1,2,12,10,0,6,7,0,8,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step254452 : Forces 13 101 13 [1,2,0,10,12,6,7,0,8,11,4,5] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step254453 : Forces 13 101 13 [1,2,0,10,0,6,7,12,8,11,4,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step167278 : Forces 13 101 12 [1,2,0,10,0,6,7,0,8,11,4,5] [] Required := by
  refine splitGap ?_ step254450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254451⟩, True.intro⟩, step254452⟩, True.intro⟩, True.intro⟩, step254453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101740 : Forces 13 101 11 [1,2,0,10,0,6,7,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step167274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167275⟩, True.intro⟩, step167276⟩, True.intro⟩, True.intro⟩, step167277⟩, True.intro⟩, step167278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167279 : Forces 13 101 12 [1,2,0,0,10,6,7,0,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step167280 : Forces 13 101 12 [1,2,11,0,10,6,7,0,8,0,4,5] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step254454 : Forces 13 101 13 [1,2,0,11,10,6,7,0,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step254455 : Forces 13 101 13 [1,2,12,11,10,6,7,0,8,0,4,5] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step254456 : Forces 13 101 13 [1,2,0,11,10,6,7,12,8,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step254457 : Forces 13 101 13 [1,2,0,11,10,6,7,0,8,12,4,5] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step167281 : Forces 13 101 12 [1,2,0,11,10,6,7,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step254454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254455⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254456⟩, True.intro⟩, step254457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254458 : Forces 13 101 13 [1,2,0,0,10,6,7,11,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step254459 : Forces 13 101 13 [1,2,12,0,10,6,7,11,8,0,4,5] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step404265 : Forces 13 101 15 [1,2,0,12,10,6,7,11,8,0,4,5] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step404266 : Forces 13 101 15 [1,2,14,12,10,6,7,11,8,0,4,5] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step404267 : Forces 13 101 15 [1,2,0,12,10,6,7,11,8,14,4,5] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step349712 : Forces 13 101 14 [1,2,0,12,10,6,7,11,8,0,4,5] [] Required := by
  refine splitGap ?_ step404265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404266⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254460 : Forces 13 101 13 [1,2,0,12,10,6,7,11,8,0,4,5] [] Required := by
  refine advance 5 7 ?_ step349712
  decide +kernel

theorem step254461 : Forces 13 101 13 [1,2,0,0,10,6,7,11,8,12,4,5] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step167282 : Forces 13 101 12 [1,2,0,0,10,6,7,11,8,0,4,5] [] Required := by
  refine splitGap ?_ step254458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254459⟩, step254460⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167283 : Forces 13 101 12 [1,2,0,0,10,6,7,0,8,11,4,5] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step101741 : Forces 13 101 11 [1,2,0,0,10,6,7,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step167279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167280⟩, step167281⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167282⟩, True.intro⟩, step167283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167284 : Forces 13 101 12 [1,2,0,0,0,6,7,10,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step167285 : Forces 13 101 12 [1,2,11,0,0,6,7,10,8,0,4,5] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step254462 : Forces 13 101 13 [1,2,0,11,0,6,7,10,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step254463 : Forces 13 101 13 [1,2,12,11,0,6,7,10,8,0,4,5] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step254464 : Forces 13 101 13 [1,2,0,11,12,6,7,10,8,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step254465 : Forces 13 101 13 [1,2,0,11,0,6,7,10,8,12,4,5] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step167286 : Forces 13 101 12 [1,2,0,11,0,6,7,10,8,0,4,5] [] Required := by
  refine splitGap ?_ step254462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254463⟩, True.intro⟩, step254464⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167287 : Forces 13 101 12 [1,2,0,0,11,6,7,10,8,0,4,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step167288 : Forces 13 101 12 [1,2,0,0,0,6,7,10,8,11,4,5] [] Required := by
  refine collision 5 8 8 11 23 ?_
  decide +kernel

theorem step101742 : Forces 13 101 11 [1,2,0,0,0,6,7,10,8,0,4,5] [] Required := by
  refine splitGap ?_ step167284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167285⟩, step167286⟩, step167287⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101743 : Forces 13 101 11 [1,2,0,0,0,6,7,0,8,10,4,5] [] Required := by
  refine priced 10000 [(1333,p 0x54941c420c3cd24418820c2),(667,p 0x26420e3cb1c318818c2),(667,p 0x162108)] ?_
  decide +kernel

theorem step51288 : Forces 13 101 10 [1,2,0,0,0,6,7,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step101738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101739⟩, step101740⟩, step101741⟩, True.intro⟩, True.intro⟩, step101742⟩, True.intro⟩, step101743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22863 : Forces 13 101 9 [1,2,0,0,0,6,7,0,8,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51288
  decide +kernel

theorem step101744 : Forces 13 101 11 [1,2,0,0,0,6,7,0,0,8,4,5] [10] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step101745 : Forces 13 101 11 [1,2,10,0,0,6,7,0,0,8,4,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step167289 : Forces 13 101 12 [1,2,0,10,0,6,7,0,0,8,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step167290 : Forces 13 101 12 [1,2,11,10,0,6,7,0,0,8,4,5] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step167291 : Forces 13 101 12 [1,2,0,10,11,6,7,0,0,8,4,5] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step404268 : Forces 13 101 15 [1,2,0,10,0,6,7,11,0,8,4,5] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step404269 : Forces 13 101 15 [1,2,14,10,0,6,7,11,0,8,4,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step404270 : Forces 13 101 15 [1,2,0,10,14,6,7,11,0,8,4,5] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step432324 : Forces 13 101 16 [1,2,0,10,0,6,7,11,14,8,4,5] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step432325 : Forces 13 101 16 [1,2,15,10,0,6,7,11,14,8,4,5] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step432326 : Forces 13 101 16 [1,2,0,10,15,6,7,11,14,8,4,5] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step404271 : Forces 13 101 15 [1,2,0,10,0,6,7,11,14,8,4,5] [] Required := by
  refine splitGap ?_ step432324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432325⟩, True.intro⟩, step432326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349713 : Forces 13 101 14 [1,2,0,10,0,6,7,11,0,8,4,5] [] Required := by
  refine splitGap ?_ step404268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404269⟩, True.intro⟩, step404270⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404271⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254466 : Forces 13 101 13 [1,2,0,10,0,6,7,11,0,8,4,5] [] Required := by
  refine advance 5 7 ?_ step349713
  decide +kernel

theorem step167292 : Forces 13 101 12 [1,2,0,10,0,6,7,11,0,8,4,5] [] Required := by
  refine advance 9 11 ?_ step254466
  decide +kernel

theorem step167293 : Forces 13 101 12 [1,2,0,10,0,6,7,0,11,8,4,5] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e21061e314824418820c2),(834,p 0x26420e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step101746 : Forces 13 101 11 [1,2,0,10,0,6,7,0,0,8,4,5] [] Required := by
  refine splitGap ?_ step167289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167290⟩, True.intro⟩, step167291⟩, True.intro⟩, True.intro⟩, step167292⟩, step167293⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101747 : Forces 13 101 11 [1,2,0,0,10,6,7,0,0,8,4,5] [] Required := by
  refine priced 10000 [(1667,p 0x2e990838d1c318818c2),(1666,p 0x2a890838b1c318818c2),(1667,p 0x84202108)] ?_
  decide +kernel

theorem step101748 : Forces 13 101 11 [1,2,0,0,0,6,7,10,0,8,4,5] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step101749 : Forces 13 101 11 [1,2,0,0,0,6,7,0,10,8,4,5] [] Required := by
  refine priced 9 [(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2),(1,p 0x2108162108)] ?_
  decide +kernel

theorem step51289 : Forces 13 101 10 [1,2,0,0,0,6,7,0,0,8,4,5] [] Required := by
  refine splitGap ?_ step101744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101745⟩, step101746⟩, step101747⟩, True.intro⟩, True.intro⟩, step101748⟩, step101749⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22864 : Forces 13 101 9 [1,2,0,0,0,6,7,0,0,8,4,5] [] Required := by
  refine advance 10 12 ?_ step51289
  decide +kernel

theorem step10641 : Forces 13 101 8 [1,2,0,0,0,6,7,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step22858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22859⟩, step22860⟩, step22861⟩, True.intro⟩, True.intro⟩, step22862⟩, step22863⟩, step22864⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
