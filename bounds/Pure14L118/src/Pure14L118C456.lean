import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32253 : Forces 14 118 11 [1,3,0,8,0,9,6,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250622394834518828c2),(2,p 0xdb6aaa4a0e21061e314824418820c2),(2,p 0x1b5534c841c314a1c318818c2)] ?_
  decide +kernel

theorem step32254 : Forces 14 118 11 [1,3,10,8,0,9,6,0,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5d54c8420294a)] ?_
  decide +kernel

theorem step60282 : Forces 14 118 12 [1,3,0,8,10,9,6,0,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36db6b948389418420a34518828c2),(2,p 0x1b6d554941c420c24418820c2),(2,p 0xdaa9a6420e1c318818c2)] ?_
  decide +kernel

theorem step60283 : Forces 14 118 12 [1,3,11,8,10,9,6,0,0,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step103890 : Forces 14 118 13 [1,3,0,8,10,9,6,11,0,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step103891 : Forces 14 118 13 [1,3,12,8,10,9,6,11,0,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step143910 : Forces 14 118 14 [1,3,0,8,10,9,6,11,12,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step143911 : Forces 14 118 14 [1,3,13,8,10,9,6,11,12,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step143912 : Forces 14 118 14 [1,3,0,8,10,9,6,11,12,13,0,5,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step143913 : Forces 14 118 14 [1,3,0,8,10,9,6,11,12,0,13,5,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step103892 : Forces 14 118 13 [1,3,0,8,10,9,6,11,12,0,0,5,2] [] Required := by
  refine splitGap ?_ step143910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143912⟩, step143913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103893 : Forces 14 118 13 [1,3,0,8,10,9,6,11,0,12,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x6cd5a8d94940a49c4a4c2c518828c2),(666,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step103894 : Forces 14 118 13 [1,3,0,8,10,9,6,11,0,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step60284 : Forces 14 118 12 [1,3,0,8,10,9,6,11,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step103890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103891⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103892⟩, step103893⟩, step103894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103895 : Forces 14 118 13 [1,3,0,8,10,9,6,0,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step103896 : Forces 14 118 13 [1,3,12,8,10,9,6,0,11,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step103897 : Forces 14 118 13 [1,3,0,8,10,9,6,12,11,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step103898 : Forces 14 118 13 [1,3,0,8,10,9,6,0,11,12,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x1b356a1ab4952907128308414420834518828c2),(527,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step103899 : Forces 14 118 13 [1,3,0,8,10,9,6,0,11,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step60285 : Forces 14 118 12 [1,3,0,8,10,9,6,0,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step103895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103896⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103897⟩, True.intro⟩, step103898⟩, step103899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103900 : Forces 14 118 13 [1,3,0,8,10,9,6,0,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step103901 : Forces 14 118 13 [1,3,12,8,10,9,6,0,0,11,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step103902 : Forces 14 118 13 [1,3,0,8,10,9,6,12,0,11,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step103903 : Forces 14 118 13 [1,3,0,8,10,9,6,0,12,11,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x1b356a1ab4952907128308414420834518828c2),(527,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step103904 : Forces 14 118 13 [1,3,0,8,10,9,6,0,0,11,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step60286 : Forces 14 118 12 [1,3,0,8,10,9,6,0,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step103900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103901⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103902⟩, step103903⟩, True.intro⟩, step103904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60287 : Forces 14 118 12 [1,3,0,8,10,9,6,0,0,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step32255 : Forces 14 118 11 [1,3,0,8,10,9,6,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step60282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60283⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60284⟩, step60285⟩, step60286⟩, step60287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60288 : Forces 14 118 12 [1,3,0,8,0,9,6,10,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step60289 : Forces 14 118 12 [1,3,11,8,0,9,6,10,0,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step103905 : Forces 14 118 13 [1,3,0,8,11,9,6,10,0,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step103906 : Forces 14 118 13 [1,3,12,8,11,9,6,10,0,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step103907 : Forces 14 118 13 [1,3,0,8,11,9,6,10,12,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step143914 : Forces 14 118 14 [1,3,0,8,11,9,6,10,0,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step143915 : Forces 14 118 14 [1,3,13,8,11,9,6,10,0,12,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step143916 : Forces 14 118 14 [1,3,0,8,11,9,6,10,13,12,0,5,2] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step143917 : Forces 14 118 14 [1,3,0,8,11,9,6,10,0,12,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step103908 : Forces 14 118 13 [1,3,0,8,11,9,6,10,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step143914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143915⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143916⟩, True.intro⟩, step143917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103909 : Forces 14 118 13 [1,3,0,8,11,9,6,10,0,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step60290 : Forces 14 118 12 [1,3,0,8,11,9,6,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step103905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103906⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103907⟩, step103908⟩, step103909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103910 : Forces 14 118 13 [1,3,0,8,0,9,6,10,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step103911 : Forces 14 118 13 [1,3,12,8,0,9,6,10,11,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step103912 : Forces 14 118 13 [1,3,0,8,12,9,6,10,11,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step143918 : Forces 14 118 14 [1,3,0,8,0,9,6,10,11,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step143919 : Forces 14 118 14 [1,3,13,8,0,9,6,10,11,12,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step143920 : Forces 14 118 14 [1,3,0,8,13,9,6,10,11,12,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step143921 : Forces 14 118 14 [1,3,0,8,0,9,6,10,11,12,13,5,2] [] Required := by
  refine collision 5 8 9 11 25 ?_
  decide +kernel

theorem step103913 : Forces 14 118 13 [1,3,0,8,0,9,6,10,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step143918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143919⟩, True.intro⟩, step143920⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143922 : Forces 14 118 14 [1,3,0,8,0,9,6,10,11,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step143923 : Forces 14 118 14 [1,3,13,8,0,9,6,10,11,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step143924 : Forces 14 118 14 [1,3,0,8,13,9,6,10,11,0,12,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step143925 : Forces 14 118 14 [1,3,0,8,0,9,6,10,11,13,12,5,2] [] Required := by
  refine collision 5 8 9 11 25 ?_
  decide +kernel

theorem step103914 : Forces 14 118 13 [1,3,0,8,0,9,6,10,11,0,12,5,2] [] Required := by
  refine splitGap ?_ step143922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143923⟩, True.intro⟩, step143924⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143925⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60291 : Forces 14 118 12 [1,3,0,8,0,9,6,10,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step103910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103911⟩, True.intro⟩, step103912⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103913⟩, step103914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103915 : Forces 14 118 13 [1,3,0,8,0,9,6,10,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step103916 : Forces 14 118 13 [1,3,12,8,0,9,6,10,0,11,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step143926 : Forces 14 118 14 [1,3,0,8,12,9,6,10,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step143927 : Forces 14 118 14 [1,3,13,8,12,9,6,10,0,11,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step143928 : Forces 14 118 14 [1,3,0,8,12,9,6,10,13,11,0,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step143929 : Forces 14 118 14 [1,3,0,8,12,9,6,10,0,11,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step103917 : Forces 14 118 13 [1,3,0,8,12,9,6,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step143926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143927⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143928⟩, True.intro⟩, step143929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143930 : Forces 14 118 14 [1,3,0,8,0,9,6,10,12,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step143931 : Forces 14 118 14 [1,3,13,8,0,9,6,10,12,11,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step143932 : Forces 14 118 14 [1,3,0,8,13,9,6,10,12,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step143933 : Forces 14 118 14 [1,3,0,8,0,9,6,10,12,11,13,5,2] [] Required := by
  refine priced 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step103918 : Forces 14 118 13 [1,3,0,8,0,9,6,10,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step143930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143931⟩, True.intro⟩, step143932⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143934 : Forces 14 118 14 [1,3,0,8,0,9,6,10,0,11,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step143935 : Forces 14 118 14 [1,3,13,8,0,9,6,10,0,11,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step143936 : Forces 14 118 14 [1,3,0,8,13,9,6,10,0,11,12,5,2] [] Required := by
  refine collision 3 6 9 13 30 ?_
  decide +kernel

theorem step143937 : Forces 14 118 14 [1,3,0,8,0,9,6,10,13,11,12,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step103919 : Forces 14 118 13 [1,3,0,8,0,9,6,10,0,11,12,5,2] [] Required := by
  refine splitGap ?_ step143934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143935⟩, True.intro⟩, step143936⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143937⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60292 : Forces 14 118 12 [1,3,0,8,0,9,6,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step103915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103916⟩, True.intro⟩, step103917⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103918⟩, True.intro⟩, step103919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60293 : Forces 14 118 12 [1,3,0,8,0,9,6,10,0,0,11,5,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step32256 : Forces 14 118 11 [1,3,0,8,0,9,6,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step60288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60289⟩, True.intro⟩, step60290⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60291⟩, step60292⟩, step60293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60294 : Forces 14 118 12 [1,3,0,8,0,9,6,0,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step60295 : Forces 14 118 12 [1,3,11,8,0,9,6,0,10,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step103920 : Forces 14 118 13 [1,3,0,8,11,9,6,0,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step103921 : Forces 14 118 13 [1,3,12,8,11,9,6,0,10,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step103922 : Forces 14 118 13 [1,3,0,8,11,9,6,12,10,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step103923 : Forces 14 118 13 [1,3,0,8,11,9,6,0,10,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step103924 : Forces 14 118 13 [1,3,0,8,11,9,6,0,10,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step60296 : Forces 14 118 12 [1,3,0,8,11,9,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step103920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103921⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103922⟩, True.intro⟩, step103923⟩, step103924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103925 : Forces 14 118 13 [1,3,0,8,0,9,6,11,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step103926 : Forces 14 118 13 [1,3,12,8,0,9,6,11,10,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step103927 : Forces 14 118 13 [1,3,0,8,12,9,6,11,10,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step143938 : Forces 14 118 14 [1,3,0,8,0,9,6,11,10,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step143939 : Forces 14 118 14 [1,3,13,8,0,9,6,11,10,12,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step143940 : Forces 14 118 14 [1,3,0,8,13,9,6,11,10,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step143941 : Forces 14 118 14 [1,3,0,8,0,9,6,11,10,12,13,5,2] [] Required := by
  refine priced 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step103928 : Forces 14 118 13 [1,3,0,8,0,9,6,11,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step143938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143939⟩, True.intro⟩, step143940⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103929 : Forces 14 118 13 [1,3,0,8,0,9,6,11,10,0,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step60297 : Forces 14 118 12 [1,3,0,8,0,9,6,11,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step103925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103926⟩, True.intro⟩, step103927⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103928⟩, step103929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103930 : Forces 14 118 13 [1,3,0,8,0,9,6,0,10,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step103931 : Forces 14 118 13 [1,3,12,8,0,9,6,0,10,11,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step103932 : Forces 14 118 13 [1,3,0,8,12,9,6,0,10,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step143942 : Forces 14 118 14 [1,3,0,8,0,9,6,12,10,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step143943 : Forces 14 118 14 [1,3,13,8,0,9,6,12,10,11,0,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step143944 : Forces 14 118 14 [1,3,0,8,13,9,6,12,10,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step143945 : Forces 14 118 14 [1,3,0,8,0,9,6,12,10,11,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step103933 : Forces 14 118 13 [1,3,0,8,0,9,6,12,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step143942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143943⟩, True.intro⟩, step143944⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143946 : Forces 14 118 14 [1,3,0,8,0,9,6,0,10,11,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step143947 : Forces 14 118 14 [1,3,13,8,0,9,6,0,10,11,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step143948 : Forces 14 118 14 [1,3,0,8,13,9,6,0,10,11,12,5,2] [] Required := by
  refine collision 3 6 9 13 30 ?_
  decide +kernel

theorem step143949 : Forces 14 118 14 [1,3,0,8,0,9,6,13,10,11,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step103934 : Forces 14 118 13 [1,3,0,8,0,9,6,0,10,11,12,5,2] [] Required := by
  refine splitGap ?_ step143946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143947⟩, True.intro⟩, step143948⟩, True.intro⟩, True.intro⟩, step143949⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60298 : Forces 14 118 12 [1,3,0,8,0,9,6,0,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step103930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103931⟩, True.intro⟩, step103932⟩, True.intro⟩, True.intro⟩, step103933⟩, True.intro⟩, True.intro⟩, step103934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103935 : Forces 14 118 13 [1,3,0,8,0,9,6,0,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step103936 : Forces 14 118 13 [1,3,12,8,0,9,6,0,10,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step143950 : Forces 14 118 14 [1,3,0,8,12,9,6,0,10,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step143951 : Forces 14 118 14 [1,3,13,8,12,9,6,0,10,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step143952 : Forces 14 118 14 [1,3,0,8,12,9,6,13,10,0,11,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step143953 : Forces 14 118 14 [1,3,0,8,12,9,6,0,10,13,11,5,2] [] Required := by
  refine collision 3 6 9 12 29 ?_
  decide +kernel

theorem step103937 : Forces 14 118 13 [1,3,0,8,12,9,6,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step143950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143951⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143952⟩, True.intro⟩, step143953⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103938 : Forces 14 118 13 [1,3,0,8,0,9,6,12,10,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step143954 : Forces 14 118 14 [1,3,0,8,0,9,6,0,10,12,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step143955 : Forces 14 118 14 [1,3,13,8,0,9,6,0,10,12,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step143956 : Forces 14 118 14 [1,3,0,8,13,9,6,0,10,12,11,5,2] [] Required := by
  refine collision 3 6 9 13 30 ?_
  decide +kernel

theorem step143957 : Forces 14 118 14 [1,3,0,8,0,9,6,13,10,12,11,5,2] [] Required := by
  refine collision 5 8 9 12 28 ?_
  decide +kernel

theorem step103939 : Forces 14 118 13 [1,3,0,8,0,9,6,0,10,12,11,5,2] [] Required := by
  refine splitGap ?_ step143954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143955⟩, True.intro⟩, step143956⟩, True.intro⟩, True.intro⟩, step143957⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60299 : Forces 14 118 12 [1,3,0,8,0,9,6,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step103935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103936⟩, True.intro⟩, step103937⟩, True.intro⟩, True.intro⟩, step103938⟩, True.intro⟩, step103939⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32257 : Forces 14 118 11 [1,3,0,8,0,9,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step60294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60295⟩, True.intro⟩, step60296⟩, True.intro⟩, True.intro⟩, step60297⟩, True.intro⟩, step60298⟩, step60299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60300 : Forces 14 118 12 [1,3,0,8,0,9,6,0,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step60301 : Forces 14 118 12 [1,3,11,8,0,9,6,0,0,10,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step103940 : Forces 14 118 13 [1,3,0,8,11,9,6,0,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step103941 : Forces 14 118 13 [1,3,12,8,11,9,6,0,0,10,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step143958 : Forces 14 118 14 [1,3,0,8,11,9,6,12,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step143959 : Forces 14 118 14 [1,3,13,8,11,9,6,12,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step143960 : Forces 14 118 14 [1,3,0,8,11,9,6,12,13,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad22c518828c2)] ?_
  decide +kernel

theorem step143961 : Forces 14 118 14 [1,3,0,8,11,9,6,12,0,10,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step103942 : Forces 14 118 13 [1,3,0,8,11,9,6,12,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step143958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143959⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143960⟩, True.intro⟩, step143961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103943 : Forces 14 118 13 [1,3,0,8,11,9,6,0,12,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step103944 : Forces 14 118 13 [1,3,0,8,11,9,6,0,0,10,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step60302 : Forces 14 118 12 [1,3,0,8,11,9,6,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step103940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103942⟩, step103943⟩, True.intro⟩, step103944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103945 : Forces 14 118 13 [1,3,0,8,0,9,6,11,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step103946 : Forces 14 118 13 [1,3,12,8,0,9,6,11,0,10,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step143962 : Forces 14 118 14 [1,3,0,8,12,9,6,11,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step143963 : Forces 14 118 14 [1,3,13,8,12,9,6,11,0,10,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step166257 : Forces 14 118 15 [1,3,0,8,12,9,6,11,13,10,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step166258 : Forces 14 118 15 [1,3,14,8,12,9,6,11,13,10,0,5,2] [] Required := by
  refine collision 2 5 7 10 34 ?_
  decide +kernel

theorem step166259 : Forces 14 118 15 [1,3,0,8,12,9,6,11,13,10,14,5,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step143964 : Forces 14 118 14 [1,3,0,8,12,9,6,11,13,10,0,5,2] [] Required := by
  refine splitGap ?_ step166257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166258⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143965 : Forces 14 118 14 [1,3,0,8,12,9,6,11,0,10,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step103947 : Forces 14 118 13 [1,3,0,8,12,9,6,11,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step143962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143963⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143964⟩, True.intro⟩, step143965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143966 : Forces 14 118 14 [1,3,0,8,0,9,6,11,12,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step143967 : Forces 14 118 14 [1,3,13,8,0,9,6,11,12,10,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step143968 : Forces 14 118 14 [1,3,0,8,13,9,6,11,12,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step143969 : Forces 14 118 14 [1,3,0,8,0,9,6,11,12,10,13,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step103948 : Forces 14 118 13 [1,3,0,8,0,9,6,11,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step143966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143967⟩, True.intro⟩, step143968⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103949 : Forces 14 118 13 [1,3,0,8,0,9,6,11,0,10,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step60303 : Forces 14 118 12 [1,3,0,8,0,9,6,11,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step103945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103946⟩, True.intro⟩, step103947⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103948⟩, True.intro⟩, step103949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103950 : Forces 14 118 13 [1,3,0,8,0,9,6,0,11,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step103951 : Forces 14 118 13 [1,3,12,8,0,9,6,0,11,10,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step103952 : Forces 14 118 13 [1,3,0,8,12,9,6,0,11,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step143970 : Forces 14 118 14 [1,3,0,8,0,9,6,12,11,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step143971 : Forces 14 118 14 [1,3,13,8,0,9,6,12,11,10,0,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step143972 : Forces 14 118 14 [1,3,0,8,13,9,6,12,11,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step143973 : Forces 14 118 14 [1,3,0,8,0,9,6,12,11,10,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step103953 : Forces 14 118 13 [1,3,0,8,0,9,6,12,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step143970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143971⟩, True.intro⟩, step143972⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103954 : Forces 14 118 13 [1,3,0,8,0,9,6,0,11,10,12,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step60304 : Forces 14 118 12 [1,3,0,8,0,9,6,0,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step103950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103951⟩, True.intro⟩, step103952⟩, True.intro⟩, True.intro⟩, step103953⟩, True.intro⟩, True.intro⟩, step103954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60305 : Forces 14 118 12 [1,3,0,8,0,9,6,0,0,10,11,5,2] [] Required := by
  refine priced 6 [(1,p 0xbaa4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step32258 : Forces 14 118 11 [1,3,0,8,0,9,6,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step60300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60301⟩, True.intro⟩, step60302⟩, True.intro⟩, True.intro⟩, step60303⟩, step60304⟩, True.intro⟩, step60305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32259 : Forces 14 118 11 [1,3,0,8,0,9,6,0,0,0,10,5,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step17427 : Forces 14 118 10 [1,3,0,8,0,9,6,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step32253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32254⟩, True.intro⟩, step32255⟩, True.intro⟩, True.intro⟩, step32256⟩, step32257⟩, step32258⟩, step32259⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
