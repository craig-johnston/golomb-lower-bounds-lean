import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step140305 : Forces 13 101 11 [1,4,0,9,0,0,3,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step217900 : Forces 13 101 12 [1,4,10,9,0,0,3,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step311035 : Forces 13 101 13 [1,4,10,9,11,0,3,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step311036 : Forces 13 101 13 [1,4,10,9,11,12,3,0,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step311037 : Forces 13 101 13 [1,4,10,9,11,0,3,12,7,0,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step311038 : Forces 13 101 13 [1,4,10,9,11,0,3,0,7,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step217901 : Forces 13 101 12 [1,4,10,9,11,0,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step311035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311036⟩, True.intro⟩, step311037⟩, True.intro⟩, step311038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217902 : Forces 13 101 12 [1,4,10,9,0,11,3,0,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step217903 : Forces 13 101 12 [1,4,10,9,0,0,3,11,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step217904 : Forces 13 101 12 [1,4,10,9,0,0,3,0,7,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step140306 : Forces 13 101 11 [1,4,10,9,0,0,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step217900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217901⟩, step217902⟩, True.intro⟩, step217903⟩, True.intro⟩, step217904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217905 : Forces 13 101 12 [1,4,0,9,10,0,3,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step311039 : Forces 13 101 13 [1,4,11,9,10,0,3,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step311040 : Forces 13 101 13 [1,4,11,9,10,12,3,0,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step311041 : Forces 13 101 13 [1,4,11,9,10,0,3,12,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step311042 : Forces 13 101 13 [1,4,11,9,10,0,3,0,7,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step217906 : Forces 13 101 12 [1,4,11,9,10,0,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step311039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311040⟩, True.intro⟩, step311041⟩, True.intro⟩, step311042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311043 : Forces 13 101 13 [1,4,0,9,10,11,3,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step311044 : Forces 13 101 13 [1,4,12,9,10,11,3,0,7,0,6,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step311045 : Forces 13 101 13 [1,4,0,9,10,11,3,12,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step311046 : Forces 13 101 13 [1,4,0,9,10,11,3,0,7,12,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step217907 : Forces 13 101 12 [1,4,0,9,10,11,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step311043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311044⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311045⟩, True.intro⟩, step311046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311047 : Forces 13 101 13 [1,4,0,9,10,0,3,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step311048 : Forces 13 101 13 [1,4,12,9,10,0,3,11,7,0,6,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step382485 : Forces 13 101 14 [1,4,0,9,10,12,3,11,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step382486 : Forces 13 101 14 [1,4,13,9,10,12,3,11,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step382487 : Forces 13 101 14 [1,4,0,9,10,12,3,11,7,13,6,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step311049 : Forces 13 101 13 [1,4,0,9,10,12,3,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step382485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382486⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311050 : Forces 13 101 13 [1,4,0,9,10,0,3,11,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step217908 : Forces 13 101 12 [1,4,0,9,10,0,3,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step311047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311048⟩, True.intro⟩, True.intro⟩, step311049⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217909 : Forces 13 101 12 [1,4,0,9,10,0,3,0,7,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step140307 : Forces 13 101 11 [1,4,0,9,10,0,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step217905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217906⟩, True.intro⟩, True.intro⟩, step217907⟩, True.intro⟩, step217908⟩, True.intro⟩, step217909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217910 : Forces 13 101 12 [1,4,0,9,0,10,3,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step311051 : Forces 13 101 13 [1,4,11,9,0,10,3,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step311052 : Forces 13 101 13 [1,4,11,9,12,10,3,0,7,0,6,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step311053 : Forces 13 101 13 [1,4,11,9,0,10,3,12,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step311054 : Forces 13 101 13 [1,4,11,9,0,10,3,0,7,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step217911 : Forces 13 101 12 [1,4,11,9,0,10,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step311051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311052⟩, True.intro⟩, True.intro⟩, step311053⟩, True.intro⟩, step311054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311055 : Forces 13 101 13 [1,4,0,9,11,10,3,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step311056 : Forces 13 101 13 [1,4,12,9,11,10,3,0,7,0,6,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step421260 : Forces 13 101 15 [1,4,0,9,11,10,3,12,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step421261 : Forces 13 101 15 [1,4,14,9,11,10,3,12,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step421262 : Forces 13 101 15 [1,4,0,9,11,10,3,12,7,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step382488 : Forces 13 101 14 [1,4,0,9,11,10,3,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step421260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421261⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311057 : Forces 13 101 13 [1,4,0,9,11,10,3,12,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step382488
  decide +kernel

theorem step311058 : Forces 13 101 13 [1,4,0,9,11,10,3,0,7,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step217912 : Forces 13 101 12 [1,4,0,9,11,10,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step311055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311056⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311057⟩, True.intro⟩, step311058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311059 : Forces 13 101 13 [1,4,0,9,0,10,3,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step311060 : Forces 13 101 13 [1,4,12,9,0,10,3,11,7,0,6,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step311061 : Forces 13 101 13 [1,4,0,9,12,10,3,11,7,0,6,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step311062 : Forces 13 101 13 [1,4,0,9,0,10,3,11,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step217913 : Forces 13 101 12 [1,4,0,9,0,10,3,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step311059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311060⟩, True.intro⟩, step311061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311063 : Forces 13 101 13 [1,4,0,9,0,10,3,0,7,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step311064 : Forces 13 101 13 [1,4,12,9,0,10,3,0,7,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step421263 : Forces 13 101 15 [1,4,0,9,12,10,3,0,7,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step421264 : Forces 13 101 15 [1,4,14,9,12,10,3,0,7,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step421265 : Forces 13 101 15 [1,4,0,9,12,10,3,14,7,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step382489 : Forces 13 101 14 [1,4,0,9,12,10,3,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step421263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421264⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311065 : Forces 13 101 13 [1,4,0,9,12,10,3,0,7,11,6,2] [] Required := by
  refine advance 5 7 ?_ step382489
  decide +kernel

theorem step311066 : Forces 13 101 13 [1,4,0,9,0,10,3,12,7,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step217914 : Forces 13 101 12 [1,4,0,9,0,10,3,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step311063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311064⟩, True.intro⟩, step311065⟩, True.intro⟩, True.intro⟩, step311066⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140308 : Forces 13 101 11 [1,4,0,9,0,10,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step217910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217911⟩, True.intro⟩, step217912⟩, True.intro⟩, True.intro⟩, step217913⟩, True.intro⟩, step217914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217915 : Forces 13 101 12 [1,4,0,9,0,0,3,10,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step217916 : Forces 13 101 12 [1,4,11,9,0,0,3,10,7,0,6,2] [] Required := by
  refine collision 2 4 6 9 20 ?_
  decide +kernel

theorem step217917 : Forces 13 101 12 [1,4,0,9,11,0,3,10,7,0,6,2] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step311067 : Forces 13 101 13 [1,4,0,9,0,11,3,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step311068 : Forces 13 101 13 [1,4,12,9,0,11,3,10,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step439771 : Forces 13 101 16 [1,4,0,9,12,11,3,10,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439772 : Forces 13 101 16 [1,4,15,9,12,11,3,10,7,0,6,2] [] Required := by
  refine collision 0 3 6 9 20 ?_
  decide +kernel

theorem step439773 : Forces 13 101 16 [1,4,0,9,12,11,3,10,7,15,6,2] [] Required := by
  refine collision 4 6 9 12 23 ?_
  decide +kernel

theorem step421266 : Forces 13 101 15 [1,4,0,9,12,11,3,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step439771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439772⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382490 : Forces 13 101 14 [1,4,0,9,12,11,3,10,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step421266
  decide +kernel

theorem step311069 : Forces 13 101 13 [1,4,0,9,12,11,3,10,7,0,6,2] [] Required := by
  refine advance 6 8 ?_ step382490
  decide +kernel

theorem step311070 : Forces 13 101 13 [1,4,0,9,0,11,3,10,7,12,6,2] [] Required := by
  refine collision 6 9 9 12 20 ?_
  decide +kernel

theorem step217918 : Forces 13 101 12 [1,4,0,9,0,11,3,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step311067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311068⟩, True.intro⟩, step311069⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217919 : Forces 13 101 12 [1,4,0,9,0,0,3,10,7,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step140309 : Forces 13 101 11 [1,4,0,9,0,0,3,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step217915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217916⟩, True.intro⟩, step217917⟩, step217918⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217920 : Forces 13 101 12 [1,4,0,9,0,0,3,0,7,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step217921 : Forces 13 101 12 [1,4,11,9,0,0,3,0,7,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step311071 : Forces 13 101 13 [1,4,0,9,11,0,3,0,7,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step311072 : Forces 13 101 13 [1,4,12,9,11,0,3,0,7,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step311073 : Forces 13 101 13 [1,4,0,9,11,12,3,0,7,10,6,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step311074 : Forces 13 101 13 [1,4,0,9,11,0,3,12,7,10,6,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step217922 : Forces 13 101 12 [1,4,0,9,11,0,3,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step311071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311072⟩, True.intro⟩, True.intro⟩, step311073⟩, True.intro⟩, step311074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311075 : Forces 13 101 13 [1,4,0,9,0,11,3,0,7,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step311076 : Forces 13 101 13 [1,4,12,9,0,11,3,0,7,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step311077 : Forces 13 101 13 [1,4,0,9,12,11,3,0,7,10,6,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step311078 : Forces 13 101 13 [1,4,0,9,0,11,3,12,7,10,6,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step217923 : Forces 13 101 12 [1,4,0,9,0,11,3,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step311075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311076⟩, True.intro⟩, step311077⟩, True.intro⟩, True.intro⟩, step311078⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217924 : Forces 13 101 12 [1,4,0,9,0,0,3,11,7,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step140310 : Forces 13 101 11 [1,4,0,9,0,0,3,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step217920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217921⟩, True.intro⟩, step217922⟩, step217923⟩, True.intro⟩, step217924⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79770 : Forces 13 101 10 [1,4,0,9,0,0,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step140305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140306⟩, True.intro⟩, step140307⟩, step140308⟩, True.intro⟩, step140309⟩, True.intro⟩, step140310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140311 : Forces 13 101 11 [1,4,0,0,9,0,3,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step217925 : Forces 13 101 12 [1,4,10,0,9,0,3,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step311079 : Forces 13 101 13 [1,4,10,11,9,0,3,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step311080 : Forces 13 101 13 [1,4,10,11,9,12,3,0,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step311081 : Forces 13 101 13 [1,4,10,11,9,0,3,12,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step311082 : Forces 13 101 13 [1,4,10,11,9,0,3,0,7,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step217926 : Forces 13 101 12 [1,4,10,11,9,0,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step311079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311080⟩, True.intro⟩, step311081⟩, True.intro⟩, step311082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217927 : Forces 13 101 12 [1,4,10,0,9,11,3,0,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step217928 : Forces 13 101 12 [1,4,10,0,9,0,3,11,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step217929 : Forces 13 101 12 [1,4,10,0,9,0,3,0,7,11,6,2] [] Required := by
  refine priced 8 [(1,p 0x264a0e3c731458841842082102),(1,p 0x992838f1cc5162106)] ?_
  decide +kernel

theorem step140312 : Forces 13 101 11 [1,4,10,0,9,0,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step217925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step217926⟩, True.intro⟩, step217927⟩, True.intro⟩, step217928⟩, True.intro⟩, step217929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217930 : Forces 13 101 12 [1,4,0,10,9,0,3,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step311083 : Forces 13 101 13 [1,4,11,10,9,0,3,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step311084 : Forces 13 101 13 [1,4,11,10,9,12,3,0,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step311085 : Forces 13 101 13 [1,4,11,10,9,0,3,12,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step311086 : Forces 13 101 13 [1,4,11,10,9,0,3,0,7,12,6,2] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step217931 : Forces 13 101 12 [1,4,11,10,9,0,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step311083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311084⟩, True.intro⟩, step311085⟩, True.intro⟩, step311086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311087 : Forces 13 101 13 [1,4,0,10,9,11,3,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step382491 : Forces 13 101 14 [1,4,12,10,9,11,3,0,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step382492 : Forces 13 101 14 [1,4,12,10,9,11,3,13,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step382493 : Forces 13 101 14 [1,4,12,10,9,11,3,0,7,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step311088 : Forces 13 101 13 [1,4,12,10,9,11,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step382491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382492⟩, True.intro⟩, step382493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311089 : Forces 13 101 13 [1,4,0,10,9,11,3,12,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step311090 : Forces 13 101 13 [1,4,0,10,9,11,3,0,7,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step217932 : Forces 13 101 12 [1,4,0,10,9,11,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step311087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311088⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311089⟩, True.intro⟩, step311090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311091 : Forces 13 101 13 [1,4,0,10,9,0,3,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step382494 : Forces 13 101 14 [1,4,12,10,9,0,3,11,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step382495 : Forces 13 101 14 [1,4,12,10,9,13,3,11,7,0,6,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step382496 : Forces 13 101 14 [1,4,12,10,9,0,3,11,7,13,6,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step311092 : Forces 13 101 13 [1,4,12,10,9,0,3,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step382494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382495⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311093 : Forces 13 101 13 [1,4,0,10,9,12,3,11,7,0,6,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step311094 : Forces 13 101 13 [1,4,0,10,9,0,3,11,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step217933 : Forces 13 101 12 [1,4,0,10,9,0,3,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step311091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311092⟩, True.intro⟩, True.intro⟩, step311093⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217934 : Forces 13 101 12 [1,4,0,10,9,0,3,0,7,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step140313 : Forces 13 101 11 [1,4,0,10,9,0,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step217930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217931⟩, True.intro⟩, True.intro⟩, step217932⟩, True.intro⟩, step217933⟩, True.intro⟩, step217934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217935 : Forces 13 101 12 [1,4,0,0,9,10,3,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step311095 : Forces 13 101 13 [1,4,11,0,9,10,3,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step421267 : Forces 13 101 15 [1,4,11,12,9,10,3,0,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step421268 : Forces 13 101 15 [1,4,11,12,9,10,3,14,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step421269 : Forces 13 101 15 [1,4,11,12,9,10,3,0,7,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step382497 : Forces 13 101 14 [1,4,11,12,9,10,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step421267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421268⟩, True.intro⟩, step421269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311096 : Forces 13 101 13 [1,4,11,12,9,10,3,0,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step382497
  decide +kernel

theorem step311097 : Forces 13 101 13 [1,4,11,0,9,10,3,12,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step311098 : Forces 13 101 13 [1,4,11,0,9,10,3,0,7,12,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step217936 : Forces 13 101 12 [1,4,11,0,9,10,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step311095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311096⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311097⟩, True.intro⟩, step311098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311099 : Forces 13 101 13 [1,4,0,11,9,10,3,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step421270 : Forces 13 101 15 [1,4,12,11,9,10,3,0,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step421271 : Forces 13 101 15 [1,4,12,11,9,10,3,14,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step421272 : Forces 13 101 15 [1,4,12,11,9,10,3,0,7,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step382498 : Forces 13 101 14 [1,4,12,11,9,10,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step421270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421271⟩, True.intro⟩, step421272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311100 : Forces 13 101 13 [1,4,12,11,9,10,3,0,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step382498
  decide +kernel

theorem step311101 : Forces 13 101 13 [1,4,0,11,9,10,3,12,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step311102 : Forces 13 101 13 [1,4,0,11,9,10,3,0,7,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step217937 : Forces 13 101 12 [1,4,0,11,9,10,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step311099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311100⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311101⟩, True.intro⟩, step311102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311103 : Forces 13 101 13 [1,4,0,0,9,10,3,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step439774 : Forces 13 101 16 [1,4,12,0,9,10,3,11,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step439775 : Forces 13 101 16 [1,4,12,15,9,10,3,11,7,0,6,2] [] Required := by
  refine collision 1 4 5 9 31 ?_
  decide +kernel

theorem step439776 : Forces 13 101 16 [1,4,12,0,9,10,3,11,7,15,6,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step421273 : Forces 13 101 15 [1,4,12,0,9,10,3,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step439774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439775⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382499 : Forces 13 101 14 [1,4,12,0,9,10,3,11,7,0,6,2] [] Required := by
  refine advance 6 8 ?_ step421273
  decide +kernel

theorem step311104 : Forces 13 101 13 [1,4,12,0,9,10,3,11,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step382499
  decide +kernel

theorem step311105 : Forces 13 101 13 [1,4,0,12,9,10,3,11,7,0,6,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step311106 : Forces 13 101 13 [1,4,0,0,9,10,3,11,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step217938 : Forces 13 101 12 [1,4,0,0,9,10,3,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step311103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311104⟩, step311105⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217939 : Forces 13 101 12 [1,4,0,0,9,10,3,0,7,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step140314 : Forces 13 101 11 [1,4,0,0,9,10,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step217935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217936⟩, step217937⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217938⟩, True.intro⟩, step217939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217940 : Forces 13 101 12 [1,4,0,0,9,0,3,10,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step311107 : Forces 13 101 13 [1,4,11,0,9,0,3,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step421274 : Forces 13 101 15 [1,4,11,12,9,0,3,10,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step421275 : Forces 13 101 15 [1,4,11,12,9,14,3,10,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step421276 : Forces 13 101 15 [1,4,11,12,9,0,3,10,7,14,6,2] [] Required := by
  refine collision 6 9 9 11 20 ?_
  decide +kernel

theorem step382500 : Forces 13 101 14 [1,4,11,12,9,0,3,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step421274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421275⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311108 : Forces 13 101 13 [1,4,11,12,9,0,3,10,7,0,6,2] [] Required := by
  refine advance 6 8 ?_ step382500
  decide +kernel

theorem step311109 : Forces 13 101 13 [1,4,11,0,9,12,3,10,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step311110 : Forces 13 101 13 [1,4,11,0,9,0,3,10,7,12,6,2] [] Required := by
  refine collision 6 9 9 12 20 ?_
  decide +kernel

theorem step217941 : Forces 13 101 12 [1,4,11,0,9,0,3,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step311107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311108⟩, True.intro⟩, step311109⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217942 : Forces 13 101 12 [1,4,0,11,9,0,3,10,7,0,6,2] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step217943 : Forces 13 101 12 [1,4,0,0,9,11,3,10,7,0,6,2] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step217944 : Forces 13 101 12 [1,4,0,0,9,0,3,10,7,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step140315 : Forces 13 101 11 [1,4,0,0,9,0,3,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step217940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217941⟩, step217942⟩, True.intro⟩, step217943⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217945 : Forces 13 101 12 [1,4,0,0,9,0,3,0,7,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step217946 : Forces 13 101 12 [1,4,11,0,9,0,3,0,7,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step311111 : Forces 13 101 13 [1,4,0,11,9,0,3,0,7,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step311112 : Forces 13 101 13 [1,4,12,11,9,0,3,0,7,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step382501 : Forces 13 101 14 [1,4,0,11,9,12,3,0,7,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step382502 : Forces 13 101 14 [1,4,13,11,9,12,3,0,7,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step382503 : Forces 13 101 14 [1,4,0,11,9,12,3,13,7,10,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step311113 : Forces 13 101 13 [1,4,0,11,9,12,3,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step382501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382502⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382503⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311114 : Forces 13 101 13 [1,4,0,11,9,0,3,12,7,10,6,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step217947 : Forces 13 101 12 [1,4,0,11,9,0,3,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step311111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311112⟩, True.intro⟩, True.intro⟩, step311113⟩, True.intro⟩, step311114⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217948 : Forces 13 101 12 [1,4,0,0,9,11,3,0,7,10,6,2] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step217949 : Forces 13 101 12 [1,4,0,0,9,0,3,11,7,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step140316 : Forces 13 101 11 [1,4,0,0,9,0,3,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step217945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217946⟩, step217947⟩, True.intro⟩, step217948⟩, True.intro⟩, step217949⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79771 : Forces 13 101 10 [1,4,0,0,9,0,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step140311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140312⟩, step140313⟩, True.intro⟩, step140314⟩, True.intro⟩, step140315⟩, True.intro⟩, step140316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140317 : Forces 13 101 11 [1,4,0,0,0,9,3,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step217950 : Forces 13 101 12 [1,4,10,0,0,9,3,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step382504 : Forces 13 101 14 [1,4,10,11,0,9,3,0,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step382505 : Forces 13 101 14 [1,4,10,11,13,9,3,0,7,0,6,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step382506 : Forces 13 101 14 [1,4,10,11,0,9,3,13,7,0,6,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step382507 : Forces 13 101 14 [1,4,10,11,0,9,3,0,7,13,6,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step311115 : Forces 13 101 13 [1,4,10,11,0,9,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step382504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382505⟩, True.intro⟩, True.intro⟩, step382506⟩, True.intro⟩, step382507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217951 : Forces 13 101 12 [1,4,10,11,0,9,3,0,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step311115
  decide +kernel

theorem step382508 : Forces 13 101 14 [1,4,10,0,11,9,3,0,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step382509 : Forces 13 101 14 [1,4,10,13,11,9,3,0,7,0,6,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step382510 : Forces 13 101 14 [1,4,10,0,11,9,3,13,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step382511 : Forces 13 101 14 [1,4,10,0,11,9,3,0,7,13,6,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step311116 : Forces 13 101 13 [1,4,10,0,11,9,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step382508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step382509⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382510⟩, True.intro⟩, step382511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217952 : Forces 13 101 12 [1,4,10,0,11,9,3,0,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step311116
  decide +kernel

theorem step217953 : Forces 13 101 12 [1,4,10,0,0,9,3,11,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step217954 : Forces 13 101 12 [1,4,10,0,0,9,3,0,7,11,6,2] [] Required := by
  refine priced 1 [(1,p 0x2108162108)] ?_
  decide +kernel

theorem step140318 : Forces 13 101 11 [1,4,10,0,0,9,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step217950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step217951⟩, step217952⟩, True.intro⟩, True.intro⟩, step217953⟩, True.intro⟩, step217954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217955 : Forces 13 101 12 [1,4,0,10,0,9,3,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step382512 : Forces 13 101 14 [1,4,11,10,0,9,3,0,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step382513 : Forces 13 101 14 [1,4,11,10,13,9,3,0,7,0,6,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step382514 : Forces 13 101 14 [1,4,11,10,0,9,3,13,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step382515 : Forces 13 101 14 [1,4,11,10,0,9,3,0,7,13,6,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step311117 : Forces 13 101 13 [1,4,11,10,0,9,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step382512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382513⟩, True.intro⟩, True.intro⟩, step382514⟩, True.intro⟩, step382515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217956 : Forces 13 101 12 [1,4,11,10,0,9,3,0,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step311117
  decide +kernel

theorem step382516 : Forces 13 101 14 [1,4,0,10,11,9,3,0,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step382517 : Forces 13 101 14 [1,4,13,10,11,9,3,0,7,0,6,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step382518 : Forces 13 101 14 [1,4,0,10,11,9,3,13,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step382519 : Forces 13 101 14 [1,4,0,10,11,9,3,0,7,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step311118 : Forces 13 101 13 [1,4,0,10,11,9,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step382516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382517⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382518⟩, True.intro⟩, step382519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217957 : Forces 13 101 12 [1,4,0,10,11,9,3,0,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step311118
  decide +kernel

theorem step382520 : Forces 13 101 14 [1,4,0,10,0,9,3,11,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step382521 : Forces 13 101 14 [1,4,13,10,0,9,3,11,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step382522 : Forces 13 101 14 [1,4,0,10,13,9,3,11,7,0,6,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step382523 : Forces 13 101 14 [1,4,0,10,0,9,3,11,7,13,6,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step311119 : Forces 13 101 13 [1,4,0,10,0,9,3,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step382520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382521⟩, True.intro⟩, step382522⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217958 : Forces 13 101 12 [1,4,0,10,0,9,3,11,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step311119
  decide +kernel

theorem step382524 : Forces 13 101 14 [1,4,0,10,0,9,3,0,7,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step382525 : Forces 13 101 14 [1,4,13,10,0,9,3,0,7,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step421277 : Forces 13 101 15 [1,4,0,10,13,9,3,0,7,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step421278 : Forces 13 101 15 [1,4,14,10,13,9,3,0,7,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step421279 : Forces 13 101 15 [1,4,0,10,13,9,3,14,7,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step382526 : Forces 13 101 14 [1,4,0,10,13,9,3,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step421277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421279⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382527 : Forces 13 101 14 [1,4,0,10,0,9,3,13,7,11,6,2] [] Required := by
  refine priced 10003 [(556,p 0x22414824418820c2),(1111,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step311120 : Forces 13 101 13 [1,4,0,10,0,9,3,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step382524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382525⟩, True.intro⟩, step382526⟩, True.intro⟩, True.intro⟩, step382527⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217959 : Forces 13 101 12 [1,4,0,10,0,9,3,0,7,11,6,2] [] Required := by
  refine advance 5 7 ?_ step311120
  decide +kernel

theorem step140319 : Forces 13 101 11 [1,4,0,10,0,9,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step217955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217956⟩, True.intro⟩, step217957⟩, True.intro⟩, True.intro⟩, step217958⟩, True.intro⟩, step217959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217960 : Forces 13 101 12 [1,4,0,0,10,9,3,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step382528 : Forces 13 101 14 [1,4,11,0,10,9,3,0,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step421280 : Forces 13 101 15 [1,4,11,13,10,9,3,0,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step421281 : Forces 13 101 15 [1,4,11,13,10,9,3,14,7,0,6,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step421282 : Forces 13 101 15 [1,4,11,13,10,9,3,0,7,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step382529 : Forces 13 101 14 [1,4,11,13,10,9,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step421280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421281⟩, True.intro⟩, step421282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382530 : Forces 13 101 14 [1,4,11,0,10,9,3,13,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step382531 : Forces 13 101 14 [1,4,11,0,10,9,3,0,7,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step311121 : Forces 13 101 13 [1,4,11,0,10,9,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step382528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step382529⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382530⟩, True.intro⟩, step382531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217961 : Forces 13 101 12 [1,4,11,0,10,9,3,0,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step311121
  decide +kernel

theorem step382532 : Forces 13 101 14 [1,4,0,11,10,9,3,0,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step421283 : Forces 13 101 15 [1,4,13,11,10,9,3,0,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step421284 : Forces 13 101 15 [1,4,13,11,10,9,3,14,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step421285 : Forces 13 101 15 [1,4,13,11,10,9,3,0,7,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step382533 : Forces 13 101 14 [1,4,13,11,10,9,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step421283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421284⟩, True.intro⟩, step421285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421286 : Forces 13 101 15 [1,4,0,11,10,9,3,13,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step421287 : Forces 13 101 15 [1,4,14,11,10,9,3,13,7,0,6,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step421288 : Forces 13 101 15 [1,4,0,11,10,9,3,13,7,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step382534 : Forces 13 101 14 [1,4,0,11,10,9,3,13,7,0,6,2] [] Required := by
  refine splitGap ?_ step421286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421287⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382535 : Forces 13 101 14 [1,4,0,11,10,9,3,0,7,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step311122 : Forces 13 101 13 [1,4,0,11,10,9,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step382532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382533⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382534⟩, True.intro⟩, step382535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217962 : Forces 13 101 12 [1,4,0,11,10,9,3,0,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step311122
  decide +kernel

theorem step382536 : Forces 13 101 14 [1,4,0,0,10,9,3,11,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step382537 : Forces 13 101 14 [1,4,13,0,10,9,3,11,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step382538 : Forces 13 101 14 [1,4,0,13,10,9,3,11,7,0,6,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step382539 : Forces 13 101 14 [1,4,0,0,10,9,3,11,7,13,6,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step311123 : Forces 13 101 13 [1,4,0,0,10,9,3,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step382536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382537⟩, step382538⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217963 : Forces 13 101 12 [1,4,0,0,10,9,3,11,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step311123
  decide +kernel

theorem step217964 : Forces 13 101 12 [1,4,0,0,10,9,3,0,7,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step140320 : Forces 13 101 11 [1,4,0,0,10,9,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step217960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217961⟩, step217962⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217963⟩, True.intro⟩, step217964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217965 : Forces 13 101 12 [1,4,0,0,0,9,3,10,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step217966 : Forces 13 101 12 [1,4,11,0,0,9,3,10,7,0,6,2] [] Required := by
  refine priced 2 [(1,p 0x294a1a2108),(1,p 0xa5282108)] ?_
  decide +kernel

theorem step421289 : Forces 13 101 15 [1,4,0,11,0,9,3,10,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step421290 : Forces 13 101 15 [1,4,14,11,0,9,3,10,7,0,6,2] [] Required := by
  refine collision 1 4 5 9 29 ?_
  decide +kernel

theorem step439777 : Forces 13 101 16 [1,4,0,11,14,9,3,10,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439778 : Forces 13 101 16 [1,4,15,11,14,9,3,10,7,0,6,2] [] Required := by
  refine collision 0 3 6 9 20 ?_
  decide +kernel

theorem step439779 : Forces 13 101 16 [1,4,0,11,14,9,3,10,7,15,6,2] [] Required := by
  refine collision 4 6 9 12 23 ?_
  decide +kernel

theorem step421291 : Forces 13 101 15 [1,4,0,11,14,9,3,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step439777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439778⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421292 : Forces 13 101 15 [1,4,0,11,0,9,3,10,7,14,6,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step382540 : Forces 13 101 14 [1,4,0,11,0,9,3,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step421289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421290⟩, True.intro⟩, step421291⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311124 : Forces 13 101 13 [1,4,0,11,0,9,3,10,7,0,6,2] [] Required := by
  refine advance 6 8 ?_ step382540
  decide +kernel

theorem step217967 : Forces 13 101 12 [1,4,0,11,0,9,3,10,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step311124
  decide +kernel

theorem step217968 : Forces 13 101 12 [1,4,0,0,11,9,3,10,7,0,6,2] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step217969 : Forces 13 101 12 [1,4,0,0,0,9,3,10,7,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step140321 : Forces 13 101 11 [1,4,0,0,0,9,3,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step217965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217966⟩, step217967⟩, step217968⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217970 : Forces 13 101 12 [1,4,0,0,0,9,3,0,7,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step217971 : Forces 13 101 12 [1,4,11,0,0,9,3,0,7,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step382541 : Forces 13 101 14 [1,4,0,11,0,9,3,0,7,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step382542 : Forces 13 101 14 [1,4,13,11,0,9,3,0,7,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step382543 : Forces 13 101 14 [1,4,0,11,13,9,3,0,7,10,6,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step382544 : Forces 13 101 14 [1,4,0,11,0,9,3,13,7,10,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step311125 : Forces 13 101 13 [1,4,0,11,0,9,3,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step382541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382542⟩, True.intro⟩, step382543⟩, True.intro⟩, True.intro⟩, step382544⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217972 : Forces 13 101 12 [1,4,0,11,0,9,3,0,7,10,6,2] [] Required := by
  refine advance 5 7 ?_ step311125
  decide +kernel

theorem step217973 : Forces 13 101 12 [1,4,0,0,11,9,3,0,7,10,6,2] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step217974 : Forces 13 101 12 [1,4,0,0,0,9,3,11,7,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step140322 : Forces 13 101 11 [1,4,0,0,0,9,3,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step217970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217971⟩, step217972⟩, step217973⟩, True.intro⟩, True.intro⟩, step217974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79772 : Forces 13 101 10 [1,4,0,0,0,9,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step140317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140318⟩, step140319⟩, step140320⟩, True.intro⟩, True.intro⟩, step140321⟩, True.intro⟩, step140322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140323 : Forces 13 101 11 [1,4,0,0,0,0,3,9,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step140324 : Forces 13 101 11 [1,4,10,0,0,0,3,9,7,0,6,2] [] Required := by
  refine priced 2 [(1,p 0xa5287962108),(1,p 0x294a162108)] ?_
  decide +kernel

theorem step217975 : Forces 13 101 12 [1,4,0,10,0,0,3,9,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step217976 : Forces 13 101 12 [1,4,11,10,0,0,3,9,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step382545 : Forces 13 101 14 [1,4,0,10,11,0,3,9,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step421293 : Forces 13 101 15 [1,4,13,10,11,0,3,9,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step421294 : Forces 13 101 15 [1,4,13,10,11,14,3,9,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step421295 : Forces 13 101 15 [1,4,13,10,11,0,3,9,7,14,6,2] [] Required := by
  refine collision 1 4 8 11 27 ?_
  decide +kernel

theorem step382546 : Forces 13 101 14 [1,4,13,10,11,0,3,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step421293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421294⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382547 : Forces 13 101 14 [1,4,0,10,11,13,3,9,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step382548 : Forces 13 101 14 [1,4,0,10,11,0,3,9,7,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step311126 : Forces 13 101 13 [1,4,0,10,11,0,3,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step382545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382546⟩, True.intro⟩, True.intro⟩, step382547⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217977 : Forces 13 101 12 [1,4,0,10,11,0,3,9,7,0,6,2] [] Required := by
  refine advance 6 8 ?_ step311126
  decide +kernel

theorem step382549 : Forces 13 101 14 [1,4,0,10,0,11,3,9,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step382550 : Forces 13 101 14 [1,4,13,10,0,11,3,9,7,0,6,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step382551 : Forces 13 101 14 [1,4,0,10,13,11,3,9,7,0,6,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step382552 : Forces 13 101 14 [1,4,0,10,0,11,3,9,7,13,6,2] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step311127 : Forces 13 101 13 [1,4,0,10,0,11,3,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step382549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382550⟩, True.intro⟩, step382551⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217978 : Forces 13 101 12 [1,4,0,10,0,11,3,9,7,0,6,2] [] Required := by
  refine advance 6 8 ?_ step311127
  decide +kernel

theorem step217979 : Forces 13 101 12 [1,4,0,10,0,0,3,9,7,11,6,2] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step140325 : Forces 13 101 11 [1,4,0,10,0,0,3,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step217975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217976⟩, True.intro⟩, step217977⟩, step217978⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217980 : Forces 13 101 12 [1,4,0,0,10,0,3,9,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step217981 : Forces 13 101 12 [1,4,11,0,10,0,3,9,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step382553 : Forces 13 101 14 [1,4,0,11,10,0,3,9,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step421296 : Forces 13 101 15 [1,4,13,11,10,0,3,9,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step421297 : Forces 13 101 15 [1,4,13,11,10,14,3,9,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step421298 : Forces 13 101 15 [1,4,13,11,10,0,3,9,7,14,6,2] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step382554 : Forces 13 101 14 [1,4,13,11,10,0,3,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step421296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421297⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382555 : Forces 13 101 14 [1,4,0,11,10,13,3,9,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step382556 : Forces 13 101 14 [1,4,0,11,10,0,3,9,7,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step311128 : Forces 13 101 13 [1,4,0,11,10,0,3,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step382553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382554⟩, True.intro⟩, True.intro⟩, step382555⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217982 : Forces 13 101 12 [1,4,0,11,10,0,3,9,7,0,6,2] [] Required := by
  refine advance 6 8 ?_ step311128
  decide +kernel

theorem step382557 : Forces 13 101 14 [1,4,0,0,10,11,3,9,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step382558 : Forces 13 101 14 [1,4,13,0,10,11,3,9,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step382559 : Forces 13 101 14 [1,4,0,13,10,11,3,9,7,0,6,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step382560 : Forces 13 101 14 [1,4,0,0,10,11,3,9,7,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step311129 : Forces 13 101 13 [1,4,0,0,10,11,3,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step382557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382558⟩, step382559⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217983 : Forces 13 101 12 [1,4,0,0,10,11,3,9,7,0,6,2] [] Required := by
  refine advance 6 8 ?_ step311129
  decide +kernel

theorem step217984 : Forces 13 101 12 [1,4,0,0,10,0,3,9,7,11,6,2] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step140326 : Forces 13 101 11 [1,4,0,0,10,0,3,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step217980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217981⟩, step217982⟩, True.intro⟩, step217983⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217985 : Forces 13 101 12 [1,4,0,0,0,10,3,9,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step217986 : Forces 13 101 12 [1,4,11,0,0,10,3,9,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step421299 : Forces 13 101 15 [1,4,0,11,0,10,3,9,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step421300 : Forces 13 101 15 [1,4,14,11,0,10,3,9,7,0,6,2] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step439780 : Forces 13 101 16 [1,4,0,11,14,10,3,9,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439781 : Forces 13 101 16 [1,4,15,11,14,10,3,9,7,0,6,2] [] Required := by
  refine collision 1 3 6 9 19 ?_
  decide +kernel

theorem step439782 : Forces 13 101 16 [1,4,0,11,14,10,3,9,7,15,6,2] [] Required := by
  refine collision 5 8 8 10 22 ?_
  decide +kernel

theorem step421301 : Forces 13 101 15 [1,4,0,11,14,10,3,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step439780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439781⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421302 : Forces 13 101 15 [1,4,0,11,0,10,3,9,7,14,6,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step382561 : Forces 13 101 14 [1,4,0,11,0,10,3,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step421299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421300⟩, True.intro⟩, step421301⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311130 : Forces 13 101 13 [1,4,0,11,0,10,3,9,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step382561
  decide +kernel

theorem step217987 : Forces 13 101 12 [1,4,0,11,0,10,3,9,7,0,6,2] [] Required := by
  refine advance 6 8 ?_ step311130
  decide +kernel

theorem step421303 : Forces 13 101 15 [1,4,0,0,11,10,3,9,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step421304 : Forces 13 101 15 [1,4,14,0,11,10,3,9,7,0,6,2] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step439783 : Forces 13 101 16 [1,4,0,14,11,10,3,9,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439784 : Forces 13 101 16 [1,4,15,14,11,10,3,9,7,0,6,2] [] Required := by
  refine collision 1 3 6 9 19 ?_
  decide +kernel

theorem step439785 : Forces 13 101 16 [1,4,0,14,11,10,3,9,7,15,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step421305 : Forces 13 101 15 [1,4,0,14,11,10,3,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step439783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439784⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421306 : Forces 13 101 15 [1,4,0,0,11,10,3,9,7,14,6,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step382562 : Forces 13 101 14 [1,4,0,0,11,10,3,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step421303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421304⟩, step421305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311131 : Forces 13 101 13 [1,4,0,0,11,10,3,9,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step382562
  decide +kernel

theorem step217988 : Forces 13 101 12 [1,4,0,0,11,10,3,9,7,0,6,2] [] Required := by
  refine advance 6 8 ?_ step311131
  decide +kernel

theorem step217989 : Forces 13 101 12 [1,4,0,0,0,10,3,9,7,11,6,2] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step140327 : Forces 13 101 11 [1,4,0,0,0,10,3,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step217985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217986⟩, step217987⟩, step217988⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140328 : Forces 13 101 11 [1,4,0,0,0,0,3,9,7,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step79773 : Forces 13 101 10 [1,4,0,0,0,0,3,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step140323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140324⟩, step140325⟩, step140326⟩, step140327⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140328⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
