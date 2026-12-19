import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45452 : Forces 13 101 9 [2,1,0,0,0,6,7,0,0,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step45453 : Forces 13 101 9 [2,1,8,0,0,6,7,0,0,0,5,4] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step156877 : Forces 13 101 11 [2,1,0,8,0,6,7,0,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step156878 : Forces 13 101 11 [2,1,10,8,0,6,7,0,0,0,5,4] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step238904 : Forces 13 101 12 [2,1,0,8,10,6,7,0,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step238905 : Forces 13 101 12 [2,1,11,8,10,6,7,0,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a),(1,p 0x6594c941c420c),(1,p 0x329a6420e)] ?_
  decide +kernel

theorem step238906 : Forces 13 101 12 [2,1,0,8,10,6,7,11,0,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step334275 : Forces 13 101 13 [2,1,0,8,10,6,7,0,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step334276 : Forces 13 101 13 [2,1,12,8,10,6,7,0,11,0,5,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step334277 : Forces 13 101 13 [2,1,0,8,10,6,7,12,11,0,5,4] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step334278 : Forces 13 101 13 [2,1,0,8,10,6,7,0,11,12,5,4] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step238907 : Forces 13 101 12 [2,1,0,8,10,6,7,0,11,0,5,4] [] Required := by
  refine splitGap ?_ step334275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334276⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334277⟩, True.intro⟩, step334278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238908 : Forces 13 101 12 [2,1,0,8,10,6,7,0,0,11,5,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step156879 : Forces 13 101 11 [2,1,0,8,10,6,7,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step238904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238905⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238906⟩, step238907⟩, step238908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238909 : Forces 13 101 12 [2,1,0,8,0,6,7,10,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step238910 : Forces 13 101 12 [2,1,11,8,0,6,7,10,0,0,5,4] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a0314a),(3334,p 0x94a4294a)] ?_
  decide +kernel

theorem step238911 : Forces 13 101 12 [2,1,0,8,11,6,7,10,0,0,5,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step334279 : Forces 13 101 13 [2,1,0,8,0,6,7,10,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step334280 : Forces 13 101 13 [2,1,12,8,0,6,7,10,11,0,5,4] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step429306 : Forces 13 101 15 [2,1,0,8,12,6,7,10,11,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step429307 : Forces 13 101 15 [2,1,14,8,12,6,7,10,11,0,5,4] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step429308 : Forces 13 101 15 [2,1,0,8,12,6,7,10,11,14,5,4] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step396558 : Forces 13 101 14 [2,1,0,8,12,6,7,10,11,0,5,4] [] Required := by
  refine splitGap ?_ step429306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334281 : Forces 13 101 13 [2,1,0,8,12,6,7,10,11,0,5,4] [] Required := by
  refine advance 5 7 ?_ step396558
  decide +kernel

theorem step334282 : Forces 13 101 13 [2,1,0,8,0,6,7,10,11,12,5,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step238912 : Forces 13 101 12 [2,1,0,8,0,6,7,10,11,0,5,4] [] Required := by
  refine splitGap ?_ step334279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334280⟩, True.intro⟩, step334281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334283 : Forces 13 101 13 [2,1,0,8,0,6,7,10,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step334284 : Forces 13 101 13 [2,1,12,8,0,6,7,10,0,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step334285 : Forces 13 101 13 [2,1,0,8,12,6,7,10,0,11,5,4] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step334286 : Forces 13 101 13 [2,1,0,8,0,6,7,10,12,11,5,4] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step238913 : Forces 13 101 12 [2,1,0,8,0,6,7,10,0,11,5,4] [] Required := by
  refine splitGap ?_ step334283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334284⟩, True.intro⟩, step334285⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334286⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156880 : Forces 13 101 11 [2,1,0,8,0,6,7,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step238909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238910⟩, True.intro⟩, step238911⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238912⟩, step238913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238914 : Forces 13 101 12 [2,1,0,8,0,6,7,0,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step238915 : Forces 13 101 12 [2,1,11,8,0,6,7,0,10,0,5,4] [] Required := by
  refine priced 8 [(1,p 0x193149264a0e21061e3148),(1,p 0x16a51321071a2948)] ?_
  decide +kernel

theorem step334287 : Forces 13 101 13 [2,1,0,8,11,6,7,0,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step334288 : Forces 13 101 13 [2,1,12,8,11,6,7,0,10,0,5,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step334289 : Forces 13 101 13 [2,1,0,8,11,6,7,12,10,0,5,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step334290 : Forces 13 101 13 [2,1,0,8,11,6,7,0,10,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step238916 : Forces 13 101 12 [2,1,0,8,11,6,7,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step334287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334288⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334289⟩, True.intro⟩, step334290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334291 : Forces 13 101 13 [2,1,0,8,0,6,7,11,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step334292 : Forces 13 101 13 [2,1,12,8,0,6,7,11,10,0,5,4] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step334293 : Forces 13 101 13 [2,1,0,8,12,6,7,11,10,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step334294 : Forces 13 101 13 [2,1,0,8,0,6,7,11,10,12,5,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step238917 : Forces 13 101 12 [2,1,0,8,0,6,7,11,10,0,5,4] [] Required := by
  refine splitGap ?_ step334291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334292⟩, True.intro⟩, step334293⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334295 : Forces 13 101 13 [2,1,0,8,0,6,7,0,10,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step334296 : Forces 13 101 13 [2,1,12,8,0,6,7,0,10,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step334297 : Forces 13 101 13 [2,1,0,8,12,6,7,0,10,11,5,4] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step334298 : Forces 13 101 13 [2,1,0,8,0,6,7,12,10,11,5,4] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step238918 : Forces 13 101 12 [2,1,0,8,0,6,7,0,10,11,5,4] [] Required := by
  refine splitGap ?_ step334295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334296⟩, True.intro⟩, step334297⟩, True.intro⟩, True.intro⟩, step334298⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156881 : Forces 13 101 11 [2,1,0,8,0,6,7,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step238914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238915⟩, True.intro⟩, step238916⟩, True.intro⟩, True.intro⟩, step238917⟩, True.intro⟩, step238918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238919 : Forces 13 101 12 [2,1,0,8,0,6,7,0,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step238920 : Forces 13 101 12 [2,1,11,8,0,6,7,0,0,10,5,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step238921 : Forces 13 101 12 [2,1,0,8,11,6,7,0,0,10,5,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step334299 : Forces 13 101 13 [2,1,0,8,0,6,7,11,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step334300 : Forces 13 101 13 [2,1,12,8,0,6,7,11,0,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step334301 : Forces 13 101 13 [2,1,0,8,12,6,7,11,0,10,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step429309 : Forces 13 101 15 [2,1,0,8,0,6,7,11,12,10,5,4] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step429310 : Forces 13 101 15 [2,1,14,8,0,6,7,11,12,10,5,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step429311 : Forces 13 101 15 [2,1,0,8,14,6,7,11,12,10,5,4] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step396559 : Forces 13 101 14 [2,1,0,8,0,6,7,11,12,10,5,4] [] Required := by
  refine splitGap ?_ step429309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429310⟩, True.intro⟩, step429311⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334302 : Forces 13 101 13 [2,1,0,8,0,6,7,11,12,10,5,4] [] Required := by
  refine advance 5 7 ?_ step396559
  decide +kernel

theorem step238922 : Forces 13 101 12 [2,1,0,8,0,6,7,11,0,10,5,4] [] Required := by
  refine splitGap ?_ step334299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334300⟩, True.intro⟩, step334301⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334302⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334303 : Forces 13 101 13 [2,1,0,8,0,6,7,0,11,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step334304 : Forces 13 101 13 [2,1,12,8,0,6,7,0,11,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step334305 : Forces 13 101 13 [2,1,0,8,12,6,7,0,11,10,5,4] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step334306 : Forces 13 101 13 [2,1,0,8,0,6,7,12,11,10,5,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step238923 : Forces 13 101 12 [2,1,0,8,0,6,7,0,11,10,5,4] [] Required := by
  refine splitGap ?_ step334303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334304⟩, True.intro⟩, step334305⟩, True.intro⟩, True.intro⟩, step334306⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156882 : Forces 13 101 11 [2,1,0,8,0,6,7,0,0,10,5,4] [] Required := by
  refine splitGap ?_ step238919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238920⟩, True.intro⟩, step238921⟩, True.intro⟩, True.intro⟩, step238922⟩, step238923⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93662 : Forces 13 101 10 [2,1,0,8,0,6,7,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step156877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156878⟩, True.intro⟩, step156879⟩, True.intro⟩, True.intro⟩, step156880⟩, step156881⟩, step156882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45454 : Forces 13 101 9 [2,1,0,8,0,6,7,0,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93662
  decide +kernel

theorem step156883 : Forces 13 101 11 [2,1,0,0,8,6,7,0,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step156884 : Forces 13 101 11 [2,1,10,0,8,6,7,0,0,0,5,4] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step238924 : Forces 13 101 12 [2,1,0,10,8,6,7,0,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step238925 : Forces 13 101 12 [2,1,11,10,8,6,7,0,0,0,5,4] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step238926 : Forces 13 101 12 [2,1,0,10,8,6,7,11,0,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step334307 : Forces 13 101 13 [2,1,0,10,8,6,7,0,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step334308 : Forces 13 101 13 [2,1,12,10,8,6,7,0,11,0,5,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step334309 : Forces 13 101 13 [2,1,0,10,8,6,7,12,11,0,5,4] [] Required := by
  refine priced 10005 [(667,p 0x19314918a40c51c5a8c3c718838c2),(666,p 0x5294)] ?_
  decide +kernel

theorem step334310 : Forces 13 101 13 [2,1,0,10,8,6,7,0,11,12,5,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step238927 : Forces 13 101 12 [2,1,0,10,8,6,7,0,11,0,5,4] [] Required := by
  refine splitGap ?_ step334307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334308⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334309⟩, True.intro⟩, step334310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334311 : Forces 13 101 13 [2,1,0,10,8,6,7,0,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step334312 : Forces 13 101 13 [2,1,12,10,8,6,7,0,0,11,5,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step334313 : Forces 13 101 13 [2,1,0,10,8,6,7,12,0,11,5,4] [] Required := by
  refine priced 3 [(1,p 0x2a4a501c318818c2)] ?_
  decide +kernel

theorem step443325 : Forces 13 101 16 [2,1,0,10,8,6,7,0,12,11,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step443326 : Forces 13 101 16 [2,1,15,10,8,6,7,0,12,11,5,4] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step443327 : Forces 13 101 16 [2,1,0,10,8,6,7,15,12,11,5,4] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step429312 : Forces 13 101 15 [2,1,0,10,8,6,7,0,12,11,5,4] [] Required := by
  refine splitGap ?_ step443325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443327⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396560 : Forces 13 101 14 [2,1,0,10,8,6,7,0,12,11,5,4] [] Required := by
  refine advance 4 6 ?_ step429312
  decide +kernel

theorem step334314 : Forces 13 101 13 [2,1,0,10,8,6,7,0,12,11,5,4] [] Required := by
  refine advance 5 7 ?_ step396560
  decide +kernel

theorem step238928 : Forces 13 101 12 [2,1,0,10,8,6,7,0,0,11,5,4] [] Required := by
  refine splitGap ?_ step334311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334312⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334313⟩, step334314⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156885 : Forces 13 101 11 [2,1,0,10,8,6,7,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step238924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238926⟩, step238927⟩, step238928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238929 : Forces 13 101 12 [2,1,0,0,8,6,7,10,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step238930 : Forces 13 101 12 [2,1,11,0,8,6,7,10,0,0,5,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step334315 : Forces 13 101 13 [2,1,0,11,8,6,7,10,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step334316 : Forces 13 101 13 [2,1,12,11,8,6,7,10,0,0,5,4] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step334317 : Forces 13 101 13 [2,1,0,11,8,6,7,10,12,0,5,4] [] Required := by
  refine priced 10005 [(667,p 0x19314918a40c51c5a8c3c718838c2),(666,p 0x5294)] ?_
  decide +kernel

theorem step334318 : Forces 13 101 13 [2,1,0,11,8,6,7,10,0,12,5,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step238931 : Forces 13 101 12 [2,1,0,11,8,6,7,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step334315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334316⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334317⟩, step334318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238932 : Forces 13 101 12 [2,1,0,0,8,6,7,10,11,0,5,4] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step238933 : Forces 13 101 12 [2,1,0,0,8,6,7,10,0,11,5,4] [] Required := by
  refine priced 10000 [(3333,p 0x14948b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step156886 : Forces 13 101 11 [2,1,0,0,8,6,7,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step238929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238930⟩, step238931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238932⟩, step238933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238934 : Forces 13 101 12 [2,1,0,0,8,6,7,0,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step238935 : Forces 13 101 12 [2,1,11,0,8,6,7,0,10,0,5,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step334319 : Forces 13 101 13 [2,1,0,11,8,6,7,0,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step334320 : Forces 13 101 13 [2,1,12,11,8,6,7,0,10,0,5,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step334321 : Forces 13 101 13 [2,1,0,11,8,6,7,12,10,0,5,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step334322 : Forces 13 101 13 [2,1,0,11,8,6,7,0,10,12,5,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step238936 : Forces 13 101 12 [2,1,0,11,8,6,7,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step334319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334321⟩, True.intro⟩, step334322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238937 : Forces 13 101 12 [2,1,0,0,8,6,7,11,10,0,5,4] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step238938 : Forces 13 101 12 [2,1,0,0,8,6,7,0,10,11,5,4] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step156887 : Forces 13 101 11 [2,1,0,0,8,6,7,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step238934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238935⟩, step238936⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238937⟩, True.intro⟩, step238938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156888 : Forces 13 101 11 [2,1,0,0,8,6,7,0,0,10,5,4] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(3334,p 0x4c84202108)] ?_
  decide +kernel

theorem step93663 : Forces 13 101 10 [2,1,0,0,8,6,7,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step156883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156884⟩, step156885⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156886⟩, step156887⟩, step156888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45455 : Forces 13 101 9 [2,1,0,0,8,6,7,0,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93663
  decide +kernel

theorem step156889 : Forces 13 101 11 [2,1,0,0,0,6,7,8,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step156890 : Forces 13 101 11 [2,1,10,0,0,6,7,8,0,0,5,4] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step238939 : Forces 13 101 12 [2,1,0,10,0,6,7,8,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step238940 : Forces 13 101 12 [2,1,11,10,0,6,7,8,0,0,5,4] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step238941 : Forces 13 101 12 [2,1,0,10,11,6,7,8,0,0,5,4] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step334323 : Forces 13 101 13 [2,1,0,10,0,6,7,8,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step334324 : Forces 13 101 13 [2,1,12,10,0,6,7,8,11,0,5,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step429313 : Forces 13 101 15 [2,1,0,10,12,6,7,8,11,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step429314 : Forces 13 101 15 [2,1,14,10,12,6,7,8,11,0,5,4] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step429315 : Forces 13 101 15 [2,1,0,10,12,6,7,8,11,14,5,4] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step396561 : Forces 13 101 14 [2,1,0,10,12,6,7,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step429313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429314⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334325 : Forces 13 101 13 [2,1,0,10,12,6,7,8,11,0,5,4] [] Required := by
  refine advance 5 7 ?_ step396561
  decide +kernel

theorem step334326 : Forces 13 101 13 [2,1,0,10,0,6,7,8,11,12,5,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step238942 : Forces 13 101 12 [2,1,0,10,0,6,7,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step334323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334324⟩, True.intro⟩, step334325⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334327 : Forces 13 101 13 [2,1,0,10,0,6,7,8,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step334328 : Forces 13 101 13 [2,1,12,10,0,6,7,8,0,11,5,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step429316 : Forces 13 101 15 [2,1,0,10,12,6,7,8,0,11,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429317 : Forces 13 101 15 [2,1,14,10,12,6,7,8,0,11,5,4] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step429318 : Forces 13 101 15 [2,1,0,10,12,6,7,8,14,11,5,4] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step396562 : Forces 13 101 14 [2,1,0,10,12,6,7,8,0,11,5,4] [] Required := by
  refine splitGap ?_ step429316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429317⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334329 : Forces 13 101 13 [2,1,0,10,12,6,7,8,0,11,5,4] [] Required := by
  refine advance 5 7 ?_ step396562
  decide +kernel

theorem step334330 : Forces 13 101 13 [2,1,0,10,0,6,7,8,12,11,5,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step238943 : Forces 13 101 12 [2,1,0,10,0,6,7,8,0,11,5,4] [] Required := by
  refine splitGap ?_ step334327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334328⟩, True.intro⟩, step334329⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334330⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156891 : Forces 13 101 11 [2,1,0,10,0,6,7,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step238939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238940⟩, True.intro⟩, step238941⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238942⟩, step238943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238944 : Forces 13 101 12 [2,1,0,0,10,6,7,8,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step238945 : Forces 13 101 12 [2,1,11,0,10,6,7,8,0,0,5,4] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step238946 : Forces 13 101 12 [2,1,0,11,10,6,7,8,0,0,5,4] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step334331 : Forces 13 101 13 [2,1,0,0,10,6,7,8,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step334332 : Forces 13 101 13 [2,1,12,0,10,6,7,8,11,0,5,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step429319 : Forces 13 101 15 [2,1,0,12,10,6,7,8,11,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step429320 : Forces 13 101 15 [2,1,14,12,10,6,7,8,11,0,5,4] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step429321 : Forces 13 101 15 [2,1,0,12,10,6,7,8,11,14,5,4] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step396563 : Forces 13 101 14 [2,1,0,12,10,6,7,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step429319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334333 : Forces 13 101 13 [2,1,0,12,10,6,7,8,11,0,5,4] [] Required := by
  refine advance 5 7 ?_ step396563
  decide +kernel

theorem step334334 : Forces 13 101 13 [2,1,0,0,10,6,7,8,11,12,5,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step238947 : Forces 13 101 12 [2,1,0,0,10,6,7,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step334331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334332⟩, step334333⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238948 : Forces 13 101 12 [2,1,0,0,10,6,7,8,0,11,5,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step156892 : Forces 13 101 11 [2,1,0,0,10,6,7,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step238944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238945⟩, step238946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238947⟩, step238948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238949 : Forces 13 101 12 [2,1,0,0,0,6,7,8,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step238950 : Forces 13 101 12 [2,1,11,0,0,6,7,8,10,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step334335 : Forces 13 101 13 [2,1,0,11,0,6,7,8,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step334336 : Forces 13 101 13 [2,1,12,11,0,6,7,8,10,0,5,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step334337 : Forces 13 101 13 [2,1,0,11,12,6,7,8,10,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step334338 : Forces 13 101 13 [2,1,0,11,0,6,7,8,10,12,5,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step238951 : Forces 13 101 12 [2,1,0,11,0,6,7,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step334335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334336⟩, True.intro⟩, step334337⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334339 : Forces 13 101 13 [2,1,0,0,11,6,7,8,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step334340 : Forces 13 101 13 [2,1,12,0,11,6,7,8,10,0,5,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step429322 : Forces 13 101 15 [2,1,0,12,11,6,7,8,10,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step429323 : Forces 13 101 15 [2,1,14,12,11,6,7,8,10,0,5,4] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step429324 : Forces 13 101 15 [2,1,0,12,11,6,7,8,10,14,5,4] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step396564 : Forces 13 101 14 [2,1,0,12,11,6,7,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step429322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429323⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334341 : Forces 13 101 13 [2,1,0,12,11,6,7,8,10,0,5,4] [] Required := by
  refine advance 5 7 ?_ step396564
  decide +kernel

theorem step334342 : Forces 13 101 13 [2,1,0,0,11,6,7,8,10,12,5,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step238952 : Forces 13 101 12 [2,1,0,0,11,6,7,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step334339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334340⟩, step334341⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238953 : Forces 13 101 12 [2,1,0,0,0,6,7,8,10,11,5,4] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step156893 : Forces 13 101 11 [2,1,0,0,0,6,7,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step238949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238950⟩, step238951⟩, step238952⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156894 : Forces 13 101 11 [2,1,0,0,0,6,7,8,0,10,5,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step93664 : Forces 13 101 10 [2,1,0,0,0,6,7,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step156889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156890⟩, step156891⟩, step156892⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156893⟩, step156894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45456 : Forces 13 101 9 [2,1,0,0,0,6,7,8,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93664
  decide +kernel

theorem step156895 : Forces 13 101 11 [2,1,0,0,0,6,7,0,8,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step156896 : Forces 13 101 11 [2,1,10,0,0,6,7,0,8,0,5,4] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step238954 : Forces 13 101 12 [2,1,0,10,0,6,7,0,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step238955 : Forces 13 101 12 [2,1,11,10,0,6,7,0,8,0,5,4] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e21061e3148),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step334343 : Forces 13 101 13 [2,1,0,10,11,6,7,0,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step334344 : Forces 13 101 13 [2,1,12,10,11,6,7,0,8,0,5,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step334345 : Forces 13 101 13 [2,1,0,10,11,6,7,12,8,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step334346 : Forces 13 101 13 [2,1,0,10,11,6,7,0,8,12,5,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step238956 : Forces 13 101 12 [2,1,0,10,11,6,7,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step334343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334345⟩, True.intro⟩, step334346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334347 : Forces 13 101 13 [2,1,0,10,0,6,7,11,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step334348 : Forces 13 101 13 [2,1,12,10,0,6,7,11,8,0,5,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step334349 : Forces 13 101 13 [2,1,0,10,12,6,7,11,8,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step334350 : Forces 13 101 13 [2,1,0,10,0,6,7,11,8,12,5,4] [] Required := by
  refine priced 10000 [(526,p 0x2241482c418820c2),(1053,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step238957 : Forces 13 101 12 [2,1,0,10,0,6,7,11,8,0,5,4] [] Required := by
  refine splitGap ?_ step334347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334348⟩, True.intro⟩, step334349⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334351 : Forces 13 101 13 [2,1,0,10,0,6,7,0,8,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step334352 : Forces 13 101 13 [2,1,12,10,0,6,7,0,8,11,5,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step334353 : Forces 13 101 13 [2,1,0,10,12,6,7,0,8,11,5,4] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step334354 : Forces 13 101 13 [2,1,0,10,0,6,7,12,8,11,5,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step238958 : Forces 13 101 12 [2,1,0,10,0,6,7,0,8,11,5,4] [] Required := by
  refine splitGap ?_ step334351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334352⟩, True.intro⟩, step334353⟩, True.intro⟩, True.intro⟩, step334354⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156897 : Forces 13 101 11 [2,1,0,10,0,6,7,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step238954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238955⟩, True.intro⟩, step238956⟩, True.intro⟩, True.intro⟩, step238957⟩, True.intro⟩, step238958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238959 : Forces 13 101 12 [2,1,0,0,10,6,7,0,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step238960 : Forces 13 101 12 [2,1,11,0,10,6,7,0,8,0,5,4] [] Required := by
  refine priced 10002 [(1429,p 0x64c524992838841868841842082102),(1428,p 0x14a5084202108),(1429,p 0x4210)] ?_
  decide +kernel

theorem step334355 : Forces 13 101 13 [2,1,0,11,10,6,7,0,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step334356 : Forces 13 101 13 [2,1,12,11,10,6,7,0,8,0,5,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step334357 : Forces 13 101 13 [2,1,0,11,10,6,7,12,8,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step334358 : Forces 13 101 13 [2,1,0,11,10,6,7,0,8,12,5,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step238961 : Forces 13 101 12 [2,1,0,11,10,6,7,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step334355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334357⟩, True.intro⟩, step334358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334359 : Forces 13 101 13 [2,1,0,0,10,6,7,11,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step334360 : Forces 13 101 13 [2,1,12,0,10,6,7,11,8,0,5,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step429325 : Forces 13 101 15 [2,1,0,12,10,6,7,11,8,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step429326 : Forces 13 101 15 [2,1,14,12,10,6,7,11,8,0,5,4] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step429327 : Forces 13 101 15 [2,1,0,12,10,6,7,11,8,14,5,4] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step396565 : Forces 13 101 14 [2,1,0,12,10,6,7,11,8,0,5,4] [] Required := by
  refine splitGap ?_ step429325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334361 : Forces 13 101 13 [2,1,0,12,10,6,7,11,8,0,5,4] [] Required := by
  refine advance 5 7 ?_ step396565
  decide +kernel

theorem step334362 : Forces 13 101 13 [2,1,0,0,10,6,7,11,8,12,5,4] [] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step238962 : Forces 13 101 12 [2,1,0,0,10,6,7,11,8,0,5,4] [] Required := by
  refine splitGap ?_ step334359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334360⟩, step334361⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238963 : Forces 13 101 12 [2,1,0,0,10,6,7,0,8,11,5,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step156898 : Forces 13 101 11 [2,1,0,0,10,6,7,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step238959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238960⟩, step238961⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238962⟩, True.intro⟩, step238963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238964 : Forces 13 101 12 [2,1,0,0,0,6,7,10,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step238965 : Forces 13 101 12 [2,1,11,0,0,6,7,10,8,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step334363 : Forces 13 101 13 [2,1,0,11,0,6,7,10,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step334364 : Forces 13 101 13 [2,1,12,11,0,6,7,10,8,0,5,4] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step334365 : Forces 13 101 13 [2,1,0,11,12,6,7,10,8,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step334366 : Forces 13 101 13 [2,1,0,11,0,6,7,10,8,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step238966 : Forces 13 101 12 [2,1,0,11,0,6,7,10,8,0,5,4] [] Required := by
  refine splitGap ?_ step334363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334364⟩, True.intro⟩, step334365⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238967 : Forces 13 101 12 [2,1,0,0,11,6,7,10,8,0,5,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step238968 : Forces 13 101 12 [2,1,0,0,0,6,7,10,8,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step156899 : Forces 13 101 11 [2,1,0,0,0,6,7,10,8,0,5,4] [] Required := by
  refine splitGap ?_ step238964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238965⟩, step238966⟩, step238967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238969 : Forces 13 101 12 [2,1,0,0,0,6,7,0,8,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step238970 : Forces 13 101 12 [2,1,11,0,0,6,7,0,8,10,5,4] [] Required := by
  refine priced 8 [(1,p 0x264a0e21061e68841842082102),(1,p 0x1321071a2908)] ?_
  decide +kernel

theorem step238971 : Forces 13 101 12 [2,1,0,11,0,6,7,0,8,10,5,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step334367 : Forces 13 101 13 [2,1,0,0,11,6,7,0,8,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step334368 : Forces 13 101 13 [2,1,12,0,11,6,7,0,8,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step334369 : Forces 13 101 13 [2,1,0,12,11,6,7,0,8,10,5,4] [] Required := by
  refine collision 3 5 8 11 23 ?_
  decide +kernel

theorem step334370 : Forces 13 101 13 [2,1,0,0,11,6,7,12,8,10,5,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step238972 : Forces 13 101 12 [2,1,0,0,11,6,7,0,8,10,5,4] [] Required := by
  refine splitGap ?_ step334367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334368⟩, step334369⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334370⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238973 : Forces 13 101 12 [2,1,0,0,0,6,7,11,8,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step156900 : Forces 13 101 11 [2,1,0,0,0,6,7,0,8,10,5,4] [] Required := by
  refine splitGap ?_ step238969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238970⟩, step238971⟩, step238972⟩, True.intro⟩, True.intro⟩, step238973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93665 : Forces 13 101 10 [2,1,0,0,0,6,7,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step156895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156896⟩, step156897⟩, step156898⟩, True.intro⟩, True.intro⟩, step156899⟩, True.intro⟩, step156900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45457 : Forces 13 101 9 [2,1,0,0,0,6,7,0,8,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93665
  decide +kernel

theorem step45458 : Forces 13 101 9 [2,1,0,0,0,6,7,0,0,8,5,4] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step20052 : Forces 13 101 8 [2,1,0,0,0,6,7,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step45452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45453⟩, step45454⟩, step45455⟩, True.intro⟩, True.intro⟩, step45456⟩, step45457⟩, step45458⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
