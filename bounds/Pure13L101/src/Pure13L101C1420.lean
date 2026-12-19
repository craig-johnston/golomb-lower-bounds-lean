import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40034 : Forces 13 101 9 [1,4,0,0,7,0,6,0,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step83408 : Forces 13 101 10 [1,4,8,0,7,0,6,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step83409 : Forces 13 101 10 [1,4,8,9,7,0,6,0,3,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32c98a493250722398a),(1,p 0x32c94a493250722398a)] ?_
  decide +kernel

theorem step144275 : Forces 13 101 11 [1,4,8,0,7,9,6,0,3,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98a499250712830841478a41852082902),(1,p 0x1964c524992838841868841842082102),(1,p 0x3262944c841c2908)] ?_
  decide +kernel

theorem step144276 : Forces 13 101 11 [1,4,8,10,7,9,6,0,3,0,0,2] [] Required := by
  refine collision 1 4 4 7 22 ?_
  decide +kernel

theorem step144277 : Forces 13 101 11 [1,4,8,0,7,9,6,10,3,0,0,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step144278 : Forces 13 101 11 [1,4,8,0,7,9,6,0,3,10,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step144279 : Forces 13 101 11 [1,4,8,0,7,9,6,0,3,0,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step83410 : Forces 13 101 10 [1,4,8,0,7,9,6,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step144275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144276⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144277⟩, True.intro⟩, step144278⟩, step144279⟩, True.intro⟩
  decide +kernel

theorem step83411 : Forces 13 101 10 [1,4,8,0,7,0,6,9,3,0,0,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step83412 : Forces 13 101 10 [1,4,8,0,7,0,6,0,3,9,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step144280 : Forces 13 101 11 [1,4,8,0,7,0,6,0,3,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step144281 : Forces 13 101 11 [1,4,8,10,7,0,6,0,3,0,9,2] [] Required := by
  refine priced 9998 [(1034,p 0x1931492a4a0e4c73143188),(345,p 0xc96a49325071e318a),(345,p 0x2e52924c941c398c)] ?_
  decide +kernel

theorem step422997 : Forces 13 101 15 [1,4,8,0,7,10,6,0,3,0,9,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step422998 : Forces 13 101 15 [1,4,8,14,7,10,6,0,3,0,9,2] [] Required := by
  refine priced 10000 [(526,p 0x64c524a9283894184a0a),(1053,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step422999 : Forces 13 101 15 [1,4,8,0,7,10,6,14,3,0,9,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step423000 : Forces 13 101 15 [1,4,8,0,7,10,6,0,3,14,9,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step385694 : Forces 13 101 14 [1,4,8,0,7,10,6,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step422997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step422998⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422999⟩, True.intro⟩, step423000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315788 : Forces 13 101 13 [1,4,8,0,7,10,6,0,3,0,9,2] [] Required := by
  refine advance 0 3 ?_ step385694
  decide +kernel

theorem step222434 : Forces 13 101 12 [1,4,8,0,7,10,6,0,3,0,9,2] [] Required := by
  refine advance 1 3 ?_ step315788
  decide +kernel

theorem step144282 : Forces 13 101 11 [1,4,8,0,7,10,6,0,3,0,9,2] [] Required := by
  refine advance 10 12 ?_ step222434
  decide +kernel

theorem step144283 : Forces 13 101 11 [1,4,8,0,7,0,6,10,3,0,9,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step144284 : Forces 13 101 11 [1,4,8,0,7,0,6,0,3,10,9,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step83413 : Forces 13 101 10 [1,4,8,0,7,0,6,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step144280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144281⟩, True.intro⟩, step144282⟩, True.intro⟩, step144283⟩, True.intro⟩, step144284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40035 : Forces 13 101 9 [1,4,8,0,7,0,6,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83409⟩, True.intro⟩, step83410⟩, True.intro⟩, step83411⟩, True.intro⟩, step83412⟩, step83413⟩, True.intro⟩
  decide +kernel

theorem step83414 : Forces 13 101 10 [1,4,0,8,7,0,6,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831439882c518828c2),(1,p 0x6593149264a0e447314318824418820c2),(1,p 0xc98a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step83415 : Forces 13 101 10 [1,4,9,8,7,0,6,0,3,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32c98a493250722398a),(1,p 0x32c94a493250722398a)] ?_
  decide +kernel

theorem step83416 : Forces 13 101 10 [1,4,0,8,7,9,6,0,3,0,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step83417 : Forces 13 101 10 [1,4,0,8,7,0,6,9,3,0,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step144285 : Forces 13 101 11 [1,4,0,8,7,0,6,0,3,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step144286 : Forces 13 101 11 [1,4,10,8,7,0,6,0,3,9,0,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step144287 : Forces 13 101 11 [1,4,0,8,7,10,6,0,3,9,0,2] [] Required := by
  refine priced 10000 [(278,p 0xc98b50c5a4c9483894184a0a2c518828c2),(833,p 0x64c5a862d254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step144288 : Forces 13 101 11 [1,4,0,8,7,0,6,10,3,9,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step144289 : Forces 13 101 11 [1,4,0,8,7,0,6,0,3,9,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step83418 : Forces 13 101 10 [1,4,0,8,7,0,6,0,3,9,0,2] [] Required := by
  refine splitGap ?_ step144285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144286⟩, True.intro⟩, True.intro⟩, step144287⟩, True.intro⟩, step144288⟩, True.intro⟩, True.intro⟩, step144289⟩, True.intro⟩
  decide +kernel

theorem step144290 : Forces 13 101 11 [1,4,0,8,7,0,6,0,3,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step144291 : Forces 13 101 11 [1,4,10,8,7,0,6,0,3,0,9,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step315789 : Forces 13 101 13 [1,4,0,8,7,10,6,0,3,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315790 : Forces 13 101 13 [1,4,12,8,7,10,6,0,3,0,9,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step315791 : Forces 13 101 13 [1,4,0,8,7,10,6,12,3,0,9,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step315792 : Forces 13 101 13 [1,4,0,8,7,10,6,0,3,12,9,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step222435 : Forces 13 101 12 [1,4,0,8,7,10,6,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step315789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315790⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315791⟩, True.intro⟩, step315792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144292 : Forces 13 101 11 [1,4,0,8,7,10,6,0,3,0,9,2] [] Required := by
  refine advance 10 12 ?_ step222435
  decide +kernel

theorem step144293 : Forces 13 101 11 [1,4,0,8,7,0,6,10,3,0,9,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520528e4c9314398834518828c2),(527,p 0x64c52462904c831431882c518828c2)] ?_
  decide +kernel

theorem step315793 : Forces 13 101 13 [1,4,0,8,7,0,6,0,3,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step315794 : Forces 13 101 13 [1,4,12,8,7,0,6,0,3,10,9,2] [] Required := by
  refine collision 1 4 8 12 24 ?_
  decide +kernel

theorem step315795 : Forces 13 101 13 [1,4,0,8,7,12,6,0,3,10,9,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step315796 : Forces 13 101 13 [1,4,0,8,7,0,6,12,3,10,9,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step222436 : Forces 13 101 12 [1,4,0,8,7,0,6,0,3,10,9,2] [] Required := by
  refine splitGap ?_ step315793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315794⟩, True.intro⟩, True.intro⟩, step315795⟩, True.intro⟩, step315796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144294 : Forces 13 101 11 [1,4,0,8,7,0,6,0,3,10,9,2] [] Required := by
  refine advance 10 12 ?_ step222436
  decide +kernel

theorem step83419 : Forces 13 101 10 [1,4,0,8,7,0,6,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step144290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144291⟩, True.intro⟩, True.intro⟩, step144292⟩, True.intro⟩, step144293⟩, True.intro⟩, step144294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40036 : Forces 13 101 9 [1,4,0,8,7,0,6,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83415⟩, True.intro⟩, True.intro⟩, step83416⟩, True.intro⟩, step83417⟩, True.intro⟩, step83418⟩, step83419⟩, True.intro⟩
  decide +kernel

theorem step83420 : Forces 13 101 10 [1,4,0,0,7,8,6,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step83421 : Forces 13 101 10 [1,4,9,0,7,8,6,0,3,0,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step144295 : Forces 13 101 11 [1,4,0,9,7,8,6,0,3,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c524c928389418420a2c518828c2),(1,p 0xcb262924c941c420c24418820c2),(1,p 0x19314a26420e1c318818c2)] ?_
  decide +kernel

theorem step144296 : Forces 13 101 11 [1,4,10,9,7,8,6,0,3,0,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step144297 : Forces 13 101 11 [1,4,0,9,7,8,6,10,3,0,0,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step144298 : Forces 13 101 11 [1,4,0,9,7,8,6,0,3,10,0,2] [] Required := by
  refine priced 10003 [(1429,p 0x64c5a862d254941c4a0c2c418820c2),(714,p 0x62d6)] ?_
  decide +kernel

theorem step222437 : Forces 13 101 12 [1,4,0,9,7,8,6,0,3,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step222438 : Forces 13 101 12 [1,4,11,9,7,8,6,0,3,0,10,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step222439 : Forces 13 101 12 [1,4,0,9,7,8,6,11,3,0,10,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step222440 : Forces 13 101 12 [1,4,0,9,7,8,6,0,3,11,10,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step144299 : Forces 13 101 11 [1,4,0,9,7,8,6,0,3,0,10,2] [] Required := by
  refine splitGap ?_ step222437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222438⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222439⟩, True.intro⟩, step222440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83422 : Forces 13 101 10 [1,4,0,9,7,8,6,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step144295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144296⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144297⟩, True.intro⟩, step144298⟩, step144299⟩, True.intro⟩
  decide +kernel

theorem step83423 : Forces 13 101 10 [1,4,0,0,7,8,6,9,3,0,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step144300 : Forces 13 101 11 [1,4,0,0,7,8,6,0,3,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step144301 : Forces 13 101 11 [1,4,10,0,7,8,6,0,3,9,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step222441 : Forces 13 101 12 [1,4,0,10,7,8,6,0,3,9,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step222442 : Forces 13 101 12 [1,4,11,10,7,8,6,0,3,9,0,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step222443 : Forces 13 101 12 [1,4,0,10,7,8,6,11,3,9,0,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step222444 : Forces 13 101 12 [1,4,0,10,7,8,6,0,3,9,11,2] [] Required := by
  refine collision 3 6 8 12 25 ?_
  decide +kernel

theorem step144302 : Forces 13 101 11 [1,4,0,10,7,8,6,0,3,9,0,2] [] Required := by
  refine splitGap ?_ step222441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222442⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222443⟩, True.intro⟩, True.intro⟩, step222444⟩, True.intro⟩
  decide +kernel

theorem step144303 : Forces 13 101 11 [1,4,0,0,7,8,6,10,3,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step144304 : Forces 13 101 11 [1,4,0,0,7,8,6,0,3,9,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step83424 : Forces 13 101 10 [1,4,0,0,7,8,6,0,3,9,0,2] [] Required := by
  refine splitGap ?_ step144300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144301⟩, step144302⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144303⟩, True.intro⟩, True.intro⟩, step144304⟩, True.intro⟩
  decide +kernel

theorem step144305 : Forces 13 101 11 [1,4,0,0,7,8,6,0,3,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step144306 : Forces 13 101 11 [1,4,10,0,7,8,6,0,3,0,9,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step315797 : Forces 13 101 13 [1,4,0,10,7,8,6,0,3,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315798 : Forces 13 101 13 [1,4,12,10,7,8,6,0,3,0,9,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step315799 : Forces 13 101 13 [1,4,0,10,7,8,6,12,3,0,9,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step315800 : Forces 13 101 13 [1,4,0,10,7,8,6,0,3,12,9,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step222445 : Forces 13 101 12 [1,4,0,10,7,8,6,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step315797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315798⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315799⟩, True.intro⟩, step315800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144307 : Forces 13 101 11 [1,4,0,10,7,8,6,0,3,0,9,2] [] Required := by
  refine advance 10 12 ?_ step222445
  decide +kernel

theorem step144308 : Forces 13 101 11 [1,4,0,0,7,8,6,10,3,0,9,2] [] Required := by
  refine priced 9999 [(159,p 0x64c52462902d4714a30f2c518828c2),(793,p 0x19314918a40f2c518828c2),(477,p 0xa94a4891c318818c2)] ?_
  decide +kernel

theorem step144309 : Forces 13 101 11 [1,4,0,0,7,8,6,0,3,10,9,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step83425 : Forces 13 101 10 [1,4,0,0,7,8,6,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step144305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144306⟩, step144307⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144308⟩, True.intro⟩, step144309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40037 : Forces 13 101 9 [1,4,0,0,7,8,6,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83421⟩, step83422⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83423⟩, True.intro⟩, step83424⟩, step83425⟩, True.intro⟩
  decide +kernel

theorem step40038 : Forces 13 101 9 [1,4,0,0,7,0,6,8,3,0,0,2] [] Required := by
  refine priced 10001 [(130,p 0x659314918a40a51c992628f34518828c2),(779,p 0x659314918a40a51c992628d2c518828c2),(130,p 0x32c98a48a520992628d2c518828c2),(130,p 0xc5ac78c628b24318818c2)] ?_
  decide +kernel

theorem step83426 : Forces 13 101 10 [1,4,0,0,7,0,6,0,3,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step144310 : Forces 13 101 11 [1,4,9,0,7,0,6,0,3,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step144311 : Forces 13 101 11 [1,4,9,10,7,0,6,0,3,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step315801 : Forces 13 101 13 [1,4,9,0,7,10,6,0,3,8,0,2] [12] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step315802 : Forces 13 101 13 [1,4,9,12,7,10,6,0,3,8,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a),(1,p 0x64c5a862d24c941c420c),(1,p 0x19316a26420e)] ?_
  decide +kernel

theorem step315803 : Forces 13 101 13 [1,4,9,0,7,10,6,12,3,8,0,2] [] Required := by
  refine collision 4 7 7 10 23 ?_
  decide +kernel

theorem step315804 : Forces 13 101 13 [1,4,9,0,7,10,6,0,3,8,12,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step222446 : Forces 13 101 12 [1,4,9,0,7,10,6,0,3,8,0,2] [] Required := by
  refine splitGap ?_ step315801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step315802⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315803⟩, True.intro⟩, True.intro⟩, step315804⟩, True.intro⟩
  decide +kernel

theorem step144312 : Forces 13 101 11 [1,4,9,0,7,10,6,0,3,8,0,2] [] Required := by
  refine advance 8 10 ?_ step222446
  decide +kernel

theorem step144313 : Forces 13 101 11 [1,4,9,0,7,0,6,10,3,8,0,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step144314 : Forces 13 101 11 [1,4,9,0,7,0,6,0,3,8,10,2] [] Required := by
  refine priced 10002 [(1667,p 0x2a520e3c731458a41842082102),(1666,p 0x398c)] ?_
  decide +kernel

theorem step83427 : Forces 13 101 10 [1,4,9,0,7,0,6,0,3,8,0,2] [] Required := by
  refine splitGap ?_ step144310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144311⟩, True.intro⟩, step144312⟩, True.intro⟩, step144313⟩, True.intro⟩, True.intro⟩, step144314⟩, True.intro⟩
  decide +kernel

theorem step83428 : Forces 13 101 10 [1,4,0,9,7,0,6,0,3,8,0,2] [] Required := by
  refine priced 9998 [(333,p 0x3262d4316932520e4c731439882c518828c2),(667,p 0x3262d431692a520e44731439882c418820c2),(333,p 0x3262d431692a520e3c731439882c418820c2),(667,p 0xc5ac318c)] ?_
  decide +kernel

theorem step144315 : Forces 13 101 11 [1,4,0,0,7,9,6,0,3,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step144316 : Forces 13 101 11 [1,4,10,0,7,9,6,0,3,8,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step144317 : Forces 13 101 11 [1,4,0,10,7,9,6,0,3,8,0,2] [] Required := by
  refine priced 10003 [(952,p 0x64c5a862d254a41c4a0c2c418820c2),(477,p 0x3262d431692a4a0e2c418820c2),(1428,p 0x5ad6)] ?_
  decide +kernel

theorem step144318 : Forces 13 101 11 [1,4,0,0,7,9,6,10,3,8,0,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step144319 : Forces 13 101 11 [1,4,0,0,7,9,6,0,3,8,10,2] [] Required := by
  refine priced 3 [(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step83429 : Forces 13 101 10 [1,4,0,0,7,9,6,0,3,8,0,2] [] Required := by
  refine splitGap ?_ step144315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144316⟩, step144317⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144318⟩, True.intro⟩, True.intro⟩, step144319⟩, True.intro⟩
  decide +kernel

theorem step83430 : Forces 13 101 10 [1,4,0,0,7,0,6,9,3,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step83431 : Forces 13 101 10 [1,4,0,0,7,0,6,0,3,8,9,2] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step40039 : Forces 13 101 9 [1,4,0,0,7,0,6,0,3,8,0,2] [] Required := by
  refine splitGap ?_ step83426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83427⟩, step83428⟩, True.intro⟩, step83429⟩, True.intro⟩, step83430⟩, True.intro⟩, True.intro⟩, step83431⟩, True.intro⟩
  decide +kernel

theorem step83432 : Forces 13 101 10 [1,4,0,0,7,0,6,0,3,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step222447 : Forces 13 101 12 [1,4,9,0,7,0,6,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step222448 : Forces 13 101 12 [1,4,9,11,7,0,6,0,3,0,8,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step315805 : Forces 13 101 13 [1,4,9,0,7,11,6,0,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step315806 : Forces 13 101 13 [1,4,9,12,7,11,6,0,3,0,8,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step315807 : Forces 13 101 13 [1,4,9,0,7,11,6,12,3,0,8,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step315808 : Forces 13 101 13 [1,4,9,0,7,11,6,0,3,12,8,2] [] Required := by
  refine priced 10000 [(833,p 0x4c941c58a41842082102),(1667,p 0x132507162106)] ?_
  decide +kernel

theorem step222449 : Forces 13 101 12 [1,4,9,0,7,11,6,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step315805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step315806⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315807⟩, True.intro⟩, step315808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222450 : Forces 13 101 12 [1,4,9,0,7,0,6,11,3,0,8,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step222451 : Forces 13 101 12 [1,4,9,0,7,0,6,0,3,11,8,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step144320 : Forces 13 101 11 [1,4,9,0,7,0,6,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step222447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step222448⟩, True.intro⟩, step222449⟩, True.intro⟩, step222450⟩, True.intro⟩, step222451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83433 : Forces 13 101 10 [1,4,9,0,7,0,6,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144320
  decide +kernel

theorem step222452 : Forces 13 101 12 [1,4,0,9,7,0,6,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step222453 : Forces 13 101 12 [1,4,11,9,7,0,6,0,3,0,8,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step315809 : Forces 13 101 13 [1,4,0,9,7,11,6,0,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315810 : Forces 13 101 13 [1,4,12,9,7,11,6,0,3,0,8,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step315811 : Forces 13 101 13 [1,4,0,9,7,11,6,12,3,0,8,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step385695 : Forces 13 101 14 [1,4,0,9,7,11,6,0,3,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step385696 : Forces 13 101 14 [1,4,13,9,7,11,6,0,3,12,8,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step385697 : Forces 13 101 14 [1,4,0,9,7,11,6,13,3,12,8,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step315812 : Forces 13 101 13 [1,4,0,9,7,11,6,0,3,12,8,2] [] Required := by
  refine splitGap ?_ step385695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385696⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385697⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222454 : Forces 13 101 12 [1,4,0,9,7,11,6,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step315809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315810⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315811⟩, True.intro⟩, step315812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222455 : Forces 13 101 12 [1,4,0,9,7,0,6,11,3,0,8,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step315813 : Forces 13 101 13 [1,4,0,9,7,0,6,0,3,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step315814 : Forces 13 101 13 [1,4,12,9,7,0,6,0,3,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step315815 : Forces 13 101 13 [1,4,0,9,7,12,6,0,3,11,8,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step315816 : Forces 13 101 13 [1,4,0,9,7,0,6,12,3,11,8,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step222456 : Forces 13 101 12 [1,4,0,9,7,0,6,0,3,11,8,2] [] Required := by
  refine splitGap ?_ step315813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315814⟩, True.intro⟩, True.intro⟩, step315815⟩, True.intro⟩, step315816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144321 : Forces 13 101 11 [1,4,0,9,7,0,6,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step222452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222453⟩, True.intro⟩, True.intro⟩, step222454⟩, True.intro⟩, step222455⟩, True.intro⟩, step222456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83434 : Forces 13 101 10 [1,4,0,9,7,0,6,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144321
  decide +kernel

theorem step222457 : Forces 13 101 12 [1,4,0,0,7,9,6,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step222458 : Forces 13 101 12 [1,4,11,0,7,9,6,0,3,0,8,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step315817 : Forces 13 101 13 [1,4,0,11,7,9,6,0,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315818 : Forces 13 101 13 [1,4,12,11,7,9,6,0,3,0,8,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step315819 : Forces 13 101 13 [1,4,0,11,7,9,6,12,3,0,8,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step315820 : Forces 13 101 13 [1,4,0,11,7,9,6,0,3,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step222459 : Forces 13 101 12 [1,4,0,11,7,9,6,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step315817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315818⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315819⟩, True.intro⟩, step315820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222460 : Forces 13 101 12 [1,4,0,0,7,9,6,11,3,0,8,2] [] Required := by
  refine priced 9999 [(833,p 0x326292314814a38f2c518828c2),(834,p 0xa94a48b1c318818c2)] ?_
  decide +kernel

theorem step222461 : Forces 13 101 12 [1,4,0,0,7,9,6,0,3,11,8,2] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step144322 : Forces 13 101 11 [1,4,0,0,7,9,6,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step222457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222458⟩, step222459⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222460⟩, True.intro⟩, step222461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83435 : Forces 13 101 10 [1,4,0,0,7,9,6,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144322
  decide +kernel

theorem step83436 : Forces 13 101 10 [1,4,0,0,7,0,6,9,3,0,8,2] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step83437 : Forces 13 101 10 [1,4,0,0,7,0,6,0,3,9,8,2] [] Required := by
  refine priced 4 [(1,p 0x4c941c78e628b24318818c2),(1,p 0x2108)] ?_
  decide +kernel

theorem step40040 : Forces 13 101 9 [1,4,0,0,7,0,6,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step83432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83433⟩, step83434⟩, True.intro⟩, step83435⟩, True.intro⟩, step83436⟩, True.intro⟩, step83437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18023 : Forces 13 101 8 [1,4,0,0,7,0,6,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step40034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40035⟩, step40036⟩, True.intro⟩, step40037⟩, True.intro⟩, step40038⟩, True.intro⟩, step40039⟩, step40040⟩, True.intro⟩
  decide +kernel

theorem step40041 : Forces 13 101 9 [1,4,0,0,0,7,6,0,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step40042 : Forces 13 101 9 [1,4,8,0,0,7,6,0,3,0,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step40043 : Forces 13 101 9 [1,4,0,8,0,7,6,0,3,0,0,2] [] Required := by
  refine priced 7 [(1,p 0x65931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step83438 : Forces 13 101 10 [1,4,0,0,8,7,6,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step83439 : Forces 13 101 10 [1,4,9,0,8,7,6,0,3,0,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step83440 : Forces 13 101 10 [1,4,0,9,8,7,6,0,3,0,0,2] [] Required := by
  refine priced 7 [(1,p 0xcb2629254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step83441 : Forces 13 101 10 [1,4,0,0,8,7,6,9,3,0,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step144323 : Forces 13 101 11 [1,4,0,0,8,7,6,0,3,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step144324 : Forces 13 101 11 [1,4,10,0,8,7,6,0,3,9,0,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step144325 : Forces 13 101 11 [1,4,0,10,8,7,6,0,3,9,0,2] [] Required := by
  refine priced 10003 [(1429,p 0x64c5a862d254941c4a0c2c418820c2),(714,p 0x62d6)] ?_
  decide +kernel

theorem step144326 : Forces 13 101 11 [1,4,0,0,8,7,6,10,3,9,0,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step144327 : Forces 13 101 11 [1,4,0,0,8,7,6,0,3,9,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step83442 : Forces 13 101 10 [1,4,0,0,8,7,6,0,3,9,0,2] [] Required := by
  refine splitGap ?_ step144323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144324⟩, step144325⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144326⟩, True.intro⟩, True.intro⟩, step144327⟩, True.intro⟩
  decide +kernel

theorem step144328 : Forces 13 101 11 [1,4,0,0,8,7,6,0,3,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step144329 : Forces 13 101 11 [1,4,10,0,8,7,6,0,3,0,9,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step315821 : Forces 13 101 13 [1,4,0,10,8,7,6,0,3,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315822 : Forces 13 101 13 [1,4,12,10,8,7,6,0,3,0,9,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step315823 : Forces 13 101 13 [1,4,0,10,8,7,6,12,3,0,9,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step315824 : Forces 13 101 13 [1,4,0,10,8,7,6,0,3,12,9,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step222462 : Forces 13 101 12 [1,4,0,10,8,7,6,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step315821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315822⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315823⟩, True.intro⟩, step315824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144330 : Forces 13 101 11 [1,4,0,10,8,7,6,0,3,0,9,2] [] Required := by
  refine advance 10 12 ?_ step222462
  decide +kernel

theorem step144331 : Forces 13 101 11 [1,4,0,0,8,7,6,10,3,0,9,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step144332 : Forces 13 101 11 [1,4,0,0,8,7,6,0,3,10,9,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step83443 : Forces 13 101 10 [1,4,0,0,8,7,6,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step144328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144329⟩, step144330⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144331⟩, True.intro⟩, step144332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40044 : Forces 13 101 9 [1,4,0,0,8,7,6,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83439⟩, step83440⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83441⟩, True.intro⟩, step83442⟩, step83443⟩, True.intro⟩
  decide +kernel

theorem step40045 : Forces 13 101 9 [1,4,0,0,0,7,6,8,3,0,0,2] [] Required := by
  refine priced 10002 [(417,p 0x659314918a40c51c5a8c4d334618830c2),(416,p 0x1964c52452903cd24418820c2),(625,p 0xcaa529234924318818c2)] ?_
  decide +kernel

theorem step83444 : Forces 13 101 10 [1,4,0,0,0,7,6,0,3,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step83445 : Forces 13 101 10 [1,4,9,0,0,7,6,0,3,8,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step83446 : Forces 13 101 10 [1,4,0,9,0,7,6,0,3,8,0,2] [] Required := by
  refine priced 10002 [(517,p 0x3262d431692a520e25061e39482c418820c2),(173,p 0x3262d431692a4a0e21061e39482c418820c2),(517,p 0x3262d431692a4a0e21061e394824418820c2),(345,p 0x3262d43169264a0e21061e314824418820c2),(345,p 0xc5ac294a)] ?_
  decide +kernel

theorem step144333 : Forces 13 101 11 [1,4,0,0,9,7,6,0,3,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step315825 : Forces 13 101 13 [1,4,10,0,9,7,6,0,3,8,0,2] [12] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step315826 : Forces 13 101 13 [1,4,10,12,9,7,6,0,3,8,0,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step315827 : Forces 13 101 13 [1,4,10,0,9,7,6,12,3,8,0,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step315828 : Forces 13 101 13 [1,4,10,0,9,7,6,0,3,8,12,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step222463 : Forces 13 101 12 [1,4,10,0,9,7,6,0,3,8,0,2] [] Required := by
  refine splitGap ?_ step315825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step315826⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315827⟩, True.intro⟩, True.intro⟩, step315828⟩, True.intro⟩
  decide +kernel

theorem step144334 : Forces 13 101 11 [1,4,10,0,9,7,6,0,3,8,0,2] [] Required := by
  refine advance 8 10 ?_ step222463
  decide +kernel

theorem step144335 : Forces 13 101 11 [1,4,0,10,9,7,6,0,3,8,0,2] [] Required := by
  refine priced 10003 [(952,p 0x64c5a862d254a41c4a0c2c418820c2),(477,p 0x3262d431692a4a0e2c418820c2),(1428,p 0x5ad6)] ?_
  decide +kernel

theorem step144336 : Forces 13 101 11 [1,4,0,0,9,7,6,10,3,8,0,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step144337 : Forces 13 101 11 [1,4,0,0,9,7,6,0,3,8,10,2] [] Required := by
  refine priced 3 [(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step83447 : Forces 13 101 10 [1,4,0,0,9,7,6,0,3,8,0,2] [] Required := by
  refine splitGap ?_ step144333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144334⟩, step144335⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144336⟩, True.intro⟩, True.intro⟩, step144337⟩, True.intro⟩
  decide +kernel

theorem step83448 : Forces 13 101 10 [1,4,0,0,0,7,6,9,3,8,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step83449 : Forces 13 101 10 [1,4,0,0,0,7,6,0,3,8,9,2] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step40046 : Forces 13 101 9 [1,4,0,0,0,7,6,0,3,8,0,2] [] Required := by
  refine splitGap ?_ step83444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83445⟩, step83446⟩, step83447⟩, True.intro⟩, True.intro⟩, step83448⟩, True.intro⟩, True.intro⟩, step83449⟩, True.intro⟩
  decide +kernel

theorem step83450 : Forces 13 101 10 [1,4,0,0,0,7,6,0,3,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step83451 : Forces 13 101 10 [1,4,9,0,0,7,6,0,3,0,8,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step222464 : Forces 13 101 12 [1,4,0,9,0,7,6,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step315829 : Forces 13 101 13 [1,4,11,9,0,7,6,0,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step315830 : Forces 13 101 13 [1,4,11,9,12,7,6,0,3,0,8,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step315831 : Forces 13 101 13 [1,4,11,9,0,7,6,12,3,0,8,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step315832 : Forces 13 101 13 [1,4,11,9,0,7,6,0,3,12,8,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step222465 : Forces 13 101 12 [1,4,11,9,0,7,6,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step315829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315830⟩, True.intro⟩, True.intro⟩, step315831⟩, True.intro⟩, step315832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315833 : Forces 13 101 13 [1,4,0,9,11,7,6,0,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315834 : Forces 13 101 13 [1,4,12,9,11,7,6,0,3,0,8,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step315835 : Forces 13 101 13 [1,4,0,9,11,7,6,12,3,0,8,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step315836 : Forces 13 101 13 [1,4,0,9,11,7,6,0,3,12,8,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step222466 : Forces 13 101 12 [1,4,0,9,11,7,6,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step315833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315834⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315835⟩, True.intro⟩, step315836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315837 : Forces 13 101 13 [1,4,0,9,0,7,6,11,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step315838 : Forces 13 101 13 [1,4,12,9,0,7,6,11,3,0,8,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step315839 : Forces 13 101 13 [1,4,0,9,12,7,6,11,3,0,8,2] [] Required := by
  refine priced 61 [(1,p 0x326292314818a38c518528a44718838c2),(2,p 0x326292314818a38c518528a3c718838c2),(1,p 0x19314918a40c51c528c3c718838c2)] ?_
  decide +kernel

theorem step315840 : Forces 13 101 13 [1,4,0,9,0,7,6,11,3,12,8,2] [] Required := by
  refine collision 6 9 9 11 20 ?_
  decide +kernel

theorem step222467 : Forces 13 101 12 [1,4,0,9,0,7,6,11,3,0,8,2] [] Required := by
  refine splitGap ?_ step315837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315838⟩, True.intro⟩, step315839⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315841 : Forces 13 101 13 [1,4,0,9,0,7,6,0,3,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step315842 : Forces 13 101 13 [1,4,12,9,0,7,6,0,3,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step315843 : Forces 13 101 13 [1,4,0,9,12,7,6,0,3,11,8,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step315844 : Forces 13 101 13 [1,4,0,9,0,7,6,12,3,11,8,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step222468 : Forces 13 101 12 [1,4,0,9,0,7,6,0,3,11,8,2] [] Required := by
  refine splitGap ?_ step315841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315842⟩, True.intro⟩, step315843⟩, True.intro⟩, True.intro⟩, step315844⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144338 : Forces 13 101 11 [1,4,0,9,0,7,6,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step222464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222465⟩, True.intro⟩, step222466⟩, True.intro⟩, True.intro⟩, step222467⟩, True.intro⟩, step222468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83452 : Forces 13 101 10 [1,4,0,9,0,7,6,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144338
  decide +kernel

theorem step222469 : Forces 13 101 12 [1,4,0,0,9,7,6,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step222470 : Forces 13 101 12 [1,4,11,0,9,7,6,0,3,0,8,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step315845 : Forces 13 101 13 [1,4,0,11,9,7,6,0,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315846 : Forces 13 101 13 [1,4,12,11,9,7,6,0,3,0,8,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step315847 : Forces 13 101 13 [1,4,0,11,9,7,6,12,3,0,8,2] [] Required := by
  refine priced 25 [(1,p 0x19314918a40a51c528c34618830c2),(2,p 0x64c524529024418820c2)] ?_
  decide +kernel

theorem step315848 : Forces 13 101 13 [1,4,0,11,9,7,6,0,3,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step222471 : Forces 13 101 12 [1,4,0,11,9,7,6,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step315845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315846⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315847⟩, True.intro⟩, step315848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222472 : Forces 13 101 12 [1,4,0,0,9,7,6,11,3,0,8,2] [] Required := by
  refine priced 10002 [(448,p 0xc98a48c520628e314614a2933c718838c2),(149,p 0x3262922d4814a38f2c418820c2),(746,p 0xa94a4891c318818c2)] ?_
  decide +kernel

theorem step222473 : Forces 13 101 12 [1,4,0,0,9,7,6,0,3,11,8,2] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step144339 : Forces 13 101 11 [1,4,0,0,9,7,6,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step222469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222470⟩, step222471⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222472⟩, True.intro⟩, step222473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83453 : Forces 13 101 10 [1,4,0,0,9,7,6,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144339
  decide +kernel

theorem step83454 : Forces 13 101 10 [1,4,0,0,0,7,6,9,3,0,8,2] [] Required := by
  refine priced 10003 [(1429,p 0x64c524529044d24418820c2),(1428,p 0x59218c6)] ?_
  decide +kernel

theorem step83455 : Forces 13 101 10 [1,4,0,0,0,7,6,0,3,9,8,2] [] Required := by
  refine priced 10000 [(556,p 0x54941c4a0c3cd24418820c2),(555,p 0x4c941c420c3cd24418820c2),(1111,p 0x26420e34b1c318818c2),(1111,p 0x162108)] ?_
  decide +kernel

theorem step40047 : Forces 13 101 9 [1,4,0,0,0,7,6,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step83450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83451⟩, step83452⟩, step83453⟩, True.intro⟩, True.intro⟩, step83454⟩, True.intro⟩, step83455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18024 : Forces 13 101 8 [1,4,0,0,0,7,6,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step40041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40042⟩, step40043⟩, step40044⟩, True.intro⟩, True.intro⟩, step40045⟩, True.intro⟩, step40046⟩, step40047⟩, True.intro⟩
  decide +kernel

theorem step18025 : Forces 13 101 8 [1,4,0,0,0,0,6,7,3,0,0,2] [] Required := by
  refine priced 73 [(3,p 0xcb26292314818a3934d12c518828c2),(3,p 0xcb26292314816a39344f2c518828c2),(1,p 0xc94a5112cb24318818c2),(2,p 0xc94a5112c91c318818c2),(1,p 0xc94a50f2c91c318818c2),(2,p 0x18b58d2c91c318818c2),(2,p 0xc5ac2108)] ?_
  decide +kernel

end Pure13L101
