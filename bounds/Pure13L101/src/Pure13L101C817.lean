import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32009 : Forces 13 101 9 [1,3,0,0,5,0,6,0,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step68039 : Forces 13 101 10 [1,3,8,0,5,0,6,0,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step68040 : Forces 13 101 10 [1,3,8,9,5,0,6,0,7,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step68041 : Forces 13 101 10 [1,3,8,0,5,9,6,0,7,0,0,2] [] Required := by
  refine priced 9998 [(714,p 0x32c98a495290712830941478e41862083102),(1429,p 0x1954a5244210),(1428,p 0x64a5284210)] ?_
  decide +kernel

theorem step124285 : Forces 13 101 11 [1,3,8,0,5,0,6,9,7,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c52462904c831478a41852082902),(1,p 0xcb2629244731468841842082102),(1,p 0x3262943c63142908)] ?_
  decide +kernel

theorem step124286 : Forces 13 101 11 [1,3,8,10,5,0,6,9,7,0,0,2] [] Required := by
  refine collision 0 4 6 9 22 ?_
  decide +kernel

theorem step124287 : Forces 13 101 11 [1,3,8,0,5,10,6,9,7,0,0,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step124288 : Forces 13 101 11 [1,3,8,0,5,0,6,9,7,10,0,2] [] Required := by
  refine priced 25 [(1,p 0xc98b50c5a462d054931468a41852082902),(2,p 0xc98b50c5a462d04c831458a41852082902),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step124289 : Forces 13 101 11 [1,3,8,0,5,0,6,9,7,0,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step68042 : Forces 13 101 10 [1,3,8,0,5,0,6,9,7,0,0,2] [] Required := by
  refine splitGap ?_ step124285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124286⟩, True.intro⟩, step124287⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124288⟩, step124289⟩, True.intro⟩
  decide +kernel

theorem step124290 : Forces 13 101 11 [1,3,8,0,5,0,6,0,7,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step124291 : Forces 13 101 11 [1,3,8,10,5,0,6,0,7,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step124292 : Forces 13 101 11 [1,3,8,0,5,10,6,0,7,9,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step124293 : Forces 13 101 11 [1,3,8,0,5,0,6,10,7,9,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step124294 : Forces 13 101 11 [1,3,8,0,5,0,6,0,7,9,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step68043 : Forces 13 101 10 [1,3,8,0,5,0,6,0,7,9,0,2] [] Required := by
  refine splitGap ?_ step124290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124291⟩, True.intro⟩, step124292⟩, True.intro⟩, step124293⟩, True.intro⟩, True.intro⟩, step124294⟩, True.intro⟩
  decide +kernel

theorem step68044 : Forces 13 101 10 [1,3,8,0,5,0,6,0,7,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step32010 : Forces 13 101 9 [1,3,8,0,5,0,6,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step68039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68040⟩, True.intro⟩, step68041⟩, True.intro⟩, step68042⟩, True.intro⟩, step68043⟩, step68044⟩, True.intro⟩
  decide +kernel

theorem step68045 : Forces 13 101 10 [1,3,0,8,5,0,6,0,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831439882c518828c2),(1,p 0x6593149264a0e447314318824418820c2),(1,p 0xc98a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step68046 : Forces 13 101 10 [1,3,9,8,5,0,6,0,7,0,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step68047 : Forces 13 101 10 [1,3,0,8,5,9,6,0,7,0,0,2] [] Required := by
  refine priced 10000 [(351,p 0x32c98a499310714830a4144a083c718838c2),(526,p 0x1964c524a928388418420a2c518828c2),(1404,p 0x2e5294)] ?_
  decide +kernel

theorem step68048 : Forces 13 101 10 [1,3,0,8,5,0,6,9,7,0,0,2] [] Required := by
  refine priced 10002 [(124,p 0x32c98a48c520528e4c931449883c618830c2),(839,p 0x32c98a48c520528e4c831439882c518828c2),(93,p 0xcb252923c731431882c518828c2)] ?_
  decide +kernel

theorem step124295 : Forces 13 101 11 [1,3,0,8,5,0,6,0,7,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step124296 : Forces 13 101 11 [1,3,10,8,5,0,6,0,7,9,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step124297 : Forces 13 101 11 [1,3,0,8,5,10,6,0,7,9,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step124298 : Forces 13 101 11 [1,3,0,8,5,0,6,10,7,9,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step198107 : Forces 13 101 12 [1,3,0,8,5,0,6,0,7,9,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step198108 : Forces 13 101 12 [1,3,11,8,5,0,6,0,7,9,10,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step198109 : Forces 13 101 12 [1,3,0,8,5,11,6,0,7,9,10,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step198110 : Forces 13 101 12 [1,3,0,8,5,0,6,11,7,9,10,2] [] Required := by
  refine priced 9999 [(833,p 0x4c831439882c518828c2),(278,p 0x44731431882c518828c2),(833,p 0x318c)] ?_
  decide +kernel

theorem step124299 : Forces 13 101 11 [1,3,0,8,5,0,6,0,7,9,10,2] [] Required := by
  refine splitGap ?_ step198107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198108⟩, True.intro⟩, True.intro⟩, step198109⟩, True.intro⟩, step198110⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68049 : Forces 13 101 10 [1,3,0,8,5,0,6,0,7,9,0,2] [] Required := by
  refine splitGap ?_ step124295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124296⟩, True.intro⟩, True.intro⟩, step124297⟩, True.intro⟩, step124298⟩, True.intro⟩, True.intro⟩, step124299⟩, True.intro⟩
  decide +kernel

theorem step124300 : Forces 13 101 11 [1,3,0,8,5,0,6,0,7,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step124301 : Forces 13 101 11 [1,3,10,8,5,0,6,0,7,0,9,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step287895 : Forces 13 101 13 [1,3,0,8,5,10,6,0,7,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step287896 : Forces 13 101 13 [1,3,12,8,5,10,6,0,7,0,9,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step287897 : Forces 13 101 13 [1,3,0,8,5,10,6,12,7,0,9,2] [] Required := by
  refine priced 10002 [(256,p 0xc98a48c520528e34618830c2),(770,p 0x64c52452902c518828c2),(2051,p 0x5294)] ?_
  decide +kernel

theorem step287898 : Forces 13 101 13 [1,3,0,8,5,10,6,0,7,12,9,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step198111 : Forces 13 101 12 [1,3,0,8,5,10,6,0,7,0,9,2] [] Required := by
  refine splitGap ?_ step287895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287896⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287897⟩, True.intro⟩, step287898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124302 : Forces 13 101 11 [1,3,0,8,5,10,6,0,7,0,9,2] [] Required := by
  refine advance 10 12 ?_ step198111
  decide +kernel

theorem step124303 : Forces 13 101 11 [1,3,0,8,5,0,6,10,7,0,9,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step287899 : Forces 13 101 13 [1,3,0,8,5,0,6,0,7,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step287900 : Forces 13 101 13 [1,3,12,8,5,0,6,0,7,10,9,2] [] Required := by
  refine collision 1 5 8 12 28 ?_
  decide +kernel

theorem step287901 : Forces 13 101 13 [1,3,0,8,5,12,6,0,7,10,9,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step287902 : Forces 13 101 13 [1,3,0,8,5,0,6,12,7,10,9,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step198112 : Forces 13 101 12 [1,3,0,8,5,0,6,0,7,10,9,2] [] Required := by
  refine splitGap ?_ step287899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287900⟩, True.intro⟩, True.intro⟩, step287901⟩, True.intro⟩, step287902⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124304 : Forces 13 101 11 [1,3,0,8,5,0,6,0,7,10,9,2] [] Required := by
  refine advance 10 12 ?_ step198112
  decide +kernel

theorem step68050 : Forces 13 101 10 [1,3,0,8,5,0,6,0,7,0,9,2] [] Required := by
  refine splitGap ?_ step124300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124301⟩, True.intro⟩, True.intro⟩, step124302⟩, True.intro⟩, step124303⟩, True.intro⟩, step124304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32011 : Forces 13 101 9 [1,3,0,8,5,0,6,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step68045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68046⟩, True.intro⟩, True.intro⟩, step68047⟩, True.intro⟩, step68048⟩, True.intro⟩, step68049⟩, step68050⟩, True.intro⟩
  decide +kernel

theorem step68051 : Forces 13 101 10 [1,3,0,0,5,8,6,0,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step68052 : Forces 13 101 10 [1,3,9,0,5,8,6,0,7,0,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step68053 : Forces 13 101 10 [1,3,0,9,5,8,6,0,7,0,0,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step68054 : Forces 13 101 10 [1,3,0,0,5,8,6,9,7,0,0,2] [] Required := by
  refine priced 99 [(5,p 0x32c98a48c520628e314614a2933c718838c2),(1,p 0x659294914a40b1c318818c2),(7,p 0x32a94a4891c318818c2)] ?_
  decide +kernel

theorem step124305 : Forces 13 101 11 [1,3,0,0,5,8,6,0,7,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step124306 : Forces 13 101 11 [1,3,10,0,5,8,6,0,7,9,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step198113 : Forces 13 101 12 [1,3,0,10,5,8,6,0,7,9,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step198114 : Forces 13 101 12 [1,3,11,10,5,8,6,0,7,9,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step198115 : Forces 13 101 12 [1,3,0,10,5,8,6,11,7,9,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d02c518828c2),(1,p 0x64c5a862d224418820c2),(1,p 0x3262d41c318818c2)] ?_
  decide +kernel

theorem step198116 : Forces 13 101 12 [1,3,0,10,5,8,6,0,7,9,11,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step124307 : Forces 13 101 11 [1,3,0,10,5,8,6,0,7,9,0,2] [] Required := by
  refine splitGap ?_ step198113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198114⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198115⟩, True.intro⟩, True.intro⟩, step198116⟩, True.intro⟩
  decide +kernel

theorem step124308 : Forces 13 101 11 [1,3,0,0,5,8,6,10,7,9,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step124309 : Forces 13 101 11 [1,3,0,0,5,8,6,0,7,9,10,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step68055 : Forces 13 101 10 [1,3,0,0,5,8,6,0,7,9,0,2] [] Required := by
  refine splitGap ?_ step124305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124306⟩, step124307⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124308⟩, True.intro⟩, True.intro⟩, step124309⟩, True.intro⟩
  decide +kernel

theorem step124310 : Forces 13 101 11 [1,3,0,0,5,8,6,0,7,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step124311 : Forces 13 101 11 [1,3,10,0,5,8,6,0,7,0,9,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step287903 : Forces 13 101 13 [1,3,0,10,5,8,6,0,7,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step287904 : Forces 13 101 13 [1,3,12,10,5,8,6,0,7,0,9,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step287905 : Forces 13 101 13 [1,3,0,10,5,8,6,12,7,0,9,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step287906 : Forces 13 101 13 [1,3,0,10,5,8,6,0,7,12,9,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step198117 : Forces 13 101 12 [1,3,0,10,5,8,6,0,7,0,9,2] [] Required := by
  refine splitGap ?_ step287903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287905⟩, True.intro⟩, step287906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124312 : Forces 13 101 11 [1,3,0,10,5,8,6,0,7,0,9,2] [] Required := by
  refine advance 10 12 ?_ step198117
  decide +kernel

theorem step124313 : Forces 13 101 11 [1,3,0,0,5,8,6,10,7,0,9,2] [] Required := by
  refine priced 10006 [(417,p 0xc98a48c520628e2d4614a2933c718838c2),(1250,p 0xb94a48b1c318818c2)] ?_
  decide +kernel

theorem step124314 : Forces 13 101 11 [1,3,0,0,5,8,6,0,7,10,9,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step68056 : Forces 13 101 10 [1,3,0,0,5,8,6,0,7,0,9,2] [] Required := by
  refine splitGap ?_ step124310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124311⟩, step124312⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124313⟩, True.intro⟩, step124314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32012 : Forces 13 101 9 [1,3,0,0,5,8,6,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step68051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68052⟩, step68053⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68054⟩, True.intro⟩, step68055⟩, step68056⟩, True.intro⟩
  decide +kernel

theorem step68057 : Forces 13 101 10 [1,3,0,0,5,0,6,8,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98a48c520990628f2c518828c2),(1,p 0x1964c52488e628d24418820c2),(1,p 0x64c52878c628b1c318818c2)] ?_
  decide +kernel

theorem step68058 : Forces 13 101 10 [1,3,9,0,5,0,6,8,7,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x32c98a48c520528e4c931478a41852082902),(1667,p 0xc94a5063182108)] ?_
  decide +kernel

theorem step68059 : Forces 13 101 10 [1,3,0,9,5,0,6,8,7,0,0,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step68060 : Forces 13 101 10 [1,3,0,0,5,9,6,8,7,0,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step68061 : Forces 13 101 10 [1,3,0,0,5,0,6,8,7,9,0,2] [] Required := by
  refine priced 10000 [(833,p 0x19316a18b48c5a0990628f2c518828c2),(834,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step124315 : Forces 13 101 11 [1,3,0,0,5,0,6,8,7,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step124316 : Forces 13 101 11 [1,3,10,0,5,0,6,8,7,0,9,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step124317 : Forces 13 101 11 [1,3,0,10,5,0,6,8,7,0,9,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step124318 : Forces 13 101 11 [1,3,0,0,5,10,6,8,7,0,9,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step124319 : Forces 13 101 11 [1,3,0,0,5,0,6,8,7,10,9,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step68062 : Forces 13 101 10 [1,3,0,0,5,0,6,8,7,0,9,2] [] Required := by
  refine splitGap ?_ step124315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124316⟩, step124317⟩, True.intro⟩, step124318⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32013 : Forces 13 101 9 [1,3,0,0,5,0,6,8,7,0,0,2] [] Required := by
  refine splitGap ?_ step68057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68058⟩, step68059⟩, True.intro⟩, step68060⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68061⟩, step68062⟩, True.intro⟩
  decide +kernel

theorem step68063 : Forces 13 101 10 [1,3,0,0,5,0,6,0,7,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step124320 : Forces 13 101 11 [1,3,9,0,5,0,6,0,7,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step124321 : Forces 13 101 11 [1,3,9,10,5,0,6,0,7,8,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step124322 : Forces 13 101 11 [1,3,9,0,5,10,6,0,7,8,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step124323 : Forces 13 101 11 [1,3,9,0,5,0,6,10,7,8,0,2] [] Required := by
  refine priced 25 [(1,p 0xc98b50c5a462d054931468a41852082902),(2,p 0xc98b50c5a462d04c831458a41852082902),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step124324 : Forces 13 101 11 [1,3,9,0,5,0,6,0,7,8,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step68064 : Forces 13 101 10 [1,3,9,0,5,0,6,0,7,8,0,2] [] Required := by
  refine splitGap ?_ step124320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124321⟩, True.intro⟩, step124322⟩, True.intro⟩, step124323⟩, True.intro⟩, True.intro⟩, step124324⟩, True.intro⟩
  decide +kernel

theorem step124325 : Forces 13 101 11 [1,3,0,9,5,0,6,0,7,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step124326 : Forces 13 101 11 [1,3,10,9,5,0,6,0,7,8,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step124327 : Forces 13 101 11 [1,3,0,9,5,10,6,0,7,8,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step124328 : Forces 13 101 11 [1,3,0,9,5,0,6,10,7,8,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step198118 : Forces 13 101 12 [1,3,0,9,5,0,6,0,7,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step198119 : Forces 13 101 12 [1,3,11,9,5,0,6,0,7,8,10,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step198120 : Forces 13 101 12 [1,3,0,9,5,11,6,0,7,8,10,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step198121 : Forces 13 101 12 [1,3,0,9,5,0,6,11,7,8,10,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step124329 : Forces 13 101 11 [1,3,0,9,5,0,6,0,7,8,10,2] [] Required := by
  refine splitGap ?_ step198118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198119⟩, True.intro⟩, True.intro⟩, step198120⟩, True.intro⟩, step198121⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68065 : Forces 13 101 10 [1,3,0,9,5,0,6,0,7,8,0,2] [] Required := by
  refine splitGap ?_ step124325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124326⟩, True.intro⟩, True.intro⟩, step124327⟩, True.intro⟩, step124328⟩, True.intro⟩, True.intro⟩, step124329⟩, True.intro⟩
  decide +kernel

theorem step68066 : Forces 13 101 10 [1,3,0,0,5,9,6,0,7,8,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step68067 : Forces 13 101 10 [1,3,0,0,5,0,6,9,7,8,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step124330 : Forces 13 101 11 [1,3,0,0,5,0,6,0,7,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step287907 : Forces 13 101 13 [1,3,10,0,5,0,6,0,7,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step287908 : Forces 13 101 13 [1,3,10,12,5,0,6,0,7,8,9,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step287909 : Forces 13 101 13 [1,3,10,0,5,12,6,0,7,8,9,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step287910 : Forces 13 101 13 [1,3,10,0,5,0,6,12,7,8,9,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step198122 : Forces 13 101 12 [1,3,10,0,5,0,6,0,7,8,9,2] [] Required := by
  refine splitGap ?_ step287907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step287908⟩, True.intro⟩, step287909⟩, True.intro⟩, step287910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124331 : Forces 13 101 11 [1,3,10,0,5,0,6,0,7,8,9,2] [] Required := by
  refine advance 10 12 ?_ step198122
  decide +kernel

theorem step124332 : Forces 13 101 11 [1,3,0,10,5,0,6,0,7,8,9,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step124333 : Forces 13 101 11 [1,3,0,0,5,10,6,0,7,8,9,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step124334 : Forces 13 101 11 [1,3,0,0,5,0,6,10,7,8,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step68068 : Forces 13 101 10 [1,3,0,0,5,0,6,0,7,8,9,2] [] Required := by
  refine splitGap ?_ step124330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124331⟩, step124332⟩, True.intro⟩, step124333⟩, True.intro⟩, step124334⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32014 : Forces 13 101 9 [1,3,0,0,5,0,6,0,7,8,0,2] [] Required := by
  refine splitGap ?_ step68063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68064⟩, step68065⟩, True.intro⟩, step68066⟩, True.intro⟩, step68067⟩, True.intro⟩, True.intro⟩, step68068⟩, True.intro⟩
  decide +kernel

theorem step68069 : Forces 13 101 10 [1,3,0,0,5,0,6,0,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step198123 : Forces 13 101 12 [1,3,9,0,5,0,6,0,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step198124 : Forces 13 101 12 [1,3,9,11,5,0,6,0,7,0,8,2] [] Required := by
  refine priced 5 [(1,p 0xc94a49325071e398a),(1,p 0x14a508420318c)] ?_
  decide +kernel

theorem step413630 : Forces 13 101 15 [1,3,9,0,5,11,6,0,7,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step413631 : Forces 13 101 15 [1,3,9,14,5,11,6,0,7,0,8,2] [] Required := by
  refine priced 20 [(2,p 0x64c524a928389418420a),(1,p 0x3262924c841c420c)] ?_
  decide +kernel

theorem step436208 : Forces 13 101 16 [1,3,9,0,5,11,6,14,7,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step436209 : Forces 13 101 16 [1,3,9,15,5,11,6,14,7,0,8,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step436210 : Forces 13 101 16 [1,3,9,0,5,11,6,14,7,15,8,2] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step413632 : Forces 13 101 15 [1,3,9,0,5,11,6,14,7,0,8,2] [] Required := by
  refine splitGap ?_ step436208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436209⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step413633 : Forces 13 101 15 [1,3,9,0,5,11,6,0,7,14,8,2] [] Required := by
  refine collision 4 7 9 11 22 ?_
  decide +kernel

theorem step367964 : Forces 13 101 14 [1,3,9,0,5,11,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step413630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step413631⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413632⟩, True.intro⟩, step413633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287911 : Forces 13 101 13 [1,3,9,0,5,11,6,0,7,0,8,2] [] Required := by
  refine advance 0 3 ?_ step367964
  decide +kernel

theorem step198125 : Forces 13 101 12 [1,3,9,0,5,11,6,0,7,0,8,2] [] Required := by
  refine advance 1 3 ?_ step287911
  decide +kernel

theorem step413634 : Forces 13 101 15 [1,3,9,0,5,0,6,11,7,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step436211 : Forces 13 101 16 [1,3,9,14,5,0,6,11,7,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step436212 : Forces 13 101 16 [1,3,9,14,5,15,6,11,7,0,8,2] [] Required := by
  refine collision 0 5 5 8 32 ?_
  decide +kernel

theorem step436213 : Forces 13 101 16 [1,3,9,14,5,0,6,11,7,15,8,2] [] Required := by
  refine collision 2 4 9 11 23 ?_
  decide +kernel

theorem step413635 : Forces 13 101 15 [1,3,9,14,5,0,6,11,7,0,8,2] [] Required := by
  refine splitGap ?_ step436211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436212⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step436214 : Forces 13 101 16 [1,3,9,0,5,14,6,11,7,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step436215 : Forces 13 101 16 [1,3,9,15,5,14,6,11,7,0,8,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step436216 : Forces 13 101 16 [1,3,9,0,5,14,6,11,7,15,8,2] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step413636 : Forces 13 101 15 [1,3,9,0,5,14,6,11,7,0,8,2] [] Required := by
  refine splitGap ?_ step436214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436215⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step413637 : Forces 13 101 15 [1,3,9,0,5,0,6,11,7,14,8,2] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step367965 : Forces 13 101 14 [1,3,9,0,5,0,6,11,7,0,8,2] [] Required := by
  refine splitGap ?_ step413634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step413635⟩, True.intro⟩, step413636⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287912 : Forces 13 101 13 [1,3,9,0,5,0,6,11,7,0,8,2] [] Required := by
  refine advance 0 3 ?_ step367965
  decide +kernel

theorem step198126 : Forces 13 101 12 [1,3,9,0,5,0,6,11,7,0,8,2] [] Required := by
  refine advance 1 3 ?_ step287912
  decide +kernel

theorem step413638 : Forces 13 101 15 [1,3,9,0,5,0,6,0,7,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step413639 : Forces 13 101 15 [1,3,9,14,5,0,6,0,7,11,8,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step413640 : Forces 13 101 15 [1,3,9,0,5,14,6,0,7,11,8,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step413641 : Forces 13 101 15 [1,3,9,0,5,0,6,14,7,11,8,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step367966 : Forces 13 101 14 [1,3,9,0,5,0,6,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step413638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step413639⟩, True.intro⟩, step413640⟩, True.intro⟩, step413641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287913 : Forces 13 101 13 [1,3,9,0,5,0,6,0,7,11,8,2] [] Required := by
  refine advance 0 3 ?_ step367966
  decide +kernel

theorem step198127 : Forces 13 101 12 [1,3,9,0,5,0,6,0,7,11,8,2] [] Required := by
  refine advance 1 3 ?_ step287913
  decide +kernel

theorem step124335 : Forces 13 101 11 [1,3,9,0,5,0,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step198123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step198124⟩, True.intro⟩, step198125⟩, True.intro⟩, step198126⟩, True.intro⟩, step198127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68070 : Forces 13 101 10 [1,3,9,0,5,0,6,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step124335
  decide +kernel

theorem step198128 : Forces 13 101 12 [1,3,0,9,5,0,6,0,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step198129 : Forces 13 101 12 [1,3,11,9,5,0,6,0,7,0,8,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step287914 : Forces 13 101 13 [1,3,0,9,5,11,6,0,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step287915 : Forces 13 101 13 [1,3,12,9,5,11,6,0,7,0,8,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step287916 : Forces 13 101 13 [1,3,0,9,5,11,6,12,7,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step287917 : Forces 13 101 13 [1,3,0,9,5,11,6,0,7,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step198130 : Forces 13 101 12 [1,3,0,9,5,11,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step287914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287915⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287916⟩, True.intro⟩, step287917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287918 : Forces 13 101 13 [1,3,0,9,5,0,6,11,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step287919 : Forces 13 101 13 [1,3,12,9,5,0,6,11,7,0,8,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step287920 : Forces 13 101 13 [1,3,0,9,5,12,6,11,7,0,8,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step287921 : Forces 13 101 13 [1,3,0,9,5,0,6,11,7,12,8,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step198131 : Forces 13 101 12 [1,3,0,9,5,0,6,11,7,0,8,2] [] Required := by
  refine splitGap ?_ step287918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287919⟩, True.intro⟩, True.intro⟩, step287920⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287922 : Forces 13 101 13 [1,3,0,9,5,0,6,0,7,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step287923 : Forces 13 101 13 [1,3,12,9,5,0,6,0,7,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step287924 : Forces 13 101 13 [1,3,0,9,5,12,6,0,7,11,8,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step287925 : Forces 13 101 13 [1,3,0,9,5,0,6,12,7,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step198132 : Forces 13 101 12 [1,3,0,9,5,0,6,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step287922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287923⟩, True.intro⟩, True.intro⟩, step287924⟩, True.intro⟩, step287925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124336 : Forces 13 101 11 [1,3,0,9,5,0,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step198128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198129⟩, True.intro⟩, True.intro⟩, step198130⟩, True.intro⟩, step198131⟩, True.intro⟩, step198132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68071 : Forces 13 101 10 [1,3,0,9,5,0,6,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step124336
  decide +kernel

theorem step198133 : Forces 13 101 12 [1,3,0,0,5,9,6,0,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step198134 : Forces 13 101 12 [1,3,11,0,5,9,6,0,7,0,8,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step287926 : Forces 13 101 13 [1,3,0,11,5,9,6,0,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step287927 : Forces 13 101 13 [1,3,12,11,5,9,6,0,7,0,8,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step287928 : Forces 13 101 13 [1,3,0,11,5,9,6,12,7,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step287929 : Forces 13 101 13 [1,3,0,11,5,9,6,0,7,12,8,2] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step198135 : Forces 13 101 12 [1,3,0,11,5,9,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step287926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287927⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287928⟩, True.intro⟩, step287929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287930 : Forces 13 101 13 [1,3,0,0,5,9,6,11,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step287931 : Forces 13 101 13 [1,3,12,0,5,9,6,11,7,0,8,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step287932 : Forces 13 101 13 [1,3,0,12,5,9,6,11,7,0,8,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step287933 : Forces 13 101 13 [1,3,0,0,5,9,6,11,7,12,8,2] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step198136 : Forces 13 101 12 [1,3,0,0,5,9,6,11,7,0,8,2] [] Required := by
  refine splitGap ?_ step287930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287931⟩, step287932⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287934 : Forces 13 101 13 [1,3,0,0,5,9,6,0,7,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step287935 : Forces 13 101 13 [1,3,12,0,5,9,6,0,7,11,8,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step287936 : Forces 13 101 13 [1,3,0,12,5,9,6,0,7,11,8,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step287937 : Forces 13 101 13 [1,3,0,0,5,9,6,12,7,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step198137 : Forces 13 101 12 [1,3,0,0,5,9,6,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step287934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287935⟩, step287936⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287937⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124337 : Forces 13 101 11 [1,3,0,0,5,9,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step198133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198134⟩, step198135⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198136⟩, True.intro⟩, step198137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68072 : Forces 13 101 10 [1,3,0,0,5,9,6,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step124337
  decide +kernel

theorem step198138 : Forces 13 101 12 [1,3,0,0,5,0,6,9,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step198139 : Forces 13 101 12 [1,3,11,0,5,0,6,9,7,0,8,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step198140 : Forces 13 101 12 [1,3,0,11,5,0,6,9,7,0,8,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step198141 : Forces 13 101 12 [1,3,0,0,5,11,6,9,7,0,8,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step198142 : Forces 13 101 12 [1,3,0,0,5,0,6,9,7,11,8,2] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step124338 : Forces 13 101 11 [1,3,0,0,5,0,6,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step198138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198139⟩, step198140⟩, True.intro⟩, step198141⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68073 : Forces 13 101 10 [1,3,0,0,5,0,6,9,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step124338
  decide +kernel

theorem step198143 : Forces 13 101 12 [1,3,0,0,5,0,6,0,7,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step287938 : Forces 13 101 13 [1,3,11,0,5,0,6,0,7,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step287939 : Forces 13 101 13 [1,3,11,12,5,0,6,0,7,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step287940 : Forces 13 101 13 [1,3,11,0,5,12,6,0,7,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step287941 : Forces 13 101 13 [1,3,11,0,5,0,6,12,7,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step198144 : Forces 13 101 12 [1,3,11,0,5,0,6,0,7,9,8,2] [] Required := by
  refine splitGap ?_ step287938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step287939⟩, True.intro⟩, step287940⟩, True.intro⟩, step287941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198145 : Forces 13 101 12 [1,3,0,11,5,0,6,0,7,9,8,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step198146 : Forces 13 101 12 [1,3,0,0,5,11,6,0,7,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step198147 : Forces 13 101 12 [1,3,0,0,5,0,6,11,7,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step124339 : Forces 13 101 11 [1,3,0,0,5,0,6,0,7,9,8,2] [] Required := by
  refine splitGap ?_ step198143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198144⟩, step198145⟩, True.intro⟩, step198146⟩, True.intro⟩, step198147⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68074 : Forces 13 101 10 [1,3,0,0,5,0,6,0,7,9,8,2] [] Required := by
  refine advance 10 12 ?_ step124339
  decide +kernel

theorem step32015 : Forces 13 101 9 [1,3,0,0,5,0,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step68069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68070⟩, step68071⟩, True.intro⟩, step68072⟩, True.intro⟩, step68073⟩, True.intro⟩, step68074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14408 : Forces 13 101 8 [1,3,0,0,5,0,6,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step32009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32010⟩, step32011⟩, True.intro⟩, step32012⟩, True.intro⟩, step32013⟩, True.intro⟩, step32014⟩, step32015⟩, True.intro⟩
  decide +kernel

end Pure13L101
