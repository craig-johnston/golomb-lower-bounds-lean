import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7384 : Forces 13 101 7 [1,0,0,0,3,0,4,0,5,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1964c524c92839320c51e5962882),(1,p 0x1964c52499283911cc51a4922082),(1,p 0x64c528990838f18c51638e1882)] ?_
  decide +kernel

theorem step35961 : Forces 13 101 9 [1,6,0,0,3,0,4,0,5,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step76289 : Forces 13 101 10 [1,6,8,0,3,0,4,0,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step76290 : Forces 13 101 10 [1,6,8,9,3,0,4,0,5,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step76291 : Forces 13 101 10 [1,6,8,0,3,9,4,0,5,0,0,2] [] Required := by
  refine priced 9998 [(714,p 0x32c98a499290712830941478e41862083102),(1429,p 0x1954a5244210)] ?_
  decide +kernel

theorem step76292 : Forces 13 101 10 [1,6,8,0,3,0,4,9,5,0,0,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step76293 : Forces 13 101 10 [1,6,8,0,3,0,4,0,5,9,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step136429 : Forces 13 101 11 [1,6,8,0,3,0,4,0,5,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step136430 : Forces 13 101 11 [1,6,8,10,3,0,4,0,5,0,9,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step136431 : Forces 13 101 11 [1,6,8,0,3,10,4,0,5,0,9,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step136432 : Forces 13 101 11 [1,6,8,0,3,0,4,10,5,0,9,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step136433 : Forces 13 101 11 [1,6,8,0,3,0,4,0,5,10,9,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step76294 : Forces 13 101 10 [1,6,8,0,3,0,4,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step136429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136430⟩, True.intro⟩, step136431⟩, True.intro⟩, step136432⟩, True.intro⟩, step136433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35962 : Forces 13 101 9 [1,6,8,0,3,0,4,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step76289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76290⟩, True.intro⟩, step76291⟩, True.intro⟩, step76292⟩, True.intro⟩, step76293⟩, step76294⟩, True.intro⟩
  decide +kernel

theorem step35963 : Forces 13 101 9 [1,6,0,8,3,0,4,0,5,0,0,2] [] Required := by
  refine priced 9999 [(833,p 0x65931492e520e4c831439882c518828c2),(278,p 0x65931492a4a0e44731439882c518828c2),(556,p 0x64a528318c)] ?_
  decide +kernel

theorem step35964 : Forces 13 101 9 [1,6,0,0,3,8,4,0,5,0,0,2] [] Required := by
  refine priced 9999 [(476,p 0x659314932620e29061482913c718838c2),(476,p 0x1964a524990838b1c318818c2),(477,p 0x657294910840b1c318818c2),(1904,p 0x5ad6)] ?_
  decide +kernel

theorem step35965 : Forces 13 101 9 [1,6,0,0,3,0,4,8,5,0,0,2] [] Required := by
  refine priced 9997 [(476,p 0x659314918a40b51c992628f34518828c2),(476,p 0x659314918a40a51c992628f2c518828c2),(953,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step76295 : Forces 13 101 10 [1,6,0,0,3,0,4,0,5,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step136434 : Forces 13 101 11 [1,6,9,0,3,0,4,0,5,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step136435 : Forces 13 101 11 [1,6,9,10,3,0,4,0,5,8,0,2] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step136436 : Forces 13 101 11 [1,6,9,0,3,10,4,0,5,8,0,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step136437 : Forces 13 101 11 [1,6,9,0,3,0,4,10,5,8,0,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step136438 : Forces 13 101 11 [1,6,9,0,3,0,4,0,5,8,10,2] [] Required := by
  refine priced 4 [(1,p 0x992838f1cc5162906)] ?_
  decide +kernel

theorem step76296 : Forces 13 101 10 [1,6,9,0,3,0,4,0,5,8,0,2] [] Required := by
  refine splitGap ?_ step136434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136435⟩, True.intro⟩, step136436⟩, True.intro⟩, step136437⟩, True.intro⟩, True.intro⟩, step136438⟩, True.intro⟩
  decide +kernel

theorem step76297 : Forces 13 101 10 [1,6,0,9,3,0,4,0,5,8,0,2] [] Required := by
  refine priced 10000 [(556,p 0x3262d4316932520e44831439882c518828c2),(555,p 0x3262d431692a520e44831439882c518828c2),(1111,p 0xc5ac318c)] ?_
  decide +kernel

theorem step76298 : Forces 13 101 10 [1,6,0,0,3,9,4,0,5,8,0,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step76299 : Forces 13 101 10 [1,6,0,0,3,0,4,9,5,8,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step136439 : Forces 13 101 11 [1,6,0,0,3,0,4,0,5,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step136440 : Forces 13 101 11 [1,6,10,0,3,0,4,0,5,8,9,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step136441 : Forces 13 101 11 [1,6,0,10,3,0,4,0,5,8,9,2] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step136442 : Forces 13 101 11 [1,6,0,0,3,10,4,0,5,8,9,2] [] Required := by
  refine collision 4 7 9 11 17 ?_
  decide +kernel

theorem step136443 : Forces 13 101 11 [1,6,0,0,3,0,4,10,5,8,9,2] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step76300 : Forces 13 101 10 [1,6,0,0,3,0,4,0,5,8,9,2] [] Required := by
  refine splitGap ?_ step136439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136440⟩, step136441⟩, True.intro⟩, step136442⟩, True.intro⟩, step136443⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35966 : Forces 13 101 9 [1,6,0,0,3,0,4,0,5,8,0,2] [] Required := by
  refine splitGap ?_ step76295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76296⟩, step76297⟩, True.intro⟩, step76298⟩, True.intro⟩, step76299⟩, True.intro⟩, True.intro⟩, step76300⟩, True.intro⟩
  decide +kernel

theorem step76301 : Forces 13 101 10 [1,6,0,0,3,0,4,0,5,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step213214 : Forces 13 101 12 [1,6,9,0,3,0,4,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step213215 : Forces 13 101 12 [1,6,9,11,3,0,4,0,5,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step213216 : Forces 13 101 12 [1,6,9,0,3,11,4,0,5,0,8,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step213217 : Forces 13 101 12 [1,6,9,0,3,0,4,11,5,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step213218 : Forces 13 101 12 [1,6,9,0,3,0,4,0,5,11,8,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step136444 : Forces 13 101 11 [1,6,9,0,3,0,4,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step213214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213215⟩, True.intro⟩, step213216⟩, True.intro⟩, step213217⟩, True.intro⟩, step213218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76302 : Forces 13 101 10 [1,6,9,0,3,0,4,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step136444
  decide +kernel

theorem step213219 : Forces 13 101 12 [1,6,0,9,3,0,4,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step213220 : Forces 13 101 12 [1,6,11,9,3,0,4,0,5,0,8,2] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step213221 : Forces 13 101 12 [1,6,0,9,3,11,4,0,5,0,8,2] [] Required := by
  refine priced 9 [(1,p 0x64c524a948389418420a2c518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step213222 : Forces 13 101 12 [1,6,0,9,3,0,4,11,5,0,8,2] [] Required := by
  refine priced 10002 [(222,p 0xc98a48c520628e4c9314418834518828c2),(445,p 0xc98a48c520628e4c931441882c518828c2),(222,p 0xc98a48b520528e4c931441882c518828c2)] ?_
  decide +kernel

theorem step378760 : Forces 13 101 14 [1,6,0,9,3,0,4,0,5,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step378761 : Forces 13 101 14 [1,6,13,9,3,0,4,0,5,11,8,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step378762 : Forces 13 101 14 [1,6,0,9,3,13,4,0,5,11,8,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step378763 : Forces 13 101 14 [1,6,0,9,3,0,4,13,5,11,8,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step305946 : Forces 13 101 13 [1,6,0,9,3,0,4,0,5,11,8,2] [] Required := by
  refine splitGap ?_ step378760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378761⟩, True.intro⟩, True.intro⟩, step378762⟩, True.intro⟩, step378763⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213223 : Forces 13 101 12 [1,6,0,9,3,0,4,0,5,11,8,2] [] Required := by
  refine advance 3 5 ?_ step305946
  decide +kernel

theorem step136445 : Forces 13 101 11 [1,6,0,9,3,0,4,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step213219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213220⟩, True.intro⟩, True.intro⟩, step213221⟩, True.intro⟩, step213222⟩, True.intro⟩, step213223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76303 : Forces 13 101 10 [1,6,0,9,3,0,4,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step136445
  decide +kernel

theorem step213224 : Forces 13 101 12 [1,6,0,0,3,9,4,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step419308 : Forces 13 101 15 [1,6,11,0,3,9,4,0,5,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step419309 : Forces 13 101 15 [1,6,11,14,3,9,4,0,5,0,8,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step419310 : Forces 13 101 15 [1,6,11,0,3,9,4,14,5,0,8,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step438955 : Forces 13 101 16 [1,6,11,0,3,9,4,0,5,14,8,2] [15] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step438956 : Forces 13 101 16 [1,6,11,15,3,9,4,0,5,14,8,2] [] Required := by
  refine collision 2 5 8 12 29 ?_
  decide +kernel

theorem step438957 : Forces 13 101 16 [1,6,11,0,3,9,4,15,5,14,8,2] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step419311 : Forces 13 101 15 [1,6,11,0,3,9,4,0,5,14,8,2] [] Required := by
  refine splitGap ?_ step438955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438956⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438957⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378764 : Forces 13 101 14 [1,6,11,0,3,9,4,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step419308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419309⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419310⟩, True.intro⟩, step419311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305947 : Forces 13 101 13 [1,6,11,0,3,9,4,0,5,0,8,2] [] Required := by
  refine advance 5 7 ?_ step378764
  decide +kernel

theorem step213225 : Forces 13 101 12 [1,6,11,0,3,9,4,0,5,0,8,2] [] Required := by
  refine advance 4 6 ?_ step305947
  decide +kernel

theorem step213226 : Forces 13 101 12 [1,6,0,11,3,9,4,0,5,0,8,2] [] Required := by
  refine priced 9 [(1,p 0x64c524a948389418420a2c518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step213227 : Forces 13 101 12 [1,6,0,0,3,9,4,11,5,0,8,2] [] Required := by
  refine collision 4 7 7 9 16 ?_
  decide +kernel

theorem step213228 : Forces 13 101 12 [1,6,0,0,3,9,4,0,5,11,8,2] [] Required := by
  refine collision 4 7 8 10 16 ?_
  decide +kernel

theorem step136446 : Forces 13 101 11 [1,6,0,0,3,9,4,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step213224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213225⟩, step213226⟩, True.intro⟩, True.intro⟩, True.intro⟩, step213227⟩, True.intro⟩, step213228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76304 : Forces 13 101 10 [1,6,0,0,3,9,4,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step136446
  decide +kernel

theorem step76305 : Forces 13 101 10 [1,6,0,0,3,0,4,9,5,0,8,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a40a51c992628f34518828c2),(1,p 0x19314918a40a51c992628d2c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step213229 : Forces 13 101 12 [1,6,0,0,3,0,4,0,5,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step213230 : Forces 13 101 12 [1,6,11,0,3,0,4,0,5,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step213231 : Forces 13 101 12 [1,6,0,11,3,0,4,0,5,9,8,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step213232 : Forces 13 101 12 [1,6,0,0,3,11,4,0,5,9,8,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step213233 : Forces 13 101 12 [1,6,0,0,3,0,4,11,5,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step136447 : Forces 13 101 11 [1,6,0,0,3,0,4,0,5,9,8,2] [] Required := by
  refine splitGap ?_ step213229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213230⟩, step213231⟩, True.intro⟩, step213232⟩, True.intro⟩, step213233⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76306 : Forces 13 101 10 [1,6,0,0,3,0,4,0,5,9,8,2] [] Required := by
  refine advance 10 12 ?_ step136447
  decide +kernel

theorem step35967 : Forces 13 101 9 [1,6,0,0,3,0,4,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step76301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76302⟩, step76303⟩, True.intro⟩, step76304⟩, True.intro⟩, step76305⟩, True.intro⟩, step76306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16077 : Forces 13 101 8 [1,6,0,0,3,0,4,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step35961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35962⟩, step35963⟩, True.intro⟩, step35964⟩, True.intro⟩, step35965⟩, True.intro⟩, step35966⟩, step35967⟩, True.intro⟩
  decide +kernel

theorem step7385 : Forces 13 101 7 [1,6,0,0,3,0,4,0,5,0,0,2] [] Required := by
  refine advance 0 2 ?_ step16077
  decide +kernel

theorem step16078 : Forces 13 101 8 [1,0,6,0,3,0,4,0,5,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f1483162882),(1,p 0xcb262924c941c88e628d1083122082),(1,p 0xc98a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step76307 : Forces 13 101 10 [1,7,6,0,3,0,4,0,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step76308 : Forces 13 101 10 [1,7,6,9,3,0,4,0,5,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step76309 : Forces 13 101 10 [1,7,6,0,3,9,4,0,5,0,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step76310 : Forces 13 101 10 [1,7,6,0,3,0,4,9,5,0,0,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step76311 : Forces 13 101 10 [1,7,6,0,3,0,4,0,5,9,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step136448 : Forces 13 101 11 [1,7,6,0,3,0,4,0,5,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step136449 : Forces 13 101 11 [1,7,6,10,3,0,4,0,5,0,9,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step136450 : Forces 13 101 11 [1,7,6,0,3,10,4,0,5,0,9,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step136451 : Forces 13 101 11 [1,7,6,0,3,0,4,10,5,0,9,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step136452 : Forces 13 101 11 [1,7,6,0,3,0,4,0,5,10,9,2] [] Required := by
  refine priced 4 [(1,p 0x992838f1cc5162906)] ?_
  decide +kernel

theorem step76312 : Forces 13 101 10 [1,7,6,0,3,0,4,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step136448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136449⟩, True.intro⟩, step136450⟩, True.intro⟩, step136451⟩, True.intro⟩, step136452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35968 : Forces 13 101 9 [1,7,6,0,3,0,4,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step76307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76308⟩, True.intro⟩, step76309⟩, True.intro⟩, step76310⟩, True.intro⟩, step76311⟩, step76312⟩, True.intro⟩
  decide +kernel

theorem step16079 : Forces 13 101 8 [1,7,6,0,3,0,4,0,5,0,0,2] [] Required := by
  refine advance 0 2 ?_ step35968
  decide +kernel

theorem step16080 : Forces 13 101 8 [1,0,6,7,3,0,4,0,5,0,0,2] [] Required := by
  refine priced 10000 [(667,p 0x32c98a499250726418a1cc4162882),(666,p 0x32c98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step16081 : Forces 13 101 8 [1,0,6,0,3,7,4,0,5,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x65931492e520e250612828f1c83162882),(1,p 0x32c98a493250710830b14830e1882),(1,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step16082 : Forces 13 101 8 [1,0,6,0,3,0,4,7,5,0,0,2] [] Required := by
  refine priced 9998 [(166,p 0x659314918a40c51c992628f1883162882),(622,p 0x659314918a40a51c992628f1883162882),(166,p 0x659314918a40a51c88e628b1483162882),(125,p 0xc94a50f1cc50e1882)] ?_
  decide +kernel

theorem step16083 : Forces 13 101 8 [1,0,6,0,3,0,4,0,5,7,0,2] [] Required := by
  refine priced 10004 [(36,p 0x64c5a862d264c41ca94628f1c831e3882),(393,p 0x64c5a862d254a41c990628f1c83162882),(1178,p 0x64c5a862d254941c78e628b14830e1882),(107,p 0x18b58f18c50e1882)] ?_
  decide +kernel

theorem step35969 : Forces 13 101 9 [1,0,6,0,3,0,4,0,5,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step35970 : Forces 13 101 9 [1,8,6,0,3,0,4,0,5,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step35971 : Forces 13 101 9 [1,0,6,8,3,0,4,0,5,0,7,2] [] Required := by
  refine priced 10004 [(385,p 0x19314932620e4c831441881cc3162882),(192,p 0xc98a495250722398a1cc4162882),(577,p 0xc98a495250722398a1cc4122082),(961,p 0xa1082)] ?_
  decide +kernel

theorem step35972 : Forces 13 101 9 [1,0,6,0,3,8,4,0,5,0,7,2] [] Required := by
  refine priced 10004 [(417,p 0x19314932620e29061482911c831e3882),(583,p 0xc98a493250710830d14830e1882),(667,p 0x294a0e1882)] ?_
  decide +kernel

theorem step35973 : Forces 13 101 9 [1,0,6,0,3,0,4,8,5,0,7,2] [] Required := by
  refine priced 10000 [(577,p 0x19314918a40c51c992628f1883162882),(192,p 0x19314918a40c51c992628d1883162882),(769,p 0x294a0e630910830e1882),(97,p 0xc630910830e1882),(96,p 0x18c60e1882)] ?_
  decide +kernel

theorem step35974 : Forces 13 101 9 [1,0,6,0,3,0,4,0,5,8,7,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step16084 : Forces 13 101 8 [1,0,6,0,3,0,4,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step35969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35970⟩, True.intro⟩, step35971⟩, True.intro⟩, step35972⟩, True.intro⟩, step35973⟩, True.intro⟩, step35974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7386 : Forces 13 101 7 [1,0,6,0,3,0,4,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step16078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16079⟩, True.intro⟩, step16080⟩, True.intro⟩, step16081⟩, True.intro⟩, step16082⟩, True.intro⟩, step16083⟩, step16084⟩, True.intro⟩
  decide +kernel

theorem step7387 : Forces 13 101 7 [1,0,0,6,3,0,4,0,5,0,0,2] [] Required := by
  refine priced 10000 [(370,p 0xcb2629264c41c99262893107962882),(371,p 0xcb2629254941c88e62873105962882),(370,p 0xcb2629254941c78e62873105922082),(185,p 0x65529490a1082),(741,p 0x316b0a1082)] ?_
  decide +kernel

theorem step7388 : Forces 13 101 7 [1,0,0,0,3,6,4,0,5,0,0,2] [] Required := by
  refine priced 9999 [(357,p 0xcb2629264c41c620c31052679e3882),(119,p 0xcb2629254941c4a0c25051e79e3882),(357,p 0x32c98a49321071a38e1882),(596,p 0x19294a1238e1882)] ?_
  decide +kernel

theorem step7389 : Forces 13 101 7 [1,0,0,0,3,0,4,6,5,0,0,2] [] Required := by
  refine priced 10004 [(109,p 0xcb26292314818a39930c52689a3082),(181,p 0xcb26292314818a39324c51e5962882),(471,p 0x659314918a41320c51e5962882),(181,p 0x659314918a41320c51a5962882),(725,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step7390 : Forces 13 101 7 [1,0,0,0,3,0,4,0,5,6,0,2] [] Required := by
  refine priced 9999 [(192,p 0xc98b50c5a4c98839528c51e79a3082),(193,p 0xc98b50c5a4a94839120c51e5962882),(769,p 0xc98b50c5a4a92838f1cc51a58e1882),(384,p 0xc98b50c5a4992838f1cc51658e1882)] ?_
  decide +kernel

theorem step16085 : Forces 13 101 8 [1,0,0,0,3,0,4,0,5,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step16086 : Forces 13 101 8 [1,7,0,0,3,0,4,0,5,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step76313 : Forces 13 101 10 [1,0,7,0,3,0,4,0,5,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step213234 : Forces 13 101 12 [1,9,7,0,3,0,4,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step213235 : Forces 13 101 12 [1,9,7,11,3,0,4,0,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step305948 : Forces 13 101 13 [1,9,7,0,3,11,4,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step305949 : Forces 13 101 13 [1,9,7,12,3,11,4,0,5,0,6,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step305950 : Forces 13 101 13 [1,9,7,0,3,11,4,12,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step305951 : Forces 13 101 13 [1,9,7,0,3,11,4,0,5,12,6,2] [] Required := by
  refine collision 4 7 9 11 18 ?_
  decide +kernel

theorem step213236 : Forces 13 101 12 [1,9,7,0,3,11,4,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step305948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305949⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305950⟩, True.intro⟩, step305951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213237 : Forces 13 101 12 [1,9,7,0,3,0,4,11,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step213238 : Forces 13 101 12 [1,9,7,0,3,0,4,0,5,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step136453 : Forces 13 101 11 [1,9,7,0,3,0,4,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step213234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213235⟩, True.intro⟩, step213236⟩, True.intro⟩, step213237⟩, True.intro⟩, step213238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76314 : Forces 13 101 10 [1,9,7,0,3,0,4,0,5,0,6,2] [] Required := by
  refine advance 0 2 ?_ step136453
  decide +kernel

theorem step76315 : Forces 13 101 10 [1,0,7,9,3,0,4,0,5,0,6,2] [] Required := by
  refine priced 10000 [(833,p 0xc98a499250726418a1cc4162882),(417,p 0xc98a49325071e398a18c4162882)] ?_
  decide +kernel

theorem step136454 : Forces 13 101 11 [1,0,7,0,3,9,4,0,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step419312 : Forces 13 101 15 [1,10,7,0,3,9,4,0,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step419313 : Forces 13 101 15 [1,10,7,14,3,9,4,0,5,0,6,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step419314 : Forces 13 101 15 [1,10,7,0,3,9,4,14,5,0,6,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step419315 : Forces 13 101 15 [1,10,7,0,3,9,4,0,5,14,6,2] [] Required := by
  refine priced 4 [(1,p 0x132507162906)] ?_
  decide +kernel

theorem step378765 : Forces 13 101 14 [1,10,7,0,3,9,4,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step419312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419313⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419314⟩, True.intro⟩, step419315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305952 : Forces 13 101 13 [1,10,7,0,3,9,4,0,5,0,6,2] [] Required := by
  refine advance 5 7 ?_ step378765
  decide +kernel

theorem step213239 : Forces 13 101 12 [1,10,7,0,3,9,4,0,5,0,6,2] [] Required := by
  refine advance 4 6 ?_ step305952
  decide +kernel

theorem step136455 : Forces 13 101 11 [1,10,7,0,3,9,4,0,5,0,6,2] [] Required := by
  refine advance 0 2 ?_ step213239
  decide +kernel

theorem step136456 : Forces 13 101 11 [1,0,7,10,3,9,4,0,5,0,6,2] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step136457 : Forces 13 101 11 [1,0,7,0,3,9,4,10,5,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step136458 : Forces 13 101 11 [1,0,7,0,3,9,4,0,5,10,6,2] [] Required := by
  refine collision 4 7 9 11 16 ?_
  decide +kernel

theorem step76316 : Forces 13 101 10 [1,0,7,0,3,9,4,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step136454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136455⟩, True.intro⟩, step136456⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136457⟩, True.intro⟩, step136458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76317 : Forces 13 101 10 [1,0,7,0,3,0,4,9,5,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0x19314918a40c51c992628f1883162882),(454,p 0x19314918a40a51c992628f1883162882)] ?_
  decide +kernel

theorem step76318 : Forces 13 101 10 [1,0,7,0,3,0,4,0,5,9,6,2] [] Required := by
  refine priced 4 [(1,p 0x4c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step35975 : Forces 13 101 9 [1,0,7,0,3,0,4,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step76313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76314⟩, True.intro⟩, step76315⟩, True.intro⟩, step76316⟩, True.intro⟩, step76317⟩, True.intro⟩, step76318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16087 : Forces 13 101 8 [1,0,7,0,3,0,4,0,5,0,6,2] [] Required := by
  refine advance 10 12 ?_ step35975
  decide +kernel

theorem step16088 : Forces 13 101 8 [1,0,0,7,3,0,4,0,5,0,6,2] [] Required := by
  refine priced 10000 [(186,p 0x32629264c41ca9262893107962882),(373,p 0x32629264941c99062873105962882),(124,p 0x32629254941c88e62873105962882),(373,p 0x32629254941c78e62873105922082),(124,p 0x3262924c941c78e62873105922082),(777,p 0xa1082)] ?_
  decide +kernel

theorem step16089 : Forces 13 101 8 [1,0,0,0,3,7,4,0,5,0,6,2] [] Required := by
  refine priced 9998 [(333,p 0x32629264c41c620c31052679e3882),(667,p 0xc98a49325071e58e1882),(1667,p 0x38a1082)] ?_
  decide +kernel

theorem step16090 : Forces 13 101 8 [1,0,0,0,3,0,4,7,5,0,6,2] [] Required := by
  refine priced 10000 [(667,p 0x326292314818a39324c51e5962882),(166,p 0x326292314818a39324c51e5922082),(334,p 0x20c61248e1882),(333,p 0x1cc61238e1882),(500,p 0x1238a1082)] ?_
  decide +kernel

theorem step16091 : Forces 13 101 8 [1,0,0,0,3,0,4,0,5,7,6,2] [] Required := by
  refine priced 10003 [(380,p 0xc98839324c51e7962882),(126,p 0xa92838f1cc51e5962882),(633,p 0x992838f1cc51a58e1882),(507,p 0x990838f18c51638e1882)] ?_
  decide +kernel

theorem step7391 : Forces 13 101 7 [1,0,0,0,3,0,4,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step16085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16086⟩, step16087⟩, step16088⟩, True.intro⟩, step16089⟩, True.intro⟩, step16090⟩, True.intro⟩, step16091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2940 : Forces 13 101 6 [1,0,0,0,3,0,4,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step7384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7385⟩, step7386⟩, step7387⟩, True.intro⟩, step7388⟩, True.intro⟩, step7389⟩, True.intro⟩, step7390⟩, step7391⟩, True.intro⟩
  decide +kernel

end Pure13L101
