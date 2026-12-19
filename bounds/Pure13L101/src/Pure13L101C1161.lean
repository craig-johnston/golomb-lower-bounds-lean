import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step36018 : Forces 13 101 9 [1,0,0,0,3,0,4,0,6,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step136508 : Forces 13 101 11 [1,8,0,0,3,0,4,0,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step213282 : Forces 13 101 12 [1,8,10,0,3,0,4,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step305977 : Forces 13 101 13 [1,8,10,11,3,0,4,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step305978 : Forces 13 101 13 [1,8,10,11,3,12,4,0,6,0,5,2] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step305979 : Forces 13 101 13 [1,8,10,11,3,0,4,12,6,0,5,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step305980 : Forces 13 101 13 [1,8,10,11,3,0,4,0,6,12,5,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step213283 : Forces 13 101 12 [1,8,10,11,3,0,4,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step305977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305978⟩, True.intro⟩, step305979⟩, True.intro⟩, step305980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213284 : Forces 13 101 12 [1,8,10,0,3,11,4,0,6,0,5,2] [] Required := by
  refine collision 1 3 4 7 18 ?_
  decide +kernel

theorem step213285 : Forces 13 101 12 [1,8,10,0,3,0,4,11,6,0,5,2] [] Required := by
  refine priced 9996 [(208,p 0xc98a48c520628e4c931488e41862083102),(625,p 0xc98a48c520628e4c931478c41852082902)] ?_
  decide +kernel

theorem step213286 : Forces 13 101 12 [1,8,10,0,3,0,4,0,6,11,5,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step136509 : Forces 13 101 11 [1,8,10,0,3,0,4,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step213282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213283⟩, True.intro⟩, step213284⟩, True.intro⟩, step213285⟩, True.intro⟩, step213286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213287 : Forces 13 101 12 [1,8,0,10,3,0,4,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step213288 : Forces 13 101 12 [1,8,11,10,3,0,4,0,6,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x32629264c41c99262873103186),(1,p 0x1931492a4a0e4483143988),(2,p 0x1931492a4a0e4473143988)] ?_
  decide +kernel

theorem step213289 : Forces 13 101 12 [1,8,0,10,3,11,4,0,6,0,5,2] [] Required := by
  refine priced 25 [(1,p 0xc98a49931071483094144a083c718838c2),(2,p 0x193149264a0e2c318818c2)] ?_
  decide +kernel

theorem step213290 : Forces 13 101 12 [1,8,0,10,3,0,4,11,6,0,5,2] [] Required := by
  refine priced 10002 [(222,p 0xc98a48c520628e4c9314418834518828c2),(445,p 0xc98a48c520628e4c931441882c518828c2),(222,p 0xc98a48b520528e4c931441882c518828c2)] ?_
  decide +kernel

theorem step305981 : Forces 13 101 13 [1,8,0,10,3,0,4,0,6,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step305982 : Forces 13 101 13 [1,8,12,10,3,0,4,0,6,11,5,2] [] Required := by
  refine collision 2 4 8 11 22 ?_
  decide +kernel

theorem step305983 : Forces 13 101 13 [1,8,0,10,3,12,4,0,6,11,5,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step305984 : Forces 13 101 13 [1,8,0,10,3,0,4,12,6,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step213291 : Forces 13 101 12 [1,8,0,10,3,0,4,0,6,11,5,2] [] Required := by
  refine splitGap ?_ step305981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305982⟩, True.intro⟩, True.intro⟩, step305983⟩, True.intro⟩, step305984⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136510 : Forces 13 101 11 [1,8,0,10,3,0,4,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step213287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213288⟩, True.intro⟩, True.intro⟩, step213289⟩, True.intro⟩, step213290⟩, True.intro⟩, step213291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213292 : Forces 13 101 12 [1,8,0,0,3,10,4,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step305985 : Forces 13 101 13 [1,8,11,0,3,10,4,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step305986 : Forces 13 101 13 [1,8,11,12,3,10,4,0,6,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step305987 : Forces 13 101 13 [1,8,11,0,3,10,4,12,6,0,5,2] [] Required := by
  refine priced 28 [(2,p 0x19314918a40c51c88e41852082902),(1,p 0x64a5242908)] ?_
  decide +kernel

theorem step305988 : Forces 13 101 13 [1,8,11,0,3,10,4,0,6,12,5,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step213293 : Forces 13 101 12 [1,8,11,0,3,10,4,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step305985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305986⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305987⟩, True.intro⟩, step305988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213294 : Forces 13 101 12 [1,8,0,11,3,10,4,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step213295 : Forces 13 101 12 [1,8,0,0,3,10,4,11,6,0,5,2] [] Required := by
  refine collision 4 7 7 9 17 ?_
  decide +kernel

theorem step213296 : Forces 13 101 12 [1,8,0,0,3,10,4,0,6,11,5,2] [] Required := by
  refine collision 4 7 8 10 17 ?_
  decide +kernel

theorem step136511 : Forces 13 101 11 [1,8,0,0,3,10,4,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step213292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213293⟩, step213294⟩, True.intro⟩, True.intro⟩, True.intro⟩, step213295⟩, True.intro⟩, step213296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136512 : Forces 13 101 11 [1,8,0,0,3,0,4,10,6,0,5,2] [] Required := by
  refine priced 25 [(1,p 0x19314918a40c51ca9262913c518828c2),(1,p 0x19314918a40c51c992628f34518828c2),(1,p 0x1218c6)] ?_
  decide +kernel

theorem step136513 : Forces 13 101 11 [1,8,0,0,3,0,4,0,6,10,5,2] [] Required := by
  refine priced 10001 [(294,p 0x64c41c992628f2c518828c2),(1177,p 0x4c941c78e628d2c318818c2),(294,p 0x4c941c78e628b2c318818c2)] ?_
  decide +kernel

theorem step76399 : Forces 13 101 10 [1,8,0,0,3,0,4,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step136508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136509⟩, step136510⟩, True.intro⟩, step136511⟩, True.intro⟩, step136512⟩, True.intro⟩, step136513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36019 : Forces 13 101 9 [1,8,0,0,3,0,4,0,6,0,5,2] [] Required := by
  refine advance 0 2 ?_ step76399
  decide +kernel

theorem step76400 : Forces 13 101 10 [1,0,8,0,3,0,4,0,6,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step213297 : Forces 13 101 12 [1,9,8,0,3,0,4,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step213298 : Forces 13 101 12 [1,9,8,11,3,0,4,0,6,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x32629264c41c99262873103186),(1,p 0x1931492a4a0e4483143988),(2,p 0x1931492a4a0e4473143988)] ?_
  decide +kernel

theorem step213299 : Forces 13 101 12 [1,9,8,0,3,11,4,0,6,0,5,2] [] Required := by
  refine collision 0 3 4 7 18 ?_
  decide +kernel

theorem step213300 : Forces 13 101 12 [1,9,8,0,3,0,4,11,6,0,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step213301 : Forces 13 101 12 [1,9,8,0,3,0,4,0,6,11,5,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step136514 : Forces 13 101 11 [1,9,8,0,3,0,4,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step213297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213298⟩, True.intro⟩, step213299⟩, True.intro⟩, step213300⟩, True.intro⟩, step213301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76401 : Forces 13 101 10 [1,9,8,0,3,0,4,0,6,0,5,2] [] Required := by
  refine advance 0 2 ?_ step136514
  decide +kernel

theorem step76402 : Forces 13 101 10 [1,0,8,9,3,0,4,0,6,0,5,2] [] Required := by
  refine priced 400 [(1,p 0x193149324a0e4c9314498820c31e3882),(28,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a495250726418a1cc4162882),(10,p 0xc98a493250722398a18c4162882),(2,p 0xc98a49325071e398a18c4162882),(10,p 0xc98a49325071e398a18c4122082)] ?_
  decide +kernel

theorem step136515 : Forces 13 101 11 [1,0,8,0,3,9,4,0,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step419328 : Forces 13 101 15 [1,10,8,0,3,9,4,0,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step419329 : Forces 13 101 15 [1,10,8,14,3,9,4,0,6,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step419330 : Forces 13 101 15 [1,10,8,0,3,9,4,14,6,0,5,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step419331 : Forces 13 101 15 [1,10,8,0,3,9,4,0,6,14,5,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step378800 : Forces 13 101 14 [1,10,8,0,3,9,4,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step419328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419329⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419330⟩, True.intro⟩, step419331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305989 : Forces 13 101 13 [1,10,8,0,3,9,4,0,6,0,5,2] [] Required := by
  refine advance 5 7 ?_ step378800
  decide +kernel

theorem step213302 : Forces 13 101 12 [1,10,8,0,3,9,4,0,6,0,5,2] [] Required := by
  refine advance 4 6 ?_ step305989
  decide +kernel

theorem step136516 : Forces 13 101 11 [1,10,8,0,3,9,4,0,6,0,5,2] [] Required := by
  refine advance 0 2 ?_ step213302
  decide +kernel

theorem step136517 : Forces 13 101 11 [1,0,8,10,3,9,4,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step136518 : Forces 13 101 11 [1,0,8,0,3,9,4,10,6,0,5,2] [] Required := by
  refine collision 4 7 7 9 16 ?_
  decide +kernel

theorem step136519 : Forces 13 101 11 [1,0,8,0,3,9,4,0,6,10,5,2] [] Required := by
  refine collision 4 7 8 10 16 ?_
  decide +kernel

theorem step76403 : Forces 13 101 10 [1,0,8,0,3,9,4,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step136515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136516⟩, True.intro⟩, step136517⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136518⟩, True.intro⟩, step136519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76404 : Forces 13 101 10 [1,0,8,0,3,0,4,9,6,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0x19314918a40c51c992628f1883162882),(454,p 0x19314918a40a51c992628f1883162882)] ?_
  decide +kernel

theorem step76405 : Forces 13 101 10 [1,0,8,0,3,0,4,0,6,9,5,2] [] Required := by
  refine priced 4 [(1,p 0x4c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step36020 : Forces 13 101 9 [1,0,8,0,3,0,4,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step76400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76401⟩, True.intro⟩, step76402⟩, True.intro⟩, step76403⟩, True.intro⟩, step76404⟩, True.intro⟩, step76405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76406 : Forces 13 101 10 [1,0,0,8,3,0,4,0,6,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step305990 : Forces 13 101 13 [1,9,0,8,3,0,4,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step305991 : Forces 13 101 13 [1,9,12,8,3,0,4,0,6,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4473143988)] ?_
  decide +kernel

theorem step305992 : Forces 13 101 13 [1,9,0,8,3,12,4,0,6,0,5,2] [] Required := by
  refine priced 25 [(1,p 0xc98a49931071483094144a083c718838c2),(2,p 0x193149264a0e2c318818c2)] ?_
  decide +kernel

theorem step305993 : Forces 13 101 13 [1,9,0,8,3,0,4,12,6,0,5,2] [] Required := by
  refine priced 5001 [(59,p 0xc98a48c520628e4c931449883c618830c2),(237,p 0xc98a48c520628e4c8314418834518828c2),(207,p 0x64c524529044731439882c518828c2)] ?_
  decide +kernel

theorem step378801 : Forces 13 101 14 [1,9,0,8,3,0,4,0,6,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step378802 : Forces 13 101 14 [1,9,13,8,3,0,4,0,6,12,5,2] [] Required := by
  refine collision 0 3 8 11 23 ?_
  decide +kernel

theorem step378803 : Forces 13 101 14 [1,9,0,8,3,13,4,0,6,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step378804 : Forces 13 101 14 [1,9,0,8,3,0,4,13,6,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step305994 : Forces 13 101 13 [1,9,0,8,3,0,4,0,6,12,5,2] [] Required := by
  refine splitGap ?_ step378801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378802⟩, True.intro⟩, True.intro⟩, step378803⟩, True.intro⟩, step378804⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213303 : Forces 13 101 12 [1,9,0,8,3,0,4,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step305990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305991⟩, True.intro⟩, True.intro⟩, step305992⟩, True.intro⟩, step305993⟩, True.intro⟩, step305994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136520 : Forces 13 101 11 [1,9,0,8,3,0,4,0,6,0,5,2] [] Required := by
  refine advance 3 5 ?_ step213303
  decide +kernel

theorem step76407 : Forces 13 101 10 [1,9,0,8,3,0,4,0,6,0,5,2] [] Required := by
  refine advance 0 2 ?_ step136520
  decide +kernel

theorem step76408 : Forces 13 101 10 [1,0,9,8,3,0,4,0,6,0,5,2] [] Required := by
  refine priced 400 [(1,p 0x193149324a0e4c9314498820c31e3882),(28,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a495250726418a1cc4162882),(10,p 0xc98a493250722398a18c4162882),(2,p 0xc98a49325071e398a18c4162882),(10,p 0xc98a49325071e398a18c4122082)] ?_
  decide +kernel

theorem step76409 : Forces 13 101 10 [1,0,0,8,3,9,4,0,6,0,5,2] [] Required := by
  refine priced 10004 [(323,p 0x19314932620e250612828941079a3082),(752,p 0x64c52499283884185922082),(269,p 0x3262924c941c48a1082),(860,p 0xa1082)] ?_
  decide +kernel

theorem step76410 : Forces 13 101 10 [1,0,0,8,3,0,4,9,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52099062873105962882)] ?_
  decide +kernel

theorem step76411 : Forces 13 101 10 [1,0,0,8,3,0,4,0,6,9,5,2] [] Required := by
  refine priced 10002 [(460,p 0x64c41c99062883107962882),(689,p 0x54941c78e62873105922082),(58,p 0x44841c78e628731048a1082),(1034,p 0xa1082)] ?_
  decide +kernel

theorem step36021 : Forces 13 101 9 [1,0,0,8,3,0,4,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step76406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76407⟩, step76408⟩, True.intro⟩, True.intro⟩, step76409⟩, True.intro⟩, step76410⟩, True.intro⟩, step76411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36022 : Forces 13 101 9 [1,0,0,0,3,8,4,0,6,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c420c21051e58e1882),(1666,p 0x38a1082)] ?_
  decide +kernel

theorem step36023 : Forces 13 101 9 [1,0,0,0,3,0,4,8,6,0,5,2] [] Required := by
  refine priced 10000 [(556,p 0x326292314818a39324c5227962882),(277,p 0x326292314818a39324c51e5922082),(1945,p 0x38a1082)] ?_
  decide +kernel

theorem step36024 : Forces 13 101 9 [1,0,0,0,3,0,4,0,6,8,5,2] [] Required := by
  refine priced 5 [(1,p 0xa92838f1cc51a58e1882)] ?_
  decide +kernel

theorem step16116 : Forces 13 101 8 [1,0,0,0,3,0,4,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step36018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36019⟩, step36020⟩, step36021⟩, True.intro⟩, step36022⟩, True.intro⟩, step36023⟩, True.intro⟩, step36024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7406 : Forces 13 101 7 [1,0,0,0,3,0,4,0,6,0,5,2] [] Required := by
  refine advance 10 12 ?_ step16116
  decide +kernel

theorem step36025 : Forces 13 101 9 [1,0,0,0,3,0,4,0,0,6,5,2] [8] Required := by
  refine priced 18 [(1,p 0x32c92839320c51e5962882),(1,p 0x3299283911cc51a4922082),(1,p 0x26990838f18c51638e1882)] ?_
  decide +kernel

theorem step136521 : Forces 13 101 11 [1,8,0,0,3,0,4,0,0,6,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step305995 : Forces 13 101 13 [1,8,10,0,3,0,4,0,0,6,5,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step305996 : Forces 13 101 13 [1,8,10,12,3,0,4,0,0,6,5,2] [] Required := by
  refine priced 4 [(1,p 0x55121071e398a),(2,p 0x264210)] ?_
  decide +kernel

theorem step305997 : Forces 13 101 13 [1,8,10,0,3,12,4,0,0,6,5,2] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step419332 : Forces 13 101 15 [1,8,10,0,3,0,4,12,0,6,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step438962 : Forces 13 101 16 [1,8,10,14,3,0,4,12,0,6,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step438963 : Forces 13 101 16 [1,8,10,14,3,15,4,12,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step438964 : Forces 13 101 16 [1,8,10,14,3,0,4,12,15,6,5,2] [] Required := by
  refine collision 0 4 7 10 33 ?_
  decide +kernel

theorem step419333 : Forces 13 101 15 [1,8,10,14,3,0,4,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step438962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438963⟩, True.intro⟩, True.intro⟩, step438964⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419334 : Forces 13 101 15 [1,8,10,0,3,14,4,12,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step438965 : Forces 13 101 16 [1,8,10,0,3,0,4,12,14,6,5,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step438966 : Forces 13 101 16 [1,8,10,15,3,0,4,12,14,6,5,2] [] Required := by
  refine collision 2 4 8 11 25 ?_
  decide +kernel

theorem step438967 : Forces 13 101 16 [1,8,10,0,3,15,4,12,14,6,5,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step419335 : Forces 13 101 15 [1,8,10,0,3,0,4,12,14,6,5,2] [] Required := by
  refine splitGap ?_ step438965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438966⟩, True.intro⟩, step438967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378805 : Forces 13 101 14 [1,8,10,0,3,0,4,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step419332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419333⟩, True.intro⟩, step419334⟩, True.intro⟩, True.intro⟩, step419335⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305998 : Forces 13 101 13 [1,8,10,0,3,0,4,12,0,6,5,2] [] Required := by
  refine advance 9 12 ?_ step378805
  decide +kernel

theorem step305999 : Forces 13 101 13 [1,8,10,0,3,0,4,0,12,6,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step213304 : Forces 13 101 12 [1,8,10,0,3,0,4,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step305995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305996⟩, True.intro⟩, step305997⟩, True.intro⟩, step305998⟩, step305999⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136522 : Forces 13 101 11 [1,8,10,0,3,0,4,0,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step213304
  decide +kernel

theorem step136523 : Forces 13 101 11 [1,8,0,10,3,0,4,0,0,6,5,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step136524 : Forces 13 101 11 [1,8,0,0,3,10,4,0,0,6,5,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step306000 : Forces 13 101 13 [1,8,0,0,3,0,4,10,0,6,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step438968 : Forces 13 101 16 [1,8,12,0,3,0,4,10,0,6,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step446918 : Forces 13 101 17 [1,8,12,15,3,0,4,10,0,6,5,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step446919 : Forces 13 101 17 [1,8,12,15,3,16,4,10,0,6,5,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step446920 : Forces 13 101 17 [1,8,12,15,3,0,4,10,16,6,5,2] [] Required := by
  refine collision 2 4 8 11 27 ?_
  decide +kernel

theorem step438969 : Forces 13 101 16 [1,8,12,15,3,0,4,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step446918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446919⟩, True.intro⟩, True.intro⟩, step446920⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438970 : Forces 13 101 16 [1,8,12,0,3,15,4,10,0,6,5,2] [] Required := by
  refine priced 2 [(1,p 0xa4a42908)] ?_
  decide +kernel

theorem step438971 : Forces 13 101 16 [1,8,12,0,3,0,4,10,15,6,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step419336 : Forces 13 101 15 [1,8,12,0,3,0,4,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step438968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438969⟩, True.intro⟩, step438970⟩, True.intro⟩, True.intro⟩, step438971⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378806 : Forces 13 101 14 [1,8,12,0,3,0,4,10,0,6,5,2] [] Required := by
  refine advance 6 8 ?_ step419336
  decide +kernel

theorem step306001 : Forces 13 101 13 [1,8,12,0,3,0,4,10,0,6,5,2] [] Required := by
  refine advance 9 12 ?_ step378806
  decide +kernel

theorem step306002 : Forces 13 101 13 [1,8,0,12,3,0,4,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x12948631818c6)] ?_
  decide +kernel

theorem step306003 : Forces 13 101 13 [1,8,0,0,3,12,4,10,0,6,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x1494891c318818c2),(3334,p 0x94a42108),(3333,p 0x2108)] ?_
  decide +kernel

theorem step306004 : Forces 13 101 13 [1,8,0,0,3,0,4,10,12,6,5,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step213305 : Forces 13 101 12 [1,8,0,0,3,0,4,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step306000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306001⟩, step306002⟩, True.intro⟩, step306003⟩, True.intro⟩, True.intro⟩, step306004⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136525 : Forces 13 101 11 [1,8,0,0,3,0,4,10,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step213305
  decide +kernel

theorem step136526 : Forces 13 101 11 [1,8,0,0,3,0,4,0,10,6,5,2] [] Required := by
  refine priced 10002 [(417,p 0x64c41c890628f2c518828c2),(1250,p 0x4c841c78e628b24318818c2),(416,p 0x4c841c78e628b1c318818c2),(1250,p 0x2108)] ?_
  decide +kernel

theorem step76412 : Forces 13 101 10 [1,8,0,0,3,0,4,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step136521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136522⟩, step136523⟩, True.intro⟩, step136524⟩, True.intro⟩, step136525⟩, step136526⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36026 : Forces 13 101 9 [1,8,0,0,3,0,4,0,0,6,5,2] [] Required := by
  refine advance 0 2 ?_ step76412
  decide +kernel

theorem step76413 : Forces 13 101 10 [1,0,8,0,3,0,4,0,0,6,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step306005 : Forces 13 101 13 [1,9,8,0,3,0,4,0,0,6,5,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step306006 : Forces 13 101 13 [1,9,8,12,3,0,4,0,0,6,5,2] [] Required := by
  refine priced 4 [(1,p 0x55121071e398a),(2,p 0x264210)] ?_
  decide +kernel

theorem step306007 : Forces 13 101 13 [1,9,8,0,3,12,4,0,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x6532107162906),(1,p 0x134c841c2908),(1,p 0x1344841c2908)] ?_
  decide +kernel

theorem step419337 : Forces 13 101 15 [1,9,8,0,3,0,4,12,0,6,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step419338 : Forces 13 101 15 [1,9,8,14,3,0,4,12,0,6,5,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step419339 : Forces 13 101 15 [1,9,8,0,3,14,4,12,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step419340 : Forces 13 101 15 [1,9,8,0,3,0,4,12,14,6,5,2] [] Required := by
  refine priced 4 [(1,p 0xf1cc5162906)] ?_
  decide +kernel

theorem step378807 : Forces 13 101 14 [1,9,8,0,3,0,4,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step419337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419338⟩, True.intro⟩, step419339⟩, True.intro⟩, True.intro⟩, step419340⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306008 : Forces 13 101 13 [1,9,8,0,3,0,4,12,0,6,5,2] [] Required := by
  refine advance 9 12 ?_ step378807
  decide +kernel

theorem step306009 : Forces 13 101 13 [1,9,8,0,3,0,4,0,12,6,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step213306 : Forces 13 101 12 [1,9,8,0,3,0,4,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step306005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306006⟩, True.intro⟩, step306007⟩, True.intro⟩, step306008⟩, step306009⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136527 : Forces 13 101 11 [1,9,8,0,3,0,4,0,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step213306
  decide +kernel

theorem step76414 : Forces 13 101 10 [1,9,8,0,3,0,4,0,0,6,5,2] [] Required := by
  refine advance 0 2 ?_ step136527
  decide +kernel

theorem step76415 : Forces 13 101 10 [1,0,8,9,3,0,4,0,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0xcb2620e44831439881cc3162882),(2,p 0x2a890838f18c50e1882)] ?_
  decide +kernel

theorem step76416 : Forces 13 101 10 [1,0,8,0,3,9,4,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step76417 : Forces 13 101 10 [1,0,8,0,3,0,4,9,0,6,5,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step76418 : Forces 13 101 10 [1,0,8,0,3,0,4,0,9,6,5,2] [] Required := by
  refine priced 4 [(1,p 0x4c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step36027 : Forces 13 101 9 [1,0,8,0,3,0,4,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step76413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76414⟩, True.intro⟩, step76415⟩, True.intro⟩, step76416⟩, True.intro⟩, step76417⟩, step76418⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36028 : Forces 13 101 9 [1,0,0,8,3,0,4,0,0,6,5,2] [] Required := by
  refine collision 3 5 9 11 11 ?_
  decide +kernel

theorem step36029 : Forces 13 101 9 [1,0,0,0,3,8,4,0,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step76419 : Forces 13 101 10 [1,0,0,0,3,0,4,8,0,6,5,2] [9] Required := by
  refine priced 18 [(1,p 0x19312812939320c51e5962882),(1,p 0x1925281293911cc51a4922082),(1,p 0x992940f18c51638e1882)] ?_
  decide +kernel

theorem step76420 : Forces 13 101 10 [1,9,0,0,3,0,4,8,0,6,5,2] [] Required := by
  refine priced 9999 [(714,p 0xc98940c49c890628f2c518828c2),(1429,p 0x12948f18c51618c6),(2143,p 0x18c6)] ?_
  decide +kernel

theorem step136528 : Forces 13 101 11 [1,0,9,0,3,0,4,8,0,6,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step136529 : Forces 13 101 11 [1,10,9,0,3,0,4,8,0,6,5,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step136530 : Forces 13 101 11 [1,0,9,10,3,0,4,8,0,6,5,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step136531 : Forces 13 101 11 [1,0,9,0,3,10,4,8,0,6,5,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step136532 : Forces 13 101 11 [1,0,9,0,3,0,4,8,10,6,5,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step76421 : Forces 13 101 10 [1,0,9,0,3,0,4,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step136528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136529⟩, True.intro⟩, step136530⟩, True.intro⟩, step136531⟩, True.intro⟩, True.intro⟩, step136532⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76422 : Forces 13 101 10 [1,0,0,9,3,0,4,8,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step76423 : Forces 13 101 10 [1,0,0,0,3,9,4,8,0,6,5,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step76424 : Forces 13 101 10 [1,0,0,0,3,0,4,8,9,6,5,2] [] Required := by
  refine priced 18 [(1,p 0x1320c51e5962882),(1,p 0x111cc51a4922082),(1,p 0xf18c51638e1882)] ?_
  decide +kernel

theorem step36030 : Forces 13 101 9 [1,0,0,0,3,0,4,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step76419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76420⟩, step76421⟩, step76422⟩, True.intro⟩, step76423⟩, True.intro⟩, True.intro⟩, step76424⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36031 : Forces 13 101 9 [1,0,0,0,3,0,4,0,8,6,5,2] [] Required := by
  refine priced 10000 [(192,p 0xc98839320c51e5962882),(770,p 0xa92838f1cc51e58e1882),(256,p 0x990838f18c51658e1882),(961,p 0x990838f18c51638e1882),(257,p 0x1638a1082)] ?_
  decide +kernel

theorem step16117 : Forces 13 101 8 [1,0,0,0,3,0,4,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step36025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36026⟩, step36027⟩, step36028⟩, True.intro⟩, step36029⟩, True.intro⟩, step36030⟩, step36031⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7407 : Forces 13 101 7 [1,0,0,0,3,0,4,0,0,6,5,2] [] Required := by
  refine advance 10 12 ?_ step16117
  decide +kernel

theorem step2943 : Forces 13 101 6 [1,0,0,0,3,0,0,4,0,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32cb262504d320c51e5962882),(1,p 0x32cb24a504d11cc51a4922082),(1,p 0x32ca64a5044f18c51638e1882)] ?_
  decide +kernel

theorem step16118 : Forces 13 101 8 [1,5,0,0,3,0,0,4,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19659312826990628f2c518828c2),(1,p 0x1965925282688e628d24418820c2),(1,p 0x1965325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step36032 : Forces 13 101 9 [1,5,7,0,3,0,0,4,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c9894134c831478a41852082902),(1,p 0xcb2c92941344731468841842082102),(1,p 0xcb299294113c63142908)] ?_
  decide +kernel

theorem step36033 : Forces 13 101 9 [1,5,7,8,3,0,0,4,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2c9894134c83143988),(1,p 0xcb2c9294134473143188),(1,p 0x6594c94a089e318a)] ?_
  decide +kernel

theorem step36034 : Forces 13 101 9 [1,5,7,0,3,8,0,4,0,0,0,2] [] Required := by
  refine priced 9998 [(714,p 0x65964c4a0a92730939488c41862083102),(1429,p 0x195494a439ce),(714,p 0x325294)] ?_
  decide +kernel

theorem step36035 : Forces 13 101 9 [1,5,7,0,3,0,8,4,0,0,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step36036 : Forces 13 101 9 [1,5,7,0,3,0,0,4,8,0,0,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step76425 : Forces 13 101 10 [1,5,7,0,3,0,0,4,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step76426 : Forces 13 101 10 [1,5,7,9,3,0,0,4,0,8,0,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step76427 : Forces 13 101 10 [1,5,7,0,3,9,0,4,0,8,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step76428 : Forces 13 101 10 [1,5,7,0,3,0,9,4,0,8,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step76429 : Forces 13 101 10 [1,5,7,0,3,0,0,4,9,8,0,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step136533 : Forces 13 101 11 [1,5,7,0,3,0,0,4,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831478a41852082902),(1,p 0xc92941344731468841842082102),(1,p 0x99294113c63142908)] ?_
  decide +kernel

theorem step136534 : Forces 13 101 11 [1,5,7,10,3,0,0,4,0,8,9,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step136535 : Forces 13 101 11 [1,5,7,0,3,10,0,4,0,8,9,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step438972 : Forces 13 101 16 [1,5,7,0,3,0,10,4,0,8,9,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step438973 : Forces 13 101 16 [1,5,7,15,3,0,10,4,0,8,9,2] [] Required := by
  refine priced 2 [(1,p 0x1325281a318a)] ?_
  decide +kernel

theorem step446921 : Forces 13 101 17 [1,5,7,0,3,15,10,4,0,8,9,2] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step446922 : Forces 13 101 17 [1,5,7,16,3,15,10,4,0,8,9,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step446923 : Forces 13 101 17 [1,5,7,0,3,15,10,4,16,8,9,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step438974 : Forces 13 101 16 [1,5,7,0,3,15,10,4,0,8,9,2] [] Required := by
  refine splitGap ?_ step446921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446922⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446923⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438975 : Forces 13 101 16 [1,5,7,0,3,0,10,4,15,8,9,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step419341 : Forces 13 101 15 [1,5,7,0,3,0,10,4,0,8,9,2] [] Required := by
  refine splitGap ?_ step438972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438973⟩, True.intro⟩, step438974⟩, True.intro⟩, True.intro⟩, step438975⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378808 : Forces 13 101 14 [1,5,7,0,3,0,10,4,0,8,9,2] [] Required := by
  refine advance 6 8 ?_ step419341
  decide +kernel

theorem step306010 : Forces 13 101 13 [1,5,7,0,3,0,10,4,0,8,9,2] [] Required := by
  refine advance 0 3 ?_ step378808
  decide +kernel

theorem step213307 : Forces 13 101 12 [1,5,7,0,3,0,10,4,0,8,9,2] [] Required := by
  refine advance 1 3 ?_ step306010
  decide +kernel

theorem step136536 : Forces 13 101 11 [1,5,7,0,3,0,10,4,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step213307
  decide +kernel

theorem step136537 : Forces 13 101 11 [1,5,7,0,3,0,0,4,10,8,9,2] [] Required := by
  refine priced 8 [(2,p 0x44d18c5162106),(2,p 0x113463142108)] ?_
  decide +kernel

theorem step76430 : Forces 13 101 10 [1,5,7,0,3,0,0,4,0,8,9,2] [] Required := by
  refine splitGap ?_ step136533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136534⟩, True.intro⟩, step136535⟩, step136536⟩, True.intro⟩, step136537⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36037 : Forces 13 101 9 [1,5,7,0,3,0,0,4,0,8,0,2] [] Required := by
  refine splitGap ?_ step76425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76426⟩, True.intro⟩, step76427⟩, step76428⟩, True.intro⟩, step76429⟩, True.intro⟩, step76430⟩, True.intro⟩
  decide +kernel

theorem step76431 : Forces 13 101 10 [1,5,7,0,3,0,0,4,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step76432 : Forces 13 101 10 [1,5,7,9,3,0,0,4,0,0,8,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step76433 : Forces 13 101 10 [1,5,7,0,3,9,0,4,0,0,8,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step76434 : Forces 13 101 10 [1,5,7,0,3,0,9,4,0,0,8,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step76435 : Forces 13 101 10 [1,5,7,0,3,0,0,4,9,0,8,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step76436 : Forces 13 101 10 [1,5,7,0,3,0,0,4,0,9,8,2] [] Required := by
  refine priced 2 [(1,p 0x99294113463142908)] ?_
  decide +kernel

theorem step36038 : Forces 13 101 9 [1,5,7,0,3,0,0,4,0,0,8,2] [] Required := by
  refine splitGap ?_ step76431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76432⟩, True.intro⟩, step76433⟩, step76434⟩, True.intro⟩, step76435⟩, step76436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16119 : Forces 13 101 8 [1,5,7,0,3,0,0,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step36032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36033⟩, True.intro⟩, step36034⟩, step36035⟩, True.intro⟩, step36036⟩, step36037⟩, step36038⟩, True.intro⟩
  decide +kernel

theorem step16120 : Forces 13 101 8 [1,5,0,7,3,0,0,4,0,0,0,2] [] Required := by
  refine priced 10000 [(333,p 0xcb2c989415448314418834618830c2),(667,p 0xcb2c98941544831441882c518828c2)] ?_
  decide +kernel

theorem step36039 : Forces 13 101 9 [1,5,0,0,3,7,0,4,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f2c518828c2),(1,p 0xcb2c92941320e60e728d24418820c2),(1,p 0x6594c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step36040 : Forces 13 101 9 [1,5,8,0,3,7,0,4,0,0,0,2] [] Required := by
  refine priced 9998 [(714,p 0x65964c4a0a92730939488c41862083102),(1429,p 0x195494a439ce),(1428,p 0x2e5294)] ?_
  decide +kernel

theorem step36041 : Forces 13 101 9 [1,5,0,8,3,7,0,4,0,0,0,2] [] Required := by
  refine priced 10002 [(25,p 0x65964c4a0b94730a39449c83c718838c2),(761,p 0x65964c4a0992730839441c834618830c2),(492,p 0x1964a4a478e730739418c6),(147,p 0xcaa4a523c739839ca),(713,p 0xcaa4a52)] ?_
  decide +kernel

theorem step36042 : Forces 13 101 9 [1,5,0,0,3,7,8,4,0,0,0,2] [] Required := by
  refine priced 9999 [(476,p 0x65964c4a0524e29261492913c718838c2),(476,p 0xcb2a92940b1c318818c2),(477,p 0x32c92948b1c318818c2),(952,p 0xcaa4a52)] ?_
  decide +kernel

theorem step36043 : Forces 13 101 9 [1,5,0,0,3,7,0,4,8,0,0,2] [] Required := by
  refine priced 11 [(1,p 0x659314918a41524e612728f34518828c2),(1,p 0x64a52818c6),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step76437 : Forces 13 101 10 [1,5,0,0,3,7,0,4,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step213308 : Forces 13 101 12 [1,5,9,0,3,7,0,4,0,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step213309 : Forces 13 101 12 [1,5,9,11,3,7,0,4,0,8,0,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step213310 : Forces 13 101 12 [1,5,9,0,3,7,11,4,0,8,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step213311 : Forces 13 101 12 [1,5,9,0,3,7,0,4,11,8,0,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step306011 : Forces 13 101 13 [1,5,9,0,3,7,0,4,0,8,11,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step306012 : Forces 13 101 13 [1,5,9,12,3,7,0,4,0,8,11,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step306013 : Forces 13 101 13 [1,5,9,0,3,7,12,4,0,8,11,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step306014 : Forces 13 101 13 [1,5,9,0,3,7,0,4,12,8,11,2] [] Required := by
  refine priced 10 [(1,p 0xa92730839468c41852082902),(1,p 0x39ce)] ?_
  decide +kernel

theorem step213312 : Forces 13 101 12 [1,5,9,0,3,7,0,4,0,8,11,2] [] Required := by
  refine splitGap ?_ step306011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306012⟩, True.intro⟩, True.intro⟩, step306013⟩, True.intro⟩, step306014⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136538 : Forces 13 101 11 [1,5,9,0,3,7,0,4,0,8,0,2] [] Required := by
  refine splitGap ?_ step213308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213309⟩, True.intro⟩, True.intro⟩, step213310⟩, True.intro⟩, step213311⟩, True.intro⟩, step213312⟩, True.intro⟩
  decide +kernel

theorem step76438 : Forces 13 101 10 [1,5,9,0,3,7,0,4,0,8,0,2] [] Required := by
  refine advance 4 6 ?_ step136538
  decide +kernel

theorem step76439 : Forces 13 101 10 [1,5,0,9,3,7,0,4,0,8,0,2] [] Required := by
  refine priced 10000 [(556,p 0x3262d464c4a0a94730939441c83c618830c2),(277,p 0x3262d464a4a0990730839439c834518828c2)] ?_
  decide +kernel

theorem step76440 : Forces 13 101 10 [1,5,0,0,3,7,9,4,0,8,0,2] [] Required := by
  refine priced 9999 [(147,p 0x3262d464c4a05a4e29261492913c718838c2),(147,p 0x3262d464c4a05a4e29261492913c618830c2),(147,p 0x3262d464c4a0524e29261492913c618830c2),(441,p 0x64c5a8a92940d1c318818c2),(442,p 0x64c5a8a92940b1c318818c2),(441,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step76441 : Forces 13 101 10 [1,5,0,0,3,7,0,4,9,8,0,2] [] Required := by
  refine priced 10 [(1,p 0x3262d4316918b41524e612728d34518828c2),(2,p 0x5ad6)] ?_
  decide +kernel

theorem step306015 : Forces 13 101 13 [1,5,0,0,3,7,0,4,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step306016 : Forces 13 101 13 [1,5,12,0,3,7,0,4,0,8,9,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step306017 : Forces 13 101 13 [1,5,0,12,3,7,0,4,0,8,9,2] [] Required := by
  refine priced 9997 [(139,p 0x64c4a0c94730a39449c834618830c2),(694,p 0x64c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step306018 : Forces 13 101 13 [1,5,0,0,3,7,12,4,0,8,9,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step378809 : Forces 13 101 14 [1,5,0,0,3,7,0,4,12,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step378810 : Forces 13 101 14 [1,5,13,0,3,7,0,4,12,8,9,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step378811 : Forces 13 101 14 [1,5,0,13,3,7,0,4,12,8,9,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step378812 : Forces 13 101 14 [1,5,0,0,3,7,13,4,12,8,9,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step306019 : Forces 13 101 13 [1,5,0,0,3,7,0,4,12,8,9,2] [] Required := by
  refine splitGap ?_ step378809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378810⟩, step378811⟩, True.intro⟩, True.intro⟩, step378812⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213313 : Forces 13 101 12 [1,5,0,0,3,7,0,4,0,8,9,2] [] Required := by
  refine splitGap ?_ step306015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306016⟩, step306017⟩, True.intro⟩, True.intro⟩, step306018⟩, True.intro⟩, step306019⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136539 : Forces 13 101 11 [1,5,0,0,3,7,0,4,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step213313
  decide +kernel

theorem step76442 : Forces 13 101 10 [1,5,0,0,3,7,0,4,0,8,9,2] [] Required := by
  refine advance 4 6 ?_ step136539
  decide +kernel

theorem step36044 : Forces 13 101 9 [1,5,0,0,3,7,0,4,0,8,0,2] [] Required := by
  refine splitGap ?_ step76437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76438⟩, step76439⟩, True.intro⟩, True.intro⟩, step76440⟩, True.intro⟩, step76441⟩, True.intro⟩, step76442⟩, True.intro⟩
  decide +kernel

theorem step36045 : Forces 13 101 9 [1,5,0,0,3,7,0,4,0,0,8,2] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step16121 : Forces 13 101 8 [1,5,0,0,3,7,0,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step36039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36040⟩, step36041⟩, True.intro⟩, True.intro⟩, step36042⟩, True.intro⟩, step36043⟩, step36044⟩, step36045⟩, True.intro⟩
  decide +kernel

end Pure13L101
