import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step35889 : Forces 13 101 9 [1,5,0,0,3,0,4,0,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step76180 : Forces 13 101 10 [1,5,8,0,3,0,4,0,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step76181 : Forces 13 101 10 [1,5,8,9,3,0,4,0,7,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step76182 : Forces 13 101 10 [1,5,8,0,3,9,4,0,7,0,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step76183 : Forces 13 101 10 [1,5,8,0,3,0,4,9,7,0,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step136261 : Forces 13 101 11 [1,5,8,0,3,0,4,0,7,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step136262 : Forces 13 101 11 [1,5,8,10,3,0,4,0,7,9,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step136263 : Forces 13 101 11 [1,5,8,0,3,10,4,0,7,9,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step136264 : Forces 13 101 11 [1,5,8,0,3,0,4,10,7,9,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step213042 : Forces 13 101 12 [1,5,8,0,3,0,4,0,7,9,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step213043 : Forces 13 101 12 [1,5,8,11,3,0,4,0,7,9,10,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step213044 : Forces 13 101 12 [1,5,8,0,3,11,4,0,7,9,10,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step213045 : Forces 13 101 12 [1,5,8,0,3,0,4,11,7,9,10,2] [] Required := by
  refine priced 4 [(1,p 0xf1cc5162906)] ?_
  decide +kernel

theorem step136265 : Forces 13 101 11 [1,5,8,0,3,0,4,0,7,9,10,2] [] Required := by
  refine splitGap ?_ step213042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213043⟩, True.intro⟩, step213044⟩, True.intro⟩, step213045⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76184 : Forces 13 101 10 [1,5,8,0,3,0,4,0,7,9,0,2] [] Required := by
  refine splitGap ?_ step136261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136262⟩, True.intro⟩, step136263⟩, True.intro⟩, step136264⟩, True.intro⟩, True.intro⟩, step136265⟩, True.intro⟩
  decide +kernel

theorem step136266 : Forces 13 101 11 [1,5,8,0,3,0,4,0,7,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step136267 : Forces 13 101 11 [1,5,8,10,3,0,4,0,7,0,9,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step136268 : Forces 13 101 11 [1,5,8,0,3,10,4,0,7,0,9,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step136269 : Forces 13 101 11 [1,5,8,0,3,0,4,10,7,0,9,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step305808 : Forces 13 101 13 [1,5,8,0,3,0,4,0,7,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step305809 : Forces 13 101 13 [1,5,8,12,3,0,4,0,7,10,9,2] [] Required := by
  refine collision 1 5 8 12 28 ?_
  decide +kernel

theorem step305810 : Forces 13 101 13 [1,5,8,0,3,12,4,0,7,10,9,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step305811 : Forces 13 101 13 [1,5,8,0,3,0,4,12,7,10,9,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step213046 : Forces 13 101 12 [1,5,8,0,3,0,4,0,7,10,9,2] [] Required := by
  refine splitGap ?_ step305808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305809⟩, True.intro⟩, step305810⟩, True.intro⟩, step305811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136270 : Forces 13 101 11 [1,5,8,0,3,0,4,0,7,10,9,2] [] Required := by
  refine advance 10 12 ?_ step213046
  decide +kernel

theorem step76185 : Forces 13 101 10 [1,5,8,0,3,0,4,0,7,0,9,2] [] Required := by
  refine splitGap ?_ step136266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136267⟩, True.intro⟩, step136268⟩, True.intro⟩, step136269⟩, True.intro⟩, step136270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35890 : Forces 13 101 9 [1,5,8,0,3,0,4,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step76180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76181⟩, True.intro⟩, step76182⟩, True.intro⟩, step76183⟩, True.intro⟩, step76184⟩, step76185⟩, True.intro⟩
  decide +kernel

theorem step35891 : Forces 13 101 9 [1,5,0,8,3,0,4,0,7,0,0,2] [] Required := by
  refine priced 9999 [(833,p 0x65931492e520e4c831439882c518828c2),(278,p 0x65931492a4a0e44731439882c518828c2),(556,p 0x64a528318c)] ?_
  decide +kernel

theorem step35892 : Forces 13 101 9 [1,5,0,0,3,8,4,0,7,0,0,2] [] Required := by
  refine priced 9999 [(476,p 0x659314932620e29061482913c718838c2),(476,p 0x1964a524990838b1c318818c2),(477,p 0x657294910840b1c318818c2),(1904,p 0x5ad6)] ?_
  decide +kernel

theorem step35893 : Forces 13 101 9 [1,5,0,0,3,0,4,8,7,0,0,2] [] Required := by
  refine priced 9997 [(476,p 0x659314918a40b51c992628f34518828c2),(476,p 0x659314918a40a51c992628f2c518828c2),(953,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step76186 : Forces 13 101 10 [1,5,0,0,3,0,4,0,7,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step76187 : Forces 13 101 10 [1,5,9,0,3,0,4,0,7,8,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step76188 : Forces 13 101 10 [1,5,0,9,3,0,4,0,7,8,0,2] [] Required := by
  refine priced 9999 [(270,p 0x3262d4316932520e4c9314418834518828c2),(811,p 0x3262d431692a520e44831439882c518828c2),(270,p 0xc5ac318c)] ?_
  decide +kernel

theorem step76189 : Forces 13 101 10 [1,5,0,0,3,9,4,0,7,8,0,2] [] Required := by
  refine priced 10005 [(417,p 0x3262d4316932620e29061482913c718838c2),(416,p 0xc98b50c5a4990838d1c318818c2),(417,p 0x64c5a8990838b1c318818c2),(417,p 0x19316a10840b1c318818c2)] ?_
  decide +kernel

theorem step76190 : Forces 13 101 10 [1,5,0,0,3,0,4,9,7,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step136271 : Forces 13 101 11 [1,5,0,0,3,0,4,0,7,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step136272 : Forces 13 101 11 [1,5,10,0,3,0,4,0,7,8,9,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step305812 : Forces 13 101 13 [1,5,0,10,3,0,4,0,7,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step305813 : Forces 13 101 13 [1,5,12,10,3,0,4,0,7,8,9,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step305814 : Forces 13 101 13 [1,5,0,10,3,12,4,0,7,8,9,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step305815 : Forces 13 101 13 [1,5,0,10,3,0,4,12,7,8,9,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step213047 : Forces 13 101 12 [1,5,0,10,3,0,4,0,7,8,9,2] [] Required := by
  refine splitGap ?_ step305812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305813⟩, True.intro⟩, True.intro⟩, step305814⟩, True.intro⟩, step305815⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136273 : Forces 13 101 11 [1,5,0,10,3,0,4,0,7,8,9,2] [] Required := by
  refine advance 10 12 ?_ step213047
  decide +kernel

theorem step136274 : Forces 13 101 11 [1,5,0,0,3,10,4,0,7,8,9,2] [] Required := by
  refine collision 4 7 9 11 17 ?_
  decide +kernel

theorem step136275 : Forces 13 101 11 [1,5,0,0,3,0,4,10,7,8,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step76191 : Forces 13 101 10 [1,5,0,0,3,0,4,0,7,8,9,2] [] Required := by
  refine splitGap ?_ step136271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136272⟩, step136273⟩, True.intro⟩, step136274⟩, True.intro⟩, step136275⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35894 : Forces 13 101 9 [1,5,0,0,3,0,4,0,7,8,0,2] [] Required := by
  refine splitGap ?_ step76186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76187⟩, step76188⟩, True.intro⟩, step76189⟩, True.intro⟩, step76190⟩, True.intro⟩, True.intro⟩, step76191⟩, True.intro⟩
  decide +kernel

theorem step76192 : Forces 13 101 10 [1,5,0,0,3,0,4,0,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step213048 : Forces 13 101 12 [1,5,9,0,3,0,4,0,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step213049 : Forces 13 101 12 [1,5,9,11,3,0,4,0,7,0,8,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step213050 : Forces 13 101 12 [1,5,9,0,3,11,4,0,7,0,8,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step213051 : Forces 13 101 12 [1,5,9,0,3,0,4,11,7,0,8,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step305816 : Forces 13 101 13 [1,5,9,0,3,0,4,0,7,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step305817 : Forces 13 101 13 [1,5,9,12,3,0,4,0,7,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step305818 : Forces 13 101 13 [1,5,9,0,3,12,4,0,7,11,8,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step305819 : Forces 13 101 13 [1,5,9,0,3,0,4,12,7,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step213052 : Forces 13 101 12 [1,5,9,0,3,0,4,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step305816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305817⟩, True.intro⟩, step305818⟩, True.intro⟩, step305819⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136276 : Forces 13 101 11 [1,5,9,0,3,0,4,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step213048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213049⟩, True.intro⟩, step213050⟩, True.intro⟩, step213051⟩, True.intro⟩, step213052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76193 : Forces 13 101 10 [1,5,9,0,3,0,4,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step136276
  decide +kernel

theorem step213053 : Forces 13 101 12 [1,5,0,9,3,0,4,0,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step213054 : Forces 13 101 12 [1,5,11,9,3,0,4,0,7,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step213055 : Forces 13 101 12 [1,5,0,9,3,11,4,0,7,0,8,2] [] Required := by
  refine priced 9 [(1,p 0x64c524a948389418420a2c518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step213056 : Forces 13 101 12 [1,5,0,9,3,0,4,11,7,0,8,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c831439882c518828c2),(555,p 0xc98a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step378664 : Forces 13 101 14 [1,5,0,9,3,0,4,0,7,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step378665 : Forces 13 101 14 [1,5,13,9,3,0,4,0,7,11,8,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step419250 : Forces 13 101 15 [1,5,0,9,3,13,4,0,7,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step419251 : Forces 13 101 15 [1,5,14,9,3,13,4,0,7,11,8,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step419252 : Forces 13 101 15 [1,5,0,9,3,13,4,14,7,11,8,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step378666 : Forces 13 101 14 [1,5,0,9,3,13,4,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step419250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419251⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419252⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378667 : Forces 13 101 14 [1,5,0,9,3,0,4,13,7,11,8,2] [] Required := by
  refine priced 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step305820 : Forces 13 101 13 [1,5,0,9,3,0,4,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step378664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378665⟩, True.intro⟩, True.intro⟩, step378666⟩, True.intro⟩, step378667⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213057 : Forces 13 101 12 [1,5,0,9,3,0,4,0,7,11,8,2] [] Required := by
  refine advance 3 5 ?_ step305820
  decide +kernel

theorem step136277 : Forces 13 101 11 [1,5,0,9,3,0,4,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step213053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213054⟩, True.intro⟩, True.intro⟩, step213055⟩, True.intro⟩, step213056⟩, True.intro⟩, step213057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76194 : Forces 13 101 10 [1,5,0,9,3,0,4,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step136277
  decide +kernel

theorem step213058 : Forces 13 101 12 [1,5,0,0,3,9,4,0,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step213059 : Forces 13 101 12 [1,5,11,0,3,9,4,0,7,0,8,2] [] Required := by
  refine collision 1 3 4 7 16 ?_
  decide +kernel

theorem step213060 : Forces 13 101 12 [1,5,0,11,3,9,4,0,7,0,8,2] [] Required := by
  refine priced 9 [(1,p 0x64c524a948389418420a2c518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step213061 : Forces 13 101 12 [1,5,0,0,3,9,4,11,7,0,8,2] [] Required := by
  refine priced 4999 [(185,p 0x64c5246290294714a3113c618830c2),(741,p 0xc94a48d1c318818c2)] ?_
  decide +kernel

theorem step419253 : Forces 13 101 15 [1,5,0,0,3,9,4,0,7,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step419254 : Forces 13 101 15 [1,5,14,0,3,9,4,0,7,11,8,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step419255 : Forces 13 101 15 [1,5,0,14,3,9,4,0,7,11,8,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step419256 : Forces 13 101 15 [1,5,0,0,3,9,4,14,7,11,8,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step378668 : Forces 13 101 14 [1,5,0,0,3,9,4,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step419253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419254⟩, step419255⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419256⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305821 : Forces 13 101 13 [1,5,0,0,3,9,4,0,7,11,8,2] [] Required := by
  refine advance 5 7 ?_ step378668
  decide +kernel

theorem step213062 : Forces 13 101 12 [1,5,0,0,3,9,4,0,7,11,8,2] [] Required := by
  refine advance 4 6 ?_ step305821
  decide +kernel

theorem step136278 : Forces 13 101 11 [1,5,0,0,3,9,4,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step213058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213059⟩, step213060⟩, True.intro⟩, True.intro⟩, True.intro⟩, step213061⟩, True.intro⟩, step213062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76195 : Forces 13 101 10 [1,5,0,0,3,9,4,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step136278
  decide +kernel

theorem step76196 : Forces 13 101 10 [1,5,0,0,3,0,4,9,7,0,8,2] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step213063 : Forces 13 101 12 [1,5,0,0,3,0,4,0,7,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step213064 : Forces 13 101 12 [1,5,11,0,3,0,4,0,7,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step305822 : Forces 13 101 13 [1,5,0,11,3,0,4,0,7,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step305823 : Forces 13 101 13 [1,5,12,11,3,0,4,0,7,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step305824 : Forces 13 101 13 [1,5,0,11,3,12,4,0,7,9,8,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step305825 : Forces 13 101 13 [1,5,0,11,3,0,4,12,7,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step213065 : Forces 13 101 12 [1,5,0,11,3,0,4,0,7,9,8,2] [] Required := by
  refine splitGap ?_ step305822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305823⟩, True.intro⟩, True.intro⟩, step305824⟩, True.intro⟩, step305825⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213066 : Forces 13 101 12 [1,5,0,0,3,11,4,0,7,9,8,2] [] Required := by
  refine priced 3 [(1,p 0x990838d1c318818c2)] ?_
  decide +kernel

theorem step213067 : Forces 13 101 12 [1,5,0,0,3,0,4,11,7,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step136279 : Forces 13 101 11 [1,5,0,0,3,0,4,0,7,9,8,2] [] Required := by
  refine splitGap ?_ step213063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213064⟩, step213065⟩, True.intro⟩, step213066⟩, True.intro⟩, step213067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76197 : Forces 13 101 10 [1,5,0,0,3,0,4,0,7,9,8,2] [] Required := by
  refine advance 10 12 ?_ step136279
  decide +kernel

theorem step35895 : Forces 13 101 9 [1,5,0,0,3,0,4,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step76192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76193⟩, step76194⟩, True.intro⟩, step76195⟩, True.intro⟩, step76196⟩, True.intro⟩, step76197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16023 : Forces 13 101 8 [1,5,0,0,3,0,4,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step35889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35890⟩, step35891⟩, True.intro⟩, step35892⟩, True.intro⟩, step35893⟩, True.intro⟩, step35894⟩, step35895⟩, True.intro⟩
  decide +kernel

theorem step35896 : Forces 13 101 9 [1,5,0,0,3,0,4,0,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step76198 : Forces 13 101 10 [1,5,8,0,3,0,4,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step76199 : Forces 13 101 10 [1,5,8,9,3,0,4,0,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step76200 : Forces 13 101 10 [1,5,8,0,3,9,4,0,0,7,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step76201 : Forces 13 101 10 [1,5,8,0,3,0,4,9,0,7,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step136280 : Forces 13 101 11 [1,5,8,0,3,0,4,0,9,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step136281 : Forces 13 101 11 [1,5,8,10,3,0,4,0,9,7,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step136282 : Forces 13 101 11 [1,5,8,0,3,10,4,0,9,7,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step136283 : Forces 13 101 11 [1,5,8,0,3,0,4,10,9,7,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step213068 : Forces 13 101 12 [1,5,8,0,3,0,4,0,9,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step213069 : Forces 13 101 12 [1,5,8,11,3,0,4,0,9,7,10,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step213070 : Forces 13 101 12 [1,5,8,0,3,11,4,0,9,7,10,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step213071 : Forces 13 101 12 [1,5,8,0,3,0,4,11,9,7,10,2] [] Required := by
  refine priced 4 [(1,p 0xf1cc5162906)] ?_
  decide +kernel

theorem step136284 : Forces 13 101 11 [1,5,8,0,3,0,4,0,9,7,10,2] [] Required := by
  refine splitGap ?_ step213068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213069⟩, True.intro⟩, step213070⟩, True.intro⟩, step213071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76202 : Forces 13 101 10 [1,5,8,0,3,0,4,0,9,7,0,2] [] Required := by
  refine splitGap ?_ step136280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136281⟩, True.intro⟩, step136282⟩, True.intro⟩, step136283⟩, True.intro⟩, True.intro⟩, step136284⟩, True.intro⟩
  decide +kernel

theorem step136285 : Forces 13 101 11 [1,5,8,0,3,0,4,0,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step136286 : Forces 13 101 11 [1,5,8,10,3,0,4,0,0,7,9,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step136287 : Forces 13 101 11 [1,5,8,0,3,10,4,0,0,7,9,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step136288 : Forces 13 101 11 [1,5,8,0,3,0,4,10,0,7,9,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step305826 : Forces 13 101 13 [1,5,8,0,3,0,4,0,10,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step305827 : Forces 13 101 13 [1,5,8,12,3,0,4,0,10,7,9,2] [] Required := by
  refine collision 1 5 8 12 28 ?_
  decide +kernel

theorem step305828 : Forces 13 101 13 [1,5,8,0,3,12,4,0,10,7,9,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step305829 : Forces 13 101 13 [1,5,8,0,3,0,4,12,10,7,9,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step213072 : Forces 13 101 12 [1,5,8,0,3,0,4,0,10,7,9,2] [] Required := by
  refine splitGap ?_ step305826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305827⟩, True.intro⟩, step305828⟩, True.intro⟩, step305829⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136289 : Forces 13 101 11 [1,5,8,0,3,0,4,0,10,7,9,2] [] Required := by
  refine advance 10 12 ?_ step213072
  decide +kernel

theorem step76203 : Forces 13 101 10 [1,5,8,0,3,0,4,0,0,7,9,2] [] Required := by
  refine splitGap ?_ step136285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136286⟩, True.intro⟩, step136287⟩, True.intro⟩, step136288⟩, step136289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35897 : Forces 13 101 9 [1,5,8,0,3,0,4,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step76198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76199⟩, True.intro⟩, step76200⟩, True.intro⟩, step76201⟩, step76202⟩, True.intro⟩, step76203⟩, True.intro⟩
  decide +kernel

theorem step35898 : Forces 13 101 9 [1,5,0,8,3,0,4,0,0,7,0,2] [] Required := by
  refine priced 10001 [(127,p 0x64c5a8cb2620e54a31449883c718838c2),(85,p 0x64c5a8cb2620e4c9314418834518828c2),(805,p 0x64c5a8caa520e44831439882c518828c2),(212,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step35899 : Forces 13 101 9 [1,5,0,0,3,8,4,0,0,7,0,2] [] Required := by
  refine priced 100 [(3,p 0x64c5a8cb2620e29061482913c718838c2),(1,p 0x64c5a8cb2620e29061482913c618830c2),(4,p 0x19316a2e990838d1c318818c2),(2,p 0x19316a2a890838d1c318818c2),(8,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step76204 : Forces 13 101 10 [1,5,0,0,3,0,4,8,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step136290 : Forces 13 101 11 [1,5,9,0,3,0,4,8,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step136291 : Forces 13 101 11 [1,5,9,10,3,0,4,8,0,7,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a324a50252722398a),(1,p 0x19316a2a4a50252722398a)] ?_
  decide +kernel

theorem step136292 : Forces 13 101 11 [1,5,9,0,3,10,4,8,0,7,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step136293 : Forces 13 101 11 [1,5,9,0,3,0,4,8,10,7,0,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98b50c5a462d04c931468a41852082902),(556,p 0x62d6)] ?_
  decide +kernel

theorem step136294 : Forces 13 101 11 [1,5,9,0,3,0,4,8,0,7,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step76205 : Forces 13 101 10 [1,5,9,0,3,0,4,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step136290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136291⟩, True.intro⟩, step136292⟩, True.intro⟩, True.intro⟩, step136293⟩, True.intro⟩, step136294⟩, True.intro⟩
  decide +kernel

theorem step76206 : Forces 13 101 10 [1,5,0,9,3,0,4,8,0,7,0,2] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step76207 : Forces 13 101 10 [1,5,0,0,3,9,4,8,0,7,0,2] [] Required := by
  refine collision 4 6 6 8 12 ?_
  decide +kernel

theorem step76208 : Forces 13 101 10 [1,5,0,0,3,0,4,8,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step136295 : Forces 13 101 11 [1,5,0,0,3,0,4,8,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step136296 : Forces 13 101 11 [1,5,10,0,3,0,4,8,0,7,9,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step136297 : Forces 13 101 11 [1,5,0,10,3,0,4,8,0,7,9,2] [] Required := by
  refine priced 10000 [(185,p 0x64c4a0624e4c831441882c518828c2),(93,p 0x64c4a0524e44831441882c518828c2),(741,p 0x64a4a0524e44831441882c518828c2),(92,p 0x64a4a0524e44731439882c518828c2)] ?_
  decide +kernel

theorem step136298 : Forces 13 101 11 [1,5,0,0,3,10,4,8,0,7,9,2] [] Required := by
  refine priced 9998 [(93,p 0x64c4a0624e312618929544818840c2),(185,p 0x64c4a0624e312618929544718838c2),(92,p 0x64c4a0524e292614929144718838c2),(1297,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step136299 : Forces 13 101 11 [1,5,0,0,3,0,4,8,10,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step76209 : Forces 13 101 10 [1,5,0,0,3,0,4,8,0,7,9,2] [] Required := by
  refine splitGap ?_ step136295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136296⟩, step136297⟩, True.intro⟩, step136298⟩, True.intro⟩, True.intro⟩, step136299⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35900 : Forces 13 101 9 [1,5,0,0,3,0,4,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step76204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76205⟩, step76206⟩, True.intro⟩, step76207⟩, True.intro⟩, True.intro⟩, step76208⟩, True.intro⟩, step76209⟩, True.intro⟩
  decide +kernel

theorem step76210 : Forces 13 101 10 [1,5,0,0,3,0,4,0,8,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step76211 : Forces 13 101 10 [1,5,9,0,3,0,4,0,8,7,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step76212 : Forces 13 101 10 [1,5,0,9,3,0,4,0,8,7,0,2] [] Required := by
  refine priced 9999 [(270,p 0x3262d4316932520e4c9314418834518828c2),(811,p 0x3262d431692a520e44831439882c518828c2),(270,p 0xc5ac318c)] ?_
  decide +kernel

theorem step76213 : Forces 13 101 10 [1,5,0,0,3,9,4,0,8,7,0,2] [] Required := by
  refine priced 10005 [(417,p 0x3262d4316932620e29061482913c718838c2),(416,p 0xc98b50c5a4990838d1c318818c2),(417,p 0x64c5a8990838b1c318818c2),(417,p 0x19316a10840b1c318818c2)] ?_
  decide +kernel

theorem step76214 : Forces 13 101 10 [1,5,0,0,3,0,4,9,8,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step136300 : Forces 13 101 11 [1,5,0,0,3,0,4,0,8,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step136301 : Forces 13 101 11 [1,5,10,0,3,0,4,0,8,7,9,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step305830 : Forces 13 101 13 [1,5,0,10,3,0,4,0,8,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step305831 : Forces 13 101 13 [1,5,12,10,3,0,4,0,8,7,9,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step305832 : Forces 13 101 13 [1,5,0,10,3,12,4,0,8,7,9,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step305833 : Forces 13 101 13 [1,5,0,10,3,0,4,12,8,7,9,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step213073 : Forces 13 101 12 [1,5,0,10,3,0,4,0,8,7,9,2] [] Required := by
  refine splitGap ?_ step305830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305831⟩, True.intro⟩, True.intro⟩, step305832⟩, True.intro⟩, step305833⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136302 : Forces 13 101 11 [1,5,0,10,3,0,4,0,8,7,9,2] [] Required := by
  refine advance 10 12 ?_ step213073
  decide +kernel

theorem step136303 : Forces 13 101 11 [1,5,0,0,3,10,4,0,8,7,9,2] [] Required := by
  refine priced 10000 [(3333,p 0x890838b1c318818c2),(1667,p 0x84202908),(1667,p 0x4210)] ?_
  decide +kernel

theorem step136304 : Forces 13 101 11 [1,5,0,0,3,0,4,10,8,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step76215 : Forces 13 101 10 [1,5,0,0,3,0,4,0,8,7,9,2] [] Required := by
  refine splitGap ?_ step136300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136301⟩, step136302⟩, True.intro⟩, step136303⟩, True.intro⟩, step136304⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35901 : Forces 13 101 9 [1,5,0,0,3,0,4,0,8,7,0,2] [] Required := by
  refine splitGap ?_ step76210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76211⟩, step76212⟩, True.intro⟩, step76213⟩, True.intro⟩, step76214⟩, True.intro⟩, True.intro⟩, step76215⟩, True.intro⟩
  decide +kernel

theorem step76216 : Forces 13 101 10 [1,5,0,0,3,0,4,0,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step76217 : Forces 13 101 10 [1,5,9,0,3,0,4,0,0,7,8,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step213074 : Forces 13 101 12 [1,5,0,9,3,0,4,0,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step213075 : Forces 13 101 12 [1,5,11,9,3,0,4,0,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step213076 : Forces 13 101 12 [1,5,0,9,3,11,4,0,0,7,8,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step213077 : Forces 13 101 12 [1,5,0,9,3,0,4,11,0,7,8,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step378669 : Forces 13 101 14 [1,5,0,9,3,0,4,0,11,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step378670 : Forces 13 101 14 [1,5,13,9,3,0,4,0,11,7,8,2] [] Required := by
  refine collision 0 4 8 12 28 ?_
  decide +kernel

theorem step378671 : Forces 13 101 14 [1,5,0,9,3,13,4,0,11,7,8,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step378672 : Forces 13 101 14 [1,5,0,9,3,0,4,13,11,7,8,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step305834 : Forces 13 101 13 [1,5,0,9,3,0,4,0,11,7,8,2] [] Required := by
  refine splitGap ?_ step378669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378670⟩, True.intro⟩, True.intro⟩, step378671⟩, True.intro⟩, step378672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213078 : Forces 13 101 12 [1,5,0,9,3,0,4,0,11,7,8,2] [] Required := by
  refine advance 3 5 ?_ step305834
  decide +kernel

theorem step136305 : Forces 13 101 11 [1,5,0,9,3,0,4,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step213074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213075⟩, True.intro⟩, True.intro⟩, step213076⟩, True.intro⟩, step213077⟩, step213078⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76218 : Forces 13 101 10 [1,5,0,9,3,0,4,0,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step136305
  decide +kernel

theorem step76219 : Forces 13 101 10 [1,5,0,0,3,9,4,0,0,7,8,2] [] Required := by
  refine priced 4 [(1,p 0x2a890838b1c318818c2),(1,p 0x1521081618c6)] ?_
  decide +kernel

theorem step213079 : Forces 13 101 12 [1,5,0,0,3,0,4,9,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step213080 : Forces 13 101 12 [1,5,11,0,3,0,4,9,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step305835 : Forces 13 101 13 [1,5,0,11,3,0,4,9,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step305836 : Forces 13 101 13 [1,5,12,11,3,0,4,9,0,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step305837 : Forces 13 101 13 [1,5,0,11,3,12,4,9,0,7,8,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step305838 : Forces 13 101 13 [1,5,0,11,3,0,4,9,12,7,8,2] [] Required := by
  refine priced 5000 [(59,p 0x4c931449883c618830c2),(237,p 0x4c8314418834518828c2),(207,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step213081 : Forces 13 101 12 [1,5,0,11,3,0,4,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step305835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305836⟩, True.intro⟩, True.intro⟩, step305837⟩, True.intro⟩, True.intro⟩, step305838⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213082 : Forces 13 101 12 [1,5,0,0,3,11,4,9,0,7,8,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step213083 : Forces 13 101 12 [1,5,0,0,3,0,4,9,11,7,8,2] [] Required := by
  refine priced 10002 [(75,p 0x990628f34518828c2),(373,p 0x990628f2c518828c2),(74,p 0x890628f2c518828c2),(299,p 0x890628d2c518828c2),(75,p 0x890628d2c518818c2),(149,p 0x78e628d1c318818c2),(373,p 0x78e628b1c318818c2),(149,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step136306 : Forces 13 101 11 [1,5,0,0,3,0,4,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step213079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213080⟩, step213081⟩, True.intro⟩, step213082⟩, True.intro⟩, True.intro⟩, step213083⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76220 : Forces 13 101 10 [1,5,0,0,3,0,4,9,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step136306
  decide +kernel

theorem step213084 : Forces 13 101 12 [1,5,0,0,3,0,4,0,9,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step213085 : Forces 13 101 12 [1,5,11,0,3,0,4,0,9,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step305839 : Forces 13 101 13 [1,5,0,11,3,0,4,0,9,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step305840 : Forces 13 101 13 [1,5,12,11,3,0,4,0,9,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step305841 : Forces 13 101 13 [1,5,0,11,3,12,4,0,9,7,8,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step305842 : Forces 13 101 13 [1,5,0,11,3,0,4,12,9,7,8,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step213086 : Forces 13 101 12 [1,5,0,11,3,0,4,0,9,7,8,2] [] Required := by
  refine splitGap ?_ step305839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305840⟩, True.intro⟩, True.intro⟩, step305841⟩, True.intro⟩, step305842⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213087 : Forces 13 101 12 [1,5,0,0,3,11,4,0,9,7,8,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step213088 : Forces 13 101 12 [1,5,0,0,3,0,4,11,9,7,8,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step136307 : Forces 13 101 11 [1,5,0,0,3,0,4,0,9,7,8,2] [] Required := by
  refine splitGap ?_ step213084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213085⟩, step213086⟩, True.intro⟩, step213087⟩, True.intro⟩, step213088⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76221 : Forces 13 101 10 [1,5,0,0,3,0,4,0,9,7,8,2] [] Required := by
  refine advance 10 12 ?_ step136307
  decide +kernel

theorem step35902 : Forces 13 101 9 [1,5,0,0,3,0,4,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step76216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76217⟩, step76218⟩, True.intro⟩, step76219⟩, True.intro⟩, step76220⟩, step76221⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16024 : Forces 13 101 8 [1,5,0,0,3,0,4,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step35896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35897⟩, step35898⟩, True.intro⟩, step35899⟩, True.intro⟩, step35900⟩, step35901⟩, True.intro⟩, step35902⟩, True.intro⟩
  decide +kernel

theorem step35903 : Forces 13 101 9 [1,5,0,0,3,0,4,0,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step136308 : Forces 13 101 11 [1,5,8,0,3,0,4,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step136309 : Forces 13 101 11 [1,5,8,10,3,0,4,0,0,0,7,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step136310 : Forces 13 101 11 [1,5,8,0,3,10,4,0,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step136311 : Forces 13 101 11 [1,5,8,0,3,0,4,10,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step213089 : Forces 13 101 12 [1,5,8,0,3,0,4,0,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step213090 : Forces 13 101 12 [1,5,8,11,3,0,4,0,10,0,7,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step213091 : Forces 13 101 12 [1,5,8,0,3,11,4,0,10,0,7,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step305843 : Forces 13 101 13 [1,5,8,0,3,0,4,11,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step305844 : Forces 13 101 13 [1,5,8,12,3,0,4,11,10,0,7,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step305845 : Forces 13 101 13 [1,5,8,0,3,12,4,11,10,0,7,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step305846 : Forces 13 101 13 [1,5,8,0,3,0,4,11,10,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step213092 : Forces 13 101 12 [1,5,8,0,3,0,4,11,10,0,7,2] [] Required := by
  refine splitGap ?_ step305843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305844⟩, True.intro⟩, step305845⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305847 : Forces 13 101 13 [1,5,8,0,3,0,4,0,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step305848 : Forces 13 101 13 [1,5,8,12,3,0,4,0,10,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step305849 : Forces 13 101 13 [1,5,8,0,3,12,4,0,10,11,7,2] [] Required := by
  refine priced 3 [(1,p 0x132107162106)] ?_
  decide +kernel

theorem step438922 : Forces 13 101 16 [1,5,8,0,3,0,4,12,10,11,7,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step438923 : Forces 13 101 16 [1,5,8,15,3,0,4,12,10,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step438924 : Forces 13 101 16 [1,5,8,0,3,15,4,12,10,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step419257 : Forces 13 101 15 [1,5,8,0,3,0,4,12,10,11,7,2] [] Required := by
  refine splitGap ?_ step438922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438923⟩, True.intro⟩, step438924⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378673 : Forces 13 101 14 [1,5,8,0,3,0,4,12,10,11,7,2] [] Required := by
  refine advance 0 3 ?_ step419257
  decide +kernel

theorem step305850 : Forces 13 101 13 [1,5,8,0,3,0,4,12,10,11,7,2] [] Required := by
  refine advance 1 3 ?_ step378673
  decide +kernel

theorem step213093 : Forces 13 101 12 [1,5,8,0,3,0,4,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step305847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305848⟩, True.intro⟩, step305849⟩, True.intro⟩, step305850⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136312 : Forces 13 101 11 [1,5,8,0,3,0,4,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step213089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213090⟩, True.intro⟩, step213091⟩, True.intro⟩, step213092⟩, True.intro⟩, step213093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213094 : Forces 13 101 12 [1,5,8,0,3,0,4,0,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step213095 : Forces 13 101 12 [1,5,8,11,3,0,4,0,0,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step213096 : Forces 13 101 12 [1,5,8,0,3,11,4,0,0,10,7,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step305851 : Forces 13 101 13 [1,5,8,0,3,0,4,11,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step305852 : Forces 13 101 13 [1,5,8,12,3,0,4,11,0,10,7,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step305853 : Forces 13 101 13 [1,5,8,0,3,12,4,11,0,10,7,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step446899 : Forces 13 101 17 [1,5,8,0,3,0,4,11,12,10,7,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step446900 : Forces 13 101 17 [1,5,8,16,3,0,4,11,12,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step446901 : Forces 13 101 17 [1,5,8,0,3,16,4,11,12,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step438925 : Forces 13 101 16 [1,5,8,0,3,0,4,11,12,10,7,2] [] Required := by
  refine splitGap ?_ step446899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446900⟩, True.intro⟩, step446901⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419258 : Forces 13 101 15 [1,5,8,0,3,0,4,11,12,10,7,2] [] Required := by
  refine advance 6 8 ?_ step438925
  decide +kernel

theorem step378674 : Forces 13 101 14 [1,5,8,0,3,0,4,11,12,10,7,2] [] Required := by
  refine advance 0 3 ?_ step419258
  decide +kernel

theorem step305854 : Forces 13 101 13 [1,5,8,0,3,0,4,11,12,10,7,2] [] Required := by
  refine advance 1 3 ?_ step378674
  decide +kernel

theorem step213097 : Forces 13 101 12 [1,5,8,0,3,0,4,11,0,10,7,2] [] Required := by
  refine splitGap ?_ step305851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305852⟩, True.intro⟩, step305853⟩, True.intro⟩, True.intro⟩, step305854⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305855 : Forces 13 101 13 [1,5,8,0,3,0,4,0,11,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step305856 : Forces 13 101 13 [1,5,8,12,3,0,4,0,11,10,7,2] [] Required := by
  refine collision 1 5 8 11 28 ?_
  decide +kernel

theorem step305857 : Forces 13 101 13 [1,5,8,0,3,12,4,0,11,10,7,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step438926 : Forces 13 101 16 [1,5,8,0,3,0,4,12,11,10,7,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step438927 : Forces 13 101 16 [1,5,8,15,3,0,4,12,11,10,7,2] [] Required := by
  refine collision 1 4 8 11 28 ?_
  decide +kernel

theorem step438928 : Forces 13 101 16 [1,5,8,0,3,15,4,12,11,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step419259 : Forces 13 101 15 [1,5,8,0,3,0,4,12,11,10,7,2] [] Required := by
  refine splitGap ?_ step438926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438927⟩, True.intro⟩, step438928⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378675 : Forces 13 101 14 [1,5,8,0,3,0,4,12,11,10,7,2] [] Required := by
  refine advance 0 3 ?_ step419259
  decide +kernel

theorem step305858 : Forces 13 101 13 [1,5,8,0,3,0,4,12,11,10,7,2] [] Required := by
  refine advance 1 3 ?_ step378675
  decide +kernel

theorem step213098 : Forces 13 101 12 [1,5,8,0,3,0,4,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step305855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305856⟩, True.intro⟩, step305857⟩, True.intro⟩, step305858⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136313 : Forces 13 101 11 [1,5,8,0,3,0,4,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step213094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213095⟩, True.intro⟩, step213096⟩, True.intro⟩, step213097⟩, step213098⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76222 : Forces 13 101 10 [1,5,8,0,3,0,4,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step136308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136309⟩, True.intro⟩, step136310⟩, True.intro⟩, step136311⟩, step136312⟩, step136313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35904 : Forces 13 101 9 [1,5,8,0,3,0,4,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step76222
  decide +kernel

end Pure13L101
