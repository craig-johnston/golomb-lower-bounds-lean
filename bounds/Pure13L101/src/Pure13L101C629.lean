import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30279 : Forces 13 101 9 [1,0,0,0,7,0,5,0,3,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step118262 : Forces 13 101 11 [1,8,0,0,7,0,5,0,3,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step188507 : Forces 13 101 12 [1,8,10,0,7,0,5,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step188508 : Forces 13 101 12 [1,8,10,11,7,0,5,0,3,0,2,4] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step188509 : Forces 13 101 12 [1,8,10,0,7,11,5,0,3,0,2,4] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step188510 : Forces 13 101 12 [1,8,10,0,7,0,5,11,3,0,2,4] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step188511 : Forces 13 101 12 [1,8,10,0,7,0,5,0,3,11,2,4] [] Required := by
  refine priced 9999 [(588,p 0x264a0e3c731468a41852082902),(2353,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step118263 : Forces 13 101 11 [1,8,10,0,7,0,5,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188508⟩, True.intro⟩, step188509⟩, True.intro⟩, step188510⟩, True.intro⟩, step188511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188512 : Forces 13 101 12 [1,8,0,10,7,0,5,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step188513 : Forces 13 101 12 [1,8,11,10,7,0,5,0,3,0,2,4] [] Required := by
  refine priced 17 [(1,p 0x32629264b41c99262873103986),(1,p 0x193149264a0e3c73143188)] ?_
  decide +kernel

theorem step188514 : Forces 13 101 12 [1,8,0,10,7,11,5,0,3,0,2,4] [] Required := by
  refine priced 10000 [(465,p 0x64c524c9683894184a0a34518828c2),(698,p 0x3262924c941c420c2c418820c2),(116,p 0x193149264a0e24318818c2)] ?_
  decide +kernel

theorem step188515 : Forces 13 101 12 [1,8,0,10,7,0,5,11,3,0,2,4] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e4c931441882c518828c2)] ?_
  decide +kernel

theorem step188516 : Forces 13 101 12 [1,8,0,10,7,0,5,0,3,11,2,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step118264 : Forces 13 101 11 [1,8,0,10,7,0,5,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step188513⟩, True.intro⟩, True.intro⟩, step188514⟩, True.intro⟩, step188515⟩, True.intro⟩, step188516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188517 : Forces 13 101 12 [1,8,0,0,7,10,5,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step276172 : Forces 13 101 13 [1,8,11,0,7,10,5,0,3,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step276173 : Forces 13 101 13 [1,8,11,12,7,10,5,0,3,0,2,4] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step276174 : Forces 13 101 13 [1,8,11,0,7,10,5,12,3,0,2,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step276175 : Forces 13 101 13 [1,8,11,0,7,10,5,0,3,12,2,4] [] Required := by
  refine collision 4 6 8 11 17 ?_
  decide +kernel

theorem step188518 : Forces 13 101 12 [1,8,11,0,7,10,5,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step276172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276173⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276174⟩, True.intro⟩, step276175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276176 : Forces 13 101 13 [1,8,0,11,7,10,5,0,3,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step276177 : Forces 13 101 13 [1,8,12,11,7,10,5,0,3,0,2,4] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step276178 : Forces 13 101 13 [1,8,0,11,7,10,5,12,3,0,2,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step276179 : Forces 13 101 13 [1,8,0,11,7,10,5,0,3,12,2,4] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step188519 : Forces 13 101 12 [1,8,0,11,7,10,5,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step276176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276177⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276178⟩, True.intro⟩, step276179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188520 : Forces 13 101 12 [1,8,0,0,7,10,5,11,3,0,2,4] [] Required := by
  refine priced 11 [(1,p 0x326292314816a3912c518828c2)] ?_
  decide +kernel

theorem step188521 : Forces 13 101 12 [1,8,0,0,7,10,5,0,3,11,2,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step118265 : Forces 13 101 11 [1,8,0,0,7,10,5,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step188518⟩, step188519⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188520⟩, True.intro⟩, step188521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118266 : Forces 13 101 11 [1,8,0,0,7,0,5,10,3,0,2,4] [] Required := by
  refine priced 33 [(2,p 0x19314918a40c51c992628f34518828c2),(1,p 0xc98a48c520992628f34518828c2)] ?_
  decide +kernel

theorem step118267 : Forces 13 101 11 [1,8,0,0,7,0,5,0,3,10,2,4] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step64113 : Forces 13 101 10 [1,8,0,0,7,0,5,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step118262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118263⟩, step118264⟩, True.intro⟩, step118265⟩, True.intro⟩, step118266⟩, True.intro⟩, step118267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30280 : Forces 13 101 9 [1,8,0,0,7,0,5,0,3,0,2,4] [] Required := by
  refine advance 0 2 ?_ step64113
  decide +kernel

theorem step64114 : Forces 13 101 10 [1,0,8,0,7,0,5,0,3,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step188522 : Forces 13 101 12 [1,9,8,0,7,0,5,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step188523 : Forces 13 101 12 [1,9,8,11,7,0,5,0,3,0,2,4] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step188524 : Forces 13 101 12 [1,9,8,0,7,11,5,0,3,0,2,4] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step188525 : Forces 13 101 12 [1,9,8,0,7,0,5,11,3,0,2,4] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e4c931488a41852082902)] ?_
  decide +kernel

theorem step188526 : Forces 13 101 12 [1,9,8,0,7,0,5,0,3,11,2,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step118268 : Forces 13 101 11 [1,9,8,0,7,0,5,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188523⟩, True.intro⟩, step188524⟩, True.intro⟩, step188525⟩, True.intro⟩, step188526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64115 : Forces 13 101 10 [1,9,8,0,7,0,5,0,3,0,2,4] [] Required := by
  refine advance 0 2 ?_ step118268
  decide +kernel

theorem step64116 : Forces 13 101 10 [1,0,8,9,7,0,5,0,3,0,2,4] [] Required := by
  refine priced 10000 [(667,p 0xc98a499250726418a1cc4162882),(666,p 0xc98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step64117 : Forces 13 101 10 [1,0,8,0,7,9,5,0,3,0,2,4] [] Required := by
  refine priced 9999 [(345,p 0x193149325a0e250612828f1c83162882),(689,p 0xc98a493250712830d1483122082),(345,p 0x64c524992838b10830e1882)] ?_
  decide +kernel

theorem step64118 : Forces 13 101 10 [1,0,8,0,7,0,5,9,3,0,2,4] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c992628f1c83162882),(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step64119 : Forces 13 101 10 [1,0,8,0,7,0,5,0,3,9,2,4] [] Required := by
  refine priced 18 [(1,p 0x64941c990628f1483162882),(1,p 0x4c941c88e628d1083122082),(1,p 0x1321071e318a14840e1882)] ?_
  decide +kernel

theorem step30281 : Forces 13 101 9 [1,0,8,0,7,0,5,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step64114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64115⟩, True.intro⟩, step64116⟩, True.intro⟩, step64117⟩, True.intro⟩, step64118⟩, True.intro⟩, step64119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30282 : Forces 13 101 9 [1,0,0,8,7,0,5,0,3,0,2,4] [] Required := by
  refine priced 84 [(6,p 0x32629264b41c99062873107962882),(2,p 0x3262924c941c78e62873105922082),(1,p 0x3262924c941c78e628631048e1882)] ?_
  decide +kernel

theorem step30283 : Forces 13 101 9 [1,0,0,0,7,8,5,0,3,0,2,4] [] Required := by
  refine priced 9997 [(312,p 0x32629264b41c4a0c25051e7962882),(469,p 0x193149264a0e25061e5922082),(625,p 0x193149264a0e21061a48e1882),(782,p 0x38a1082)] ?_
  decide +kernel

theorem step30284 : Forces 13 101 9 [1,0,0,0,7,0,5,8,3,0,2,4] [] Required := by
  refine priced 9997 [(476,p 0x326292314818a39324c51e6962882),(476,p 0x19314918a41320c51e5962882),(238,p 0x34631438a1082),(715,p 0x38a1082)] ?_
  decide +kernel

theorem step30285 : Forces 13 101 9 [1,0,0,0,7,0,5,0,3,8,2,4] [] Required := by
  refine priced 18 [(1,p 0xc92839320c51e5962882),(1,p 0x99283911cc51a4922082),(1,p 0x990838f18c51638e1882)] ?_
  decide +kernel

theorem step13937 : Forces 13 101 8 [1,0,0,0,7,0,5,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step30279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30280⟩, step30281⟩, step30282⟩, True.intro⟩, step30283⟩, True.intro⟩, step30284⟩, True.intro⟩, step30285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30286 : Forces 13 101 9 [1,0,0,0,0,7,5,0,3,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92838941889e5962882),(1,p 0x64c524992838841879a4922082),(1,p 0x62944c841c69638e1882)] ?_
  decide +kernel

theorem step118269 : Forces 13 101 11 [1,8,0,0,0,7,5,0,3,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step118270 : Forces 13 101 11 [1,8,10,0,0,7,5,0,3,0,2,4] [] Required := by
  refine priced 10002 [(1250,p 0x193149264a0e25061e68a41842082102),(417,p 0x64c52499283894187962106)] ?_
  decide +kernel

theorem step118271 : Forces 13 101 11 [1,8,0,10,0,7,5,0,3,0,2,4] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314824418820c2)] ?_
  decide +kernel

theorem step188527 : Forces 13 101 12 [1,8,0,0,10,7,5,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step361525 : Forces 13 101 14 [1,8,11,0,10,7,5,0,3,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step361526 : Forces 13 101 14 [1,8,11,13,10,7,5,0,3,0,2,4] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step361527 : Forces 13 101 14 [1,8,11,0,10,7,5,13,3,0,2,4] [] Required := by
  refine priced 5000 [(242,p 0x64c5246290314718a30a51498e41872083902),(161,p 0x32629229481a2106)] ?_
  decide +kernel

theorem step361528 : Forces 13 101 14 [1,8,11,0,10,7,5,0,3,13,2,4] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step276180 : Forces 13 101 13 [1,8,11,0,10,7,5,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step361525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361526⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361527⟩, True.intro⟩, step361528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188528 : Forces 13 101 12 [1,8,11,0,10,7,5,0,3,0,2,4] [] Required := by
  refine advance 5 7 ?_ step276180
  decide +kernel

theorem step188529 : Forces 13 101 12 [1,8,0,11,10,7,5,0,3,0,2,4] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a2c418820c2),(417,p 0x3262924c941c420c24418820c2),(417,p 0x3262924c941c420c24318818c2)] ?_
  decide +kernel

theorem step188530 : Forces 13 101 12 [1,8,0,0,10,7,5,11,3,0,2,4] [] Required := by
  refine priced 11 [(1,p 0x326292314816a3912c518828c2)] ?_
  decide +kernel

theorem step188531 : Forces 13 101 12 [1,8,0,0,10,7,5,0,3,11,2,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step118272 : Forces 13 101 11 [1,8,0,0,10,7,5,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step188528⟩, step188529⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188530⟩, True.intro⟩, step188531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118273 : Forces 13 101 11 [1,8,0,0,0,7,5,10,3,0,2,4] [] Required := by
  refine priced 8 [(1,p 0x64c5245a9044d24418820c2),(2,p 0x59218c6)] ?_
  decide +kernel

theorem step118274 : Forces 13 101 11 [1,8,0,0,0,7,5,0,3,10,2,4] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step64120 : Forces 13 101 10 [1,8,0,0,0,7,5,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step118269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118270⟩, step118271⟩, step118272⟩, True.intro⟩, True.intro⟩, step118273⟩, True.intro⟩, step118274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30287 : Forces 13 101 9 [1,8,0,0,0,7,5,0,3,0,2,4] [] Required := by
  refine advance 0 2 ?_ step64120
  decide +kernel

theorem step30288 : Forces 13 101 9 [1,0,8,0,0,7,5,0,3,0,2,4] [] Required := by
  refine priced 10002 [(1250,p 0x3262924c941c4a0c3cd1483122082),(417,p 0x3262924c941c4a0c3cb10830e1882),(416,p 0x14a50a1082)] ?_
  decide +kernel

theorem step30289 : Forces 13 101 9 [1,0,0,8,0,7,5,0,3,0,2,4] [] Required := by
  refine priced 10002 [(294,p 0x3262925c941c4a0c4472906922082),(294,p 0x3262925c941c4a0c4472905922082),(294,p 0x3262924c941c4a0c3c72905922082),(589,p 0x3262924c941c420c3c62904922082)] ?_
  decide +kernel

theorem step30290 : Forces 13 101 9 [1,0,0,0,8,7,5,0,3,0,2,4] [] Required := by
  refine priced 9997 [(312,p 0x32629264b41c4a0c25051e7962882),(469,p 0x193149264a0e25061e5922082),(625,p 0x193149264a0e21061a48e1882),(782,p 0x38a1082)] ?_
  decide +kernel

theorem step30291 : Forces 13 101 9 [1,0,0,0,0,7,5,8,3,0,2,4] [] Required := by
  refine priced 9999 [(86,p 0x326292314818a38c518ca68a24082),(29,p 0x326292314818a38c5189a68a24082),(86,p 0x326292314818a38c51899e79e3882),(891,p 0x64c52479a4922082),(431,p 0xc52869638e1882)] ?_
  decide +kernel

theorem step30292 : Forces 13 101 9 [1,0,0,0,0,7,5,0,3,8,2,4] [] Required := by
  refine priced 18 [(1,p 0xc92838941889e5962882),(1,p 0x992838841879a4922082),(1,p 0x4c841c69638e1882)] ?_
  decide +kernel

theorem step13938 : Forces 13 101 8 [1,0,0,0,0,7,5,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step30286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30287⟩, step30288⟩, step30289⟩, step30290⟩, True.intro⟩, True.intro⟩, step30291⟩, True.intro⟩, step30292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13939 : Forces 13 101 8 [1,0,0,0,0,0,5,7,3,0,2,4] [] Required := by
  refine priced 10001 [(206,p 0x64c524629031472699e5962882),(103,p 0x64c52462902d472689e5962882),(413,p 0x32629231482689e5962882),(206,p 0x32629231482689e5922082),(103,p 0x3262922d482689a5922082),(206,p 0x2259248e1882)] ?_
  decide +kernel

theorem step13940 : Forces 13 101 8 [1,0,0,0,0,0,5,0,3,7,2,4] [] Required := by
  refine priced 18 [(1,p 0x1925072689e5962882),(1,p 0x1325072279a4922082),(1,p 0x1321071e69638e1882)] ?_
  decide +kernel

theorem step2778 : Forces 13 101 6 [1,0,0,0,0,0,0,5,3,0,2,4] [] Required := by
  refine priced 10002 [(244,p 0xc98a48c520ba699a6962882),(271,p 0xc98a48c5209a699a6962882),(244,p 0xc98a48c5209a689a5962882),(298,p 0xc98a48c5209a689a5922082),(54,p 0x99a59238e1882),(136,p 0xf18c61238e1882),(244,p 0x1e318c10840a1082),(81,p 0x318c10840a1082),(54,p 0x10840a1082)] ?_
  decide +kernel

theorem step2779 : Forces 13 101 6 [1,0,0,0,0,0,0,0,3,5,2,4] [] Required := by
  refine priced 18 [(1,p 0x329a689e5962882),(1,p 0x269a279a4922082),(1,p 0x2689e69638e1882)] ?_
  decide +kernel

theorem step178 : Forces 13 101 4 [1,0,0,0,0,0,0,0,0,3,2,0] [] Required := by
  refine priced 10003 [(66,p 0xc98c58c628cb2cb28a279a3082),(395,p 0xc98c58c628cb2aa289e5922082),(131,p 0xc98c58c628cae9a289a5922082),(263,p 0xc98c58c628cae8a279a5922082),(263,p 0xc98c58c628ca289e79658e1882),(264,p 0xc98c58c628ca289e69648e1882),(1250,p 0x326316318a2279a59238a1082)] ?_
  decide +kernel

theorem step898 : Forces 13 101 5 [1,0,0,0,0,0,0,0,0,0,2,3] [4] Required := by
  refine priced 18 [(1,p 0x32cb29a689e5962882),(1,p 0x32ca69a279a4922082),(1,p 0x329a689e69638e1882)] ?_
  decide +kernel

theorem step899 : Forces 13 101 5 [1,4,0,0,0,0,0,0,0,0,2,3] [] Required := by
  refine collision 0 2 10 12 5 ?_
  decide +kernel

theorem step6705 : Forces 13 101 7 [1,0,4,0,0,0,0,0,0,0,2,3] [6] Required := by
  refine priced 18 [(1,p 0x196594d344f1483162882),(1,p 0x196534d13cd1083122082),(1,p 0x6534d13cd14840e1882)] ?_
  decide +kernel

theorem step6706 : Forces 13 101 7 [1,6,4,0,0,0,0,0,0,0,2,3] [] Required := by
  refine priced 10000 [(3333,p 0xca689e6962108),(6667,p 0x2689e6962108)] ?_
  decide +kernel

theorem step13941 : Forces 13 101 8 [1,0,4,6,0,0,0,0,0,0,2,3] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca69a2394814a3162882),(1,p 0x6594d344f18a4122082),(1,p 0x6534d13cd14a40e1882)] ?_
  decide +kernel

theorem step13942 : Forces 13 101 8 [1,7,4,6,0,0,0,0,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0xca69a279a2948)] ?_
  decide +kernel

theorem step13943 : Forces 13 101 8 [1,0,4,6,7,0,0,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32cb29a6418a1cc4162882),(1,p 0x32ca69a2398a18c4122082),(1,p 0x194d344f18c50e1882)] ?_
  decide +kernel

theorem step13944 : Forces 13 101 8 [1,0,4,6,0,7,0,0,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x6594d320e61e314814a3122082)] ?_
  decide +kernel

theorem step13945 : Forces 13 101 8 [1,0,4,6,0,0,7,0,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x6594c941c89e314814a3122082)] ?_
  decide +kernel

theorem step30293 : Forces 13 101 9 [1,0,4,6,0,0,0,7,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a2394814a3162882),(1,p 0x32c92941344f18a4122082),(1,p 0x3299294113cd14a40e1882)] ?_
  decide +kernel

theorem step30294 : Forces 13 101 9 [1,8,4,6,0,0,0,7,0,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x65325282279a2948),(2222,p 0x174c94a089a314a),(1111,p 0x174c94a079a294a),(1112,p 0x94a479a294a)] ?_
  decide +kernel

theorem step30295 : Forces 13 101 9 [1,0,4,6,8,0,0,7,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a09a6418a1cc4162882),(1,p 0x196494a09a2398a18c4122082),(1,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step30296 : Forces 13 101 9 [1,0,4,6,0,8,0,7,0,0,2,3] [] Required := by
  refine priced 10000 [(161,p 0x32c98941724e62241481ca3162882),(323,p 0x32c96941320e61e314818a3122082),(968,p 0x32b92941320e61a314814a3122082),(161,p 0x32b92941120e61a314814a3122082)] ?_
  decide +kernel

theorem step64121 : Forces 13 101 10 [1,0,4,6,0,0,8,7,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step64122 : Forces 13 101 10 [1,9,4,6,0,0,8,7,0,0,2,3] [] Required := by
  refine collision 0 2 2 4 10 ?_
  decide +kernel

theorem step64123 : Forces 13 101 10 [1,0,4,6,9,0,8,7,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step188532 : Forces 13 101 12 [1,0,4,6,0,9,8,7,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step188533 : Forces 13 101 12 [1,11,4,6,0,9,8,7,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step188534 : Forces 13 101 12 [1,0,4,6,11,9,8,7,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step188535 : Forces 13 101 12 [1,0,4,6,0,9,8,7,11,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x64c524629029472239481ca3162882),(2,p 0x192d491a294814a3122082)] ?_
  decide +kernel

theorem step188536 : Forces 13 101 12 [1,0,4,6,0,9,8,7,0,11,2,3] [] Required := by
  refine priced 10003 [(435,p 0x64c4a0624e25262241481ca3162882),(1087,p 0x1725281a294814a3122082)] ?_
  decide +kernel

theorem step118275 : Forces 13 101 11 [1,0,4,6,0,9,8,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step188532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step188533⟩, True.intro⟩, True.intro⟩, step188534⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188535⟩, step188536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64124 : Forces 13 101 10 [1,0,4,6,0,9,8,7,0,0,2,3] [] Required := by
  refine advance 2 4 ?_ step118275
  decide +kernel

theorem step64125 : Forces 13 101 10 [1,0,4,6,0,0,8,7,9,0,2,3] [] Required := by
  refine priced 40 [(2,p 0x19314918a40b51c9a239481ca3162882),(3,p 0x64b52489a294814a3122082),(1,p 0xc52889a294814a3122082),(2,p 0x318c)] ?_
  decide +kernel

theorem step64126 : Forces 13 101 10 [1,0,4,6,0,0,8,7,0,9,2,3] [] Required := by
  refine priced 10004 [(667,p 0xc98940c49c9a239481ca3162882),(333,p 0x4c94a089a294814a3122082),(667,p 0x12948f14a50e1882)] ?_
  decide +kernel

theorem step30297 : Forces 13 101 9 [1,0,4,6,0,0,8,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step64121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64122⟩, True.intro⟩, True.intro⟩, step64123⟩, step64124⟩, True.intro⟩, True.intro⟩, step64125⟩, step64126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30298 : Forces 13 101 9 [1,0,4,6,0,0,0,7,8,0,2,3] [] Required := by
  refine priced 10001 [(213,p 0x32629231482699e314818a3162882),(638,p 0x3262922d482699e314818a3162882),(213,p 0x3262922d482699a314814a3122082),(319,p 0x1929492689a294814a3122082),(638,p 0x1e318c)] ?_
  decide +kernel

theorem step30299 : Forces 13 101 9 [1,0,4,6,0,0,0,7,0,8,2,3] [] Required := by
  refine collision 2 4 9 11 10 ?_
  decide +kernel

theorem step13946 : Forces 13 101 8 [1,0,4,6,0,0,0,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step30293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30294⟩, True.intro⟩, True.intro⟩, step30295⟩, step30296⟩, step30297⟩, True.intro⟩, step30298⟩, step30299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13947 : Forces 13 101 8 [1,0,4,6,0,0,0,0,7,0,2,3] [] Required := by
  refine priced 9998 [(169,p 0x64c524ba69a239481ca3162882),(424,p 0x64c524aa699e314818a3122082),(170,p 0x64c5249a699e314818a3122082),(423,p 0x64c5249a689a314814a3122082),(424,p 0x64b5249a679a294814a3122082)] ?_
  decide +kernel

theorem step13948 : Forces 13 101 8 [1,0,4,6,0,0,0,0,0,7,2,3] [] Required := by
  refine priced 10002 [(714,p 0x32ca689e314818a3162882),(715,p 0x329a289a314814a3122082),(1428,p 0x89e318c)] ?_
  decide +kernel

theorem step6707 : Forces 13 101 7 [1,0,4,6,0,0,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step13941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step13942⟩, True.intro⟩, True.intro⟩, step13943⟩, step13944⟩, step13945⟩, step13946⟩, step13947⟩, step13948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13949 : Forces 13 101 8 [1,0,4,0,6,0,0,0,0,0,2,3] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f1483162882),(1,p 0xcb29a688e628d1083122082),(1,p 0x329a689e318a14840e1882)] ?_
  decide +kernel

theorem step64127 : Forces 13 101 10 [1,7,4,0,6,0,0,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x6596534c831478a41852082902),(1,p 0x6594d344731468841842082102),(1,p 0x6534d13c63142908)] ?_
  decide +kernel

theorem step64128 : Forces 13 101 10 [1,7,4,9,6,0,0,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x6596534c83143988),(1,p 0x6594d34473143188),(1,p 0x329a689e318a)] ?_
  decide +kernel

theorem step64129 : Forces 13 101 10 [1,7,4,0,6,9,0,0,0,0,2,3] [] Required := by
  refine priced 10004 [(870,p 0x32caa990730839468c41852082902),(1304,p 0x65344739c2108),(2609,p 0x9a239ce)] ?_
  decide +kernel

theorem step118276 : Forces 13 101 11 [1,7,4,0,6,0,9,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step118277 : Forces 13 101 11 [1,7,4,10,6,0,9,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step118278 : Forces 13 101 11 [1,7,4,0,6,10,9,0,0,0,2,3] [] Required := by
  refine priced 1 [(1,p 0x154c84202108)] ?_
  decide +kernel

theorem step361529 : Forces 13 101 14 [1,7,4,0,6,0,9,10,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step361530 : Forces 13 101 14 [1,7,4,13,6,0,9,10,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step361531 : Forces 13 101 14 [1,7,4,0,6,13,9,10,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step410175 : Forces 13 101 15 [1,7,4,0,6,0,9,10,13,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step410176 : Forces 13 101 15 [1,7,4,14,6,0,9,10,13,0,2,3] [] Required := by
  refine collision 0 5 6 9 32 ?_
  decide +kernel

theorem step410177 : Forces 13 101 15 [1,7,4,0,6,14,9,10,13,0,2,3] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step410178 : Forces 13 101 15 [1,7,4,0,6,0,9,10,13,14,2,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step361532 : Forces 13 101 14 [1,7,4,0,6,0,9,10,13,0,2,3] [] Required := by
  refine splitGap ?_ step410175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410176⟩, True.intro⟩, step410177⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361533 : Forces 13 101 14 [1,7,4,0,6,0,9,10,0,13,2,3] [] Required := by
  refine priced 3 [(1,p 0x12948f18c5162106)] ?_
  decide +kernel

theorem step276181 : Forces 13 101 13 [1,7,4,0,6,0,9,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step361529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361530⟩, True.intro⟩, step361531⟩, True.intro⟩, True.intro⟩, step361532⟩, step361533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188537 : Forces 13 101 12 [1,7,4,0,6,0,9,10,0,0,2,3] [] Required := by
  refine advance 0 3 ?_ step276181
  decide +kernel

theorem step118279 : Forces 13 101 11 [1,7,4,0,6,0,9,10,0,0,2,3] [] Required := by
  refine advance 1 3 ?_ step188537
  decide +kernel

theorem step118280 : Forces 13 101 11 [1,7,4,0,6,0,9,0,10,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e3c731458a41842082102),(3333,p 0x8420318c)] ?_
  decide +kernel

theorem step118281 : Forces 13 101 11 [1,7,4,0,6,0,9,0,0,10,2,3] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step64130 : Forces 13 101 10 [1,7,4,0,6,0,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step118276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118277⟩, True.intro⟩, step118278⟩, True.intro⟩, step118279⟩, step118280⟩, step118281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118282 : Forces 13 101 11 [1,7,4,0,6,0,0,9,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step118283 : Forces 13 101 11 [1,7,4,10,6,0,0,9,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step118284 : Forces 13 101 11 [1,7,4,0,6,10,0,9,0,0,2,3] [] Required := by
  refine priced 10002 [(667,p 0x1964b4a0990730839468c41852082902),(666,p 0x3299294111ce6162106),(1334,p 0xb92948739c2108),(2000,p 0x94a439ce)] ?_
  decide +kernel

theorem step361534 : Forces 13 101 14 [1,7,4,0,6,0,10,9,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step361535 : Forces 13 101 14 [1,7,4,13,6,0,10,9,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step361536 : Forces 13 101 14 [1,7,4,0,6,13,10,9,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step410179 : Forces 13 101 15 [1,7,4,0,6,0,10,9,13,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step410180 : Forces 13 101 15 [1,7,4,14,6,0,10,9,13,0,2,3] [] Required := by
  refine collision 0 5 6 9 32 ?_
  decide +kernel

theorem step434854 : Forces 13 101 16 [1,7,4,0,6,14,10,9,13,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434855 : Forces 13 101 16 [1,7,4,15,6,14,10,9,13,0,2,3] [] Required := by
  refine collision 1 5 6 9 32 ?_
  decide +kernel

theorem step434856 : Forces 13 101 16 [1,7,4,0,6,14,10,9,13,15,2,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step410181 : Forces 13 101 15 [1,7,4,0,6,14,10,9,13,0,2,3] [] Required := by
  refine splitGap ?_ step434854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434855⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410182 : Forces 13 101 15 [1,7,4,0,6,0,10,9,13,14,2,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step361537 : Forces 13 101 14 [1,7,4,0,6,0,10,9,13,0,2,3] [] Required := by
  refine splitGap ?_ step410179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410180⟩, True.intro⟩, step410181⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361538 : Forces 13 101 14 [1,7,4,0,6,0,10,9,0,13,2,3] [] Required := by
  refine priced 3 [(1,p 0x992940d18c5162106)] ?_
  decide +kernel

theorem step276182 : Forces 13 101 13 [1,7,4,0,6,0,10,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step361534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361535⟩, True.intro⟩, step361536⟩, True.intro⟩, True.intro⟩, step361537⟩, step361538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188538 : Forces 13 101 12 [1,7,4,0,6,0,10,9,0,0,2,3] [] Required := by
  refine advance 0 3 ?_ step276182
  decide +kernel

theorem step118285 : Forces 13 101 11 [1,7,4,0,6,0,10,9,0,0,2,3] [] Required := by
  refine advance 1 3 ?_ step188538
  decide +kernel

theorem step118286 : Forces 13 101 11 [1,7,4,0,6,0,0,9,10,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x19314916a41344731468a41852082902),(556,p 0x2d4a1e318c),(2777,p 0x1e318c)] ?_
  decide +kernel

theorem step118287 : Forces 13 101 11 [1,7,4,0,6,0,0,9,0,10,2,3] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step64131 : Forces 13 101 10 [1,7,4,0,6,0,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step118282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118283⟩, True.intro⟩, step118284⟩, step118285⟩, True.intro⟩, step118286⟩, step118287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64132 : Forces 13 101 10 [1,7,4,0,6,0,0,0,9,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x3262924d13c631458a41842082102),(5000,p 0x89e318c)] ?_
  decide +kernel

theorem step64133 : Forces 13 101 10 [1,7,4,0,6,0,0,0,0,9,2,3] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step30300 : Forces 13 101 9 [1,7,4,0,6,0,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step64127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step64128⟩, True.intro⟩, step64129⟩, step64130⟩, step64131⟩, step64132⟩, step64133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13950 : Forces 13 101 8 [1,7,4,0,6,0,0,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step30300
  decide +kernel

theorem step13951 : Forces 13 101 8 [1,0,4,7,6,0,0,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32cb29a6418a1cc4162882),(1,p 0x32ca69a2398a18c4122082),(1,p 0x194d344f18c50e1882)] ?_
  decide +kernel

end Pure13L101
