import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6241 : Forces 13 101 7 [1,0,0,0,0,0,5,0,2,0,4,3] [6] Required := by
  refine priced 18 [(1,p 0xc98a49925072689e5962882),(1,p 0xc98a49325072279a4922082),(1,p 0x18a51321071e69638e1882)] ?_
  decide +kernel

theorem step6242 : Forces 13 101 7 [1,6,0,0,0,0,5,0,2,0,4,3] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step28917 : Forces 13 101 9 [1,0,6,0,0,0,5,0,2,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step114402 : Forces 13 101 11 [1,8,6,0,0,0,5,0,2,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step114403 : Forces 13 101 11 [1,8,6,10,0,0,5,0,2,0,4,3] [] Required := by
  refine priced 10003 [(714,p 0x1931492a4a0e4cf18a40a51852882942),(715,p 0x64c524a9283933c62902946)] ?_
  decide +kernel

theorem step182607 : Forces 13 101 12 [1,8,6,0,10,0,5,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step182608 : Forces 13 101 12 [1,8,6,11,10,0,5,0,2,0,4,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step270386 : Forces 13 101 13 [1,8,6,0,10,11,5,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step270387 : Forces 13 101 13 [1,8,6,12,10,11,5,0,2,0,4,3] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step270388 : Forces 13 101 13 [1,8,6,0,10,11,5,12,2,0,4,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step270389 : Forces 13 101 13 [1,8,6,0,10,11,5,0,2,12,4,3] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step182609 : Forces 13 101 12 [1,8,6,0,10,11,5,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270387⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270388⟩, True.intro⟩, step270389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182610 : Forces 13 101 12 [1,8,6,0,10,0,5,11,2,0,4,3] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e4c931478e41852082902)] ?_
  decide +kernel

theorem step182611 : Forces 13 101 12 [1,8,6,0,10,0,5,0,2,11,4,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step114404 : Forces 13 101 11 [1,8,6,0,10,0,5,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182608⟩, True.intro⟩, step182609⟩, True.intro⟩, step182610⟩, True.intro⟩, step182611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114405 : Forces 13 101 11 [1,8,6,0,0,10,5,0,2,0,4,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step114406 : Forces 13 101 11 [1,8,6,0,0,0,5,10,2,0,4,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step114407 : Forces 13 101 11 [1,8,6,0,0,0,5,0,2,10,4,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step61585 : Forces 13 101 10 [1,8,6,0,0,0,5,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step114402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114403⟩, step114404⟩, step114405⟩, True.intro⟩, step114406⟩, True.intro⟩, step114407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28918 : Forces 13 101 9 [1,8,6,0,0,0,5,0,2,0,4,3] [] Required := by
  refine advance 0 2 ?_ step61585
  decide +kernel

theorem step28919 : Forces 13 101 9 [1,0,6,8,0,0,5,0,2,0,4,3] [] Required := by
  refine priced 10003 [(103,p 0x32629264c41c9a639481ca3162882),(420,p 0x32629254941c99e394818a3162882),(271,p 0x32629254941c99e294814a3122082),(421,p 0x3262924c941c99e294814a3122082),(234,p 0x3262924c941c79a294814a3122082),(65,p 0x992838f14a50e1882)] ?_
  decide +kernel

theorem step61586 : Forces 13 101 10 [1,0,6,0,8,0,5,0,2,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step182612 : Forces 13 101 12 [1,9,6,0,8,0,5,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step182613 : Forces 13 101 12 [1,9,6,11,8,0,5,0,2,0,4,3] [] Required := by
  refine priced 10001 [(513,p 0x32629264a41c99262873103186),(256,p 0x1931492a4a0e4473143188),(257,p 0x193149264a0e4473143188),(256,p 0x193149264a0e3c73143188)] ?_
  decide +kernel

theorem step182614 : Forces 13 101 12 [1,9,6,0,8,11,5,0,2,0,4,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step182615 : Forces 13 101 12 [1,9,6,0,8,0,5,11,2,0,4,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step182616 : Forces 13 101 12 [1,9,6,0,8,0,5,0,2,11,4,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step114408 : Forces 13 101 11 [1,9,6,0,8,0,5,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182613⟩, True.intro⟩, step182614⟩, True.intro⟩, step182615⟩, True.intro⟩, step182616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61587 : Forces 13 101 10 [1,9,6,0,8,0,5,0,2,0,4,3] [] Required := by
  refine advance 0 2 ?_ step114408
  decide +kernel

theorem step61588 : Forces 13 101 10 [1,0,6,9,8,0,5,0,2,0,4,3] [] Required := by
  refine priced 10000 [(667,p 0xc98a499250726418a1cc4162882),(666,p 0xc98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step114409 : Forces 13 101 11 [1,0,6,0,8,9,5,0,2,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step114410 : Forces 13 101 11 [1,10,6,0,8,9,5,0,2,0,4,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step114411 : Forces 13 101 11 [1,0,6,10,8,9,5,0,2,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step114412 : Forces 13 101 11 [1,0,6,0,8,9,5,10,2,0,4,3] [] Required := by
  refine collision 4 6 6 9 17 ?_
  decide +kernel

theorem step114413 : Forces 13 101 11 [1,0,6,0,8,9,5,0,2,10,4,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step61589 : Forces 13 101 10 [1,0,6,0,8,9,5,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step114409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step114410⟩, True.intro⟩, step114411⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114412⟩, True.intro⟩, step114413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61590 : Forces 13 101 10 [1,0,6,0,8,0,5,9,2,0,4,3] [] Required := by
  refine priced 10004 [(323,p 0x19314918a40c51ca92628f1883162882),(645,p 0xc98a48c520990628f1483162882),(322,p 0x18c60a1082)] ?_
  decide +kernel

theorem step61591 : Forces 13 101 10 [1,0,6,0,8,0,5,0,2,9,4,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step28920 : Forces 13 101 9 [1,0,6,0,8,0,5,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step61586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step61587⟩, True.intro⟩, step61588⟩, True.intro⟩, step61589⟩, True.intro⟩, step61590⟩, True.intro⟩, step61591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61592 : Forces 13 101 10 [1,0,6,0,0,8,5,0,2,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step61593 : Forces 13 101 10 [1,9,6,0,0,8,5,0,2,0,4,3] [] Required := by
  refine priced 10002 [(1250,p 0x193149264a0e25061e68a41842082102),(417,p 0x64c52499283894187962106),(833,p 0x294a)] ?_
  decide +kernel

theorem step61594 : Forces 13 101 10 [1,0,6,9,0,8,5,0,2,0,4,3] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step114414 : Forces 13 101 11 [1,0,6,0,9,8,5,0,2,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step114415 : Forces 13 101 11 [1,10,6,0,9,8,5,0,2,0,4,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step114416 : Forces 13 101 11 [1,0,6,10,9,8,5,0,2,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step114417 : Forces 13 101 11 [1,0,6,0,9,8,5,10,2,0,4,3] [] Required := by
  refine collision 4 6 6 9 17 ?_
  decide +kernel

theorem step114418 : Forces 13 101 11 [1,0,6,0,9,8,5,0,2,10,4,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step61595 : Forces 13 101 10 [1,0,6,0,9,8,5,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step114414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step114415⟩, True.intro⟩, step114416⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114417⟩, True.intro⟩, step114418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61596 : Forces 13 101 10 [1,0,6,0,0,8,5,9,2,0,4,3] [] Required := by
  refine priced 40 [(2,p 0x19314918a40c51c5a8c4cf1883162882),(2,p 0x3262923cd1083122082),(3,p 0x34910830e1882)] ?_
  decide +kernel

theorem step61597 : Forces 13 101 10 [1,0,6,0,0,8,5,0,2,9,4,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step28921 : Forces 13 101 9 [1,0,6,0,0,8,5,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step61592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step61593⟩, True.intro⟩, step61594⟩, step61595⟩, True.intro⟩, True.intro⟩, step61596⟩, True.intro⟩, step61597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28922 : Forces 13 101 9 [1,0,6,0,0,0,5,8,2,0,4,3] [] Required := by
  refine priced 10003 [(354,p 0x326292314818a3954cf1883162882),(133,p 0x326292314814a39344f1483162882),(221,p 0x19314918a41344f1483162882),(133,p 0x19314918a4133cb1483122082),(885,p 0x14a50f2c910830e1882)] ?_
  decide +kernel

theorem step28923 : Forces 13 101 9 [1,0,6,0,0,0,5,0,2,8,4,3] [] Required := by
  refine priced 10000 [(48,p 0xc9683954d120831a3082),(104,p 0xc9683954cf1c831a3082),(48,p 0xc96839544f1c831a3082),(19,p 0xc96839144f1c83162882),(200,p 0xc96839144d1883162882),(200,p 0xc94839144d1883162882),(19,p 0xb94839144d1883162882),(19,p 0xb9083913cd1483162882),(57,p 0xb9083913cb1483122082),(38,p 0xa9083913cb1483122082),(19,p 0xa90839134b1483122082),(915,p 0x890838f34910830e1882)] ?_
  decide +kernel

theorem step13279 : Forces 13 101 8 [1,0,6,0,0,0,5,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step28917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step28918⟩, True.intro⟩, step28919⟩, step28920⟩, step28921⟩, True.intro⟩, step28922⟩, True.intro⟩, step28923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6243 : Forces 13 101 7 [1,0,6,0,0,0,5,0,2,0,4,3] [] Required := by
  refine advance 10 12 ?_ step13279
  decide +kernel

theorem step6244 : Forces 13 101 7 [1,0,0,6,0,0,5,0,2,0,4,3] [] Required := by
  refine priced 10000 [(208,p 0x64c524c9683933c72905962882),(417,p 0x64c524b9283933c72905962882),(625,p 0x64c524a9283933c72905922082),(625,p 0xa1082)] ?_
  decide +kernel

theorem step28924 : Forces 13 101 9 [1,0,0,0,6,0,5,0,2,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step114419 : Forces 13 101 11 [1,8,0,0,6,0,5,0,2,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step182617 : Forces 13 101 12 [1,8,10,0,6,0,5,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step270390 : Forces 13 101 13 [1,8,10,11,6,0,5,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step270391 : Forces 13 101 13 [1,8,10,11,6,12,5,0,2,0,4,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step270392 : Forces 13 101 13 [1,8,10,11,6,0,5,12,2,0,4,3] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step270393 : Forces 13 101 13 [1,8,10,11,6,0,5,0,2,12,4,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step182618 : Forces 13 101 12 [1,8,10,11,6,0,5,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270391⟩, True.intro⟩, step270392⟩, True.intro⟩, step270393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270394 : Forces 13 101 13 [1,8,10,0,6,11,5,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step270395 : Forces 13 101 13 [1,8,10,12,6,11,5,0,2,0,4,3] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step270396 : Forces 13 101 13 [1,8,10,0,6,11,5,12,2,0,4,3] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step270397 : Forces 13 101 13 [1,8,10,0,6,11,5,0,2,12,4,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step182619 : Forces 13 101 12 [1,8,10,0,6,11,5,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270395⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270396⟩, True.intro⟩, step270397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182620 : Forces 13 101 12 [1,8,10,0,6,0,5,11,2,0,4,3] [] Required := by
  refine collision 1 3 6 9 18 ?_
  decide +kernel

theorem step182621 : Forces 13 101 12 [1,8,10,0,6,0,5,0,2,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step114420 : Forces 13 101 11 [1,8,10,0,6,0,5,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182618⟩, True.intro⟩, step182619⟩, True.intro⟩, step182620⟩, True.intro⟩, step182621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182622 : Forces 13 101 12 [1,8,0,10,6,0,5,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step182623 : Forces 13 101 12 [1,8,11,10,6,0,5,0,2,0,4,3] [] Required := by
  refine priced 25 [(1,p 0x32629264b41c99262873103186),(2,p 0x1931492a4a0e4473143988)] ?_
  decide +kernel

theorem step182624 : Forces 13 101 12 [1,8,0,10,6,11,5,0,2,0,4,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step182625 : Forces 13 101 12 [1,8,0,10,6,0,5,11,2,0,4,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step182626 : Forces 13 101 12 [1,8,0,10,6,0,5,0,2,11,4,3] [] Required := by
  refine priced 4 [(1,p 0x1325071e398a24318818c2)] ?_
  decide +kernel

theorem step114421 : Forces 13 101 11 [1,8,0,10,6,0,5,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182623⟩, True.intro⟩, True.intro⟩, step182624⟩, True.intro⟩, step182625⟩, True.intro⟩, step182626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182627 : Forces 13 101 12 [1,8,0,0,6,10,5,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step270398 : Forces 13 101 13 [1,8,11,0,6,10,5,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step270399 : Forces 13 101 13 [1,8,11,12,6,10,5,0,2,0,4,3] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c)] ?_
  decide +kernel

theorem step270400 : Forces 13 101 13 [1,8,11,0,6,10,5,12,2,0,4,3] [] Required := by
  refine collision 1 3 6 9 19 ?_
  decide +kernel

theorem step270401 : Forces 13 101 13 [1,8,11,0,6,10,5,0,2,12,4,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step182628 : Forces 13 101 12 [1,8,11,0,6,10,5,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270399⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270400⟩, True.intro⟩, step270401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270402 : Forces 13 101 13 [1,8,0,11,6,10,5,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step270403 : Forces 13 101 13 [1,8,12,11,6,10,5,0,2,0,4,3] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step270404 : Forces 13 101 13 [1,8,0,11,6,10,5,12,2,0,4,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step270405 : Forces 13 101 13 [1,8,0,11,6,10,5,0,2,12,4,3] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step182629 : Forces 13 101 12 [1,8,0,11,6,10,5,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270403⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270404⟩, True.intro⟩, step270405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182630 : Forces 13 101 12 [1,8,0,0,6,10,5,11,2,0,4,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step182631 : Forces 13 101 12 [1,8,0,0,6,10,5,0,2,11,4,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step114422 : Forces 13 101 11 [1,8,0,0,6,10,5,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182628⟩, step182629⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182630⟩, True.intro⟩, step182631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114423 : Forces 13 101 11 [1,8,0,0,6,0,5,10,2,0,4,3] [] Required := by
  refine priced 11 [(1,p 0x19314918a40b51c992628d2c518828c2),(2,p 0x18c61218c6)] ?_
  decide +kernel

theorem step114424 : Forces 13 101 11 [1,8,0,0,6,0,5,0,2,10,4,3] [] Required := by
  refine priced 5 [(1,p 0x54941c78e628b2c318818c2),(1,p 0x63182108)] ?_
  decide +kernel

theorem step61598 : Forces 13 101 10 [1,8,0,0,6,0,5,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step114419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114420⟩, step114421⟩, True.intro⟩, step114422⟩, True.intro⟩, step114423⟩, True.intro⟩, step114424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28925 : Forces 13 101 9 [1,8,0,0,6,0,5,0,2,0,4,3] [] Required := by
  refine advance 0 2 ?_ step61598
  decide +kernel

theorem step61599 : Forces 13 101 10 [1,0,8,0,6,0,5,0,2,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step182632 : Forces 13 101 12 [1,9,8,0,6,0,5,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step182633 : Forces 13 101 12 [1,9,8,11,6,0,5,0,2,0,4,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step182634 : Forces 13 101 12 [1,9,8,0,6,11,5,0,2,0,4,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step182635 : Forces 13 101 12 [1,9,8,0,6,0,5,11,2,0,4,3] [] Required := by
  refine collision 0 3 6 9 18 ?_
  decide +kernel

theorem step182636 : Forces 13 101 12 [1,9,8,0,6,0,5,0,2,11,4,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step114425 : Forces 13 101 11 [1,9,8,0,6,0,5,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182633⟩, True.intro⟩, step182634⟩, True.intro⟩, step182635⟩, True.intro⟩, step182636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61600 : Forces 13 101 10 [1,9,8,0,6,0,5,0,2,0,4,3] [] Required := by
  refine advance 0 2 ?_ step114425
  decide +kernel

theorem step61601 : Forces 13 101 10 [1,0,8,9,6,0,5,0,2,0,4,3] [] Required := by
  refine priced 10000 [(667,p 0xc98a499250726418a1cc4162882),(666,p 0xc98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step61602 : Forces 13 101 10 [1,0,8,0,6,9,5,0,2,0,4,3] [] Required := by
  refine priced 50 [(1,p 0x193149325a0e250612828f1c831a3082),(1,p 0x193149325a0e250612828f1c83162882),(1,p 0x19314932520e250612828f1c83162882),(3,p 0x64c524992838b14830e1882)] ?_
  decide +kernel

theorem step61603 : Forces 13 101 10 [1,0,8,0,6,0,5,9,2,0,4,3] [] Required := by
  refine priced 10004 [(323,p 0x19314918a40c51ca92628f1883162882),(645,p 0xc98a48c520990628f1483162882),(322,p 0x18c60a1082)] ?_
  decide +kernel

theorem step61604 : Forces 13 101 10 [1,0,8,0,6,0,5,0,2,9,4,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step28926 : Forces 13 101 9 [1,0,8,0,6,0,5,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step61599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step61600⟩, True.intro⟩, step61601⟩, True.intro⟩, step61602⟩, True.intro⟩, step61603⟩, True.intro⟩, step61604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28927 : Forces 13 101 9 [1,0,0,8,6,0,5,0,2,0,4,3] [] Required := by
  refine priced 10001 [(155,p 0x32629264c41ca9262873107962882),(260,p 0x32629264b41c99262873107962882),(155,p 0x32629264b41c99262873106962882),(259,p 0x3262924c941c78e62873105962882),(52,p 0x3262924c941c78e628731058e1882),(259,p 0x3262924c941c78e628631058e1882)] ?_
  decide +kernel

theorem step28928 : Forces 13 101 9 [1,0,0,0,6,8,5,0,2,0,4,3] [] Required := by
  refine priced 16 [(1,p 0x32629264a41c4a0c25051e7962882),(1,p 0xc98a49325071a48e1882),(1,p 0x38a1082)] ?_
  decide +kernel

theorem step28929 : Forces 13 101 9 [1,0,0,0,6,0,5,8,2,0,4,3] [] Required := by
  refine priced 9997 [(833,p 0x326292314818a39324c51e6962882),(834,p 0x631838a1082)] ?_
  decide +kernel

theorem step28930 : Forces 13 101 9 [1,0,0,0,6,0,5,0,2,8,4,3] [] Required := by
  refine priced 10001 [(370,p 0xc96839320c51e7962882),(93,p 0xc9483931cc51e7962882),(93,p 0x990838f1cc51e58e1882),(1388,p 0x990838f18c51638e1882),(93,p 0x12840f18c51638e1882)] ?_
  decide +kernel

theorem step13280 : Forces 13 101 8 [1,0,0,0,6,0,5,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step28924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step28925⟩, step28926⟩, step28927⟩, True.intro⟩, step28928⟩, True.intro⟩, step28929⟩, True.intro⟩, step28930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6245 : Forces 13 101 7 [1,0,0,0,6,0,5,0,2,0,4,3] [] Required := by
  refine advance 10 12 ?_ step13280
  decide +kernel

theorem step6246 : Forces 13 101 7 [1,0,0,0,0,6,5,0,2,0,4,3] [] Required := by
  refine priced 10002 [(556,p 0x64c524992838941879e5922082),(555,p 0x64c524992838941879a4922082),(556,p 0x64c524992838941879a48e1882),(555,p 0x529438a1082)] ?_
  decide +kernel

theorem step6247 : Forces 13 101 7 [1,0,0,0,0,0,5,6,2,0,4,3] [] Required := by
  refine priced 10004 [(186,p 0x64c52462903147329a67962882),(143,p 0x64c524629031472689e5962882),(414,p 0x32629231482689e5962882),(143,p 0x3262923148267965922082),(485,p 0x294a1e59248e1882)] ?_
  decide +kernel

theorem step6248 : Forces 13 101 7 [1,0,0,0,0,0,5,0,2,6,4,3] [] Required := by
  refine priced 18 [(1,p 0x1925072689e5962882),(1,p 0x1325072279a4922082),(1,p 0x1321071e69638e1882)] ?_
  decide +kernel

theorem step2399 : Forces 13 101 6 [1,0,0,0,0,0,5,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step6241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6242⟩, step6243⟩, step6244⟩, step6245⟩, step6246⟩, True.intro⟩, step6247⟩, True.intro⟩, step6248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2400 : Forces 13 101 6 [1,0,0,0,0,0,0,5,2,0,4,3] [] Required := by
  refine collision 7 9 10 12 7 ?_
  decide +kernel

theorem step2401 : Forces 13 101 6 [1,0,0,0,0,0,0,0,2,5,4,3] [] Required := by
  refine collision 8 10 10 12 7 ?_
  decide +kernel

theorem step158 : Forces 13 101 4 [1,0,0,0,0,0,0,0,0,2,0,0] [3] Required := by
  refine priced 18 [(1,p 0x1964c5a8cb29a689e5962882),(1,p 0x1964c5a8ca69a279a4922082),(1,p 0x1964c5a89a689e69638e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step2402 : Forces 13 101 6 [1,3,0,0,0,0,0,0,0,2,0,0] [5] Required := by
  refine priced 18 [(1,p 0xcb262d46594d344f2c518828c2),(1,p 0xcb262d46534d13cd24418820c2),(1,p 0xcb262d44d344f34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step2403 : Forces 13 101 6 [1,3,5,0,0,0,0,0,0,2,0,0] [] Required := by
  refine priced 10000 [(48,p 0x659316a32caeaa689041862083102),(104,p 0x659316a32caeaa678e41862083102),(48,p 0x659316a32caeaa278e41862083102),(19,p 0x659316a32cae8a278e41852082902),(200,p 0x659316a32cae8a268c41852082902),(200,p 0x659316a32caa8a268c41852082902),(19,p 0x659316a32baa8a268c41852082902),(19,p 0x659316a32ba289e68a41852082902),(57,p 0x659316a32ba289e58a41842082102),(38,p 0x659316a32aa289e58a41842082102),(19,p 0x659316a2aaa289a58a41842082102),(915,p 0x1964c5a8aa289e6922106)] ?_
  decide +kernel

theorem step2404 : Forces 13 101 6 [1,3,0,5,0,0,0,0,0,2,0,0] [] Required := by
  refine priced 10002 [(278,p 0x659316a32caa8a239482c518828c2),(278,p 0x659316a32baa8a239482c518828c2),(555,p 0x659316a32aa289e394824418820c2),(278,p 0x659316a2eaa289a314824418820c2),(278,p 0x1964b5a889e318c),(277,p 0x192d6b2239ce)] ?_
  decide +kernel

theorem step2405 : Forces 13 101 6 [1,3,0,0,5,0,0,0,0,2,0,0] [] Required := by
  refine priced 10000 [(133,p 0x659316a32caaa92628f34618830c2),(667,p 0x659316a32caa890628f2c518828c2),(800,p 0x659316a2a8a278c628b1c318818c2),(400,p 0x64b5ac318c)] ?_
  decide +kernel

theorem step2406 : Forces 13 101 6 [1,3,0,0,0,5,0,0,0,2,0,0] [] Required := by
  refine priced 10 [(1,p 0x659316a2eaa241cc3cd24418820c2),(1,p 0x659316a2eaa241cc3cd24318818c2)] ?_
  decide +kernel

theorem step2407 : Forces 13 101 6 [1,3,0,0,0,0,5,0,0,2,0,0] [] Required := by
  refine priced 10000 [(588,p 0x659316a32c94839144f2c518820c2),(588,p 0x659316a2ea9083913cd24418820c2),(589,p 0x659316a2a890838f34b1c318818c2),(3529,p 0x6318)] ?_
  decide +kernel

theorem step2408 : Forces 13 101 6 [1,3,0,0,0,0,0,5,0,2,0,0] [] Required := by
  refine priced 10000 [(588,p 0x659316a32625055144f2c518820c2),(588,p 0x659316a2e52504513cd24418820c2),(589,p 0x1964c5a8525244f34b1c318818c2),(3529,p 0x6318)] ?_
  decide +kernel

theorem step2409 : Forces 13 101 6 [1,3,0,0,0,0,0,0,5,2,0,0] [] Required := by
  refine priced 10002 [(139,p 0x659316a18b4995d54cf34618830c2),(139,p 0x659316a18b49955344f2c518828c2),(278,p 0x659316a18b4975513cd24418820c2),(138,p 0x659316a18b4974d13cd24418820c2),(278,p 0x659316a18b4934d13cd24418820c2),(417,p 0x659316a18b4934cf3cd24418820c2),(139,p 0x6592d6a16b4933cf3491c318818c2)] ?_
  decide +kernel

theorem step2410 : Forces 13 101 6 [1,3,0,0,0,0,0,0,0,2,5,0] [] Required := by
  refine priced 10000 [(588,p 0x64c62c631465955144f2c518820c2),(588,p 0x64c62c63145d54513cd24418820c2),(589,p 0x64c62c631455144f34b1c318818c2),(3529,p 0x6318)] ?_
  decide +kernel

theorem step6249 : Forces 13 101 7 [1,3,0,0,0,0,0,0,0,2,0,5] [6] Required := by
  refine priced 18 [(1,p 0x3262d46594d344f2c518828c2),(1,p 0x3262d46534d13cd24418820c2),(1,p 0x3262d44d344f34b1c318818c2)] ?_
  decide +kernel

theorem step6250 : Forces 13 101 7 [1,3,6,0,0,0,0,0,0,2,0,5] [] Required := by
  refine priced 10000 [(48,p 0x19316a32caeaa689041862083102),(104,p 0x19316a32caeaa678e41862083102),(48,p 0x19316a32caeaa278e41862083102),(19,p 0x19316a32cae8a278e41852082902),(200,p 0x19316a32cae8a268c41852082902),(200,p 0x19316a32caa8a268c41852082902),(19,p 0x19316a32baa8a268c41852082902),(19,p 0x19316a32ba289e68a41852082902),(57,p 0x19316a32ba289e58a41842082102),(38,p 0x19316a32aa289e58a41842082102),(19,p 0x19316a2aaa289a58a41842082102),(915,p 0x64c5a8aa289e6922106)] ?_
  decide +kernel

theorem step6251 : Forces 13 101 7 [1,3,0,6,0,0,0,0,0,2,0,5] [] Required := by
  refine priced 10000 [(667,p 0x19316a32baa8a239482c518828c2),(666,p 0x19316a32aa289e314824418820c2),(667,p 0x5cb5a889e318c)] ?_
  decide +kernel

theorem step6252 : Forces 13 101 7 [1,3,0,0,6,0,0,0,0,2,0,5] [] Required := by
  refine priced 10002 [(488,p 0x19316a32caa890628f34518828c2),(244,p 0x19316a32caa890628f2c518828c2),(244,p 0x19316a2eaa288e628d1c318818c2),(731,p 0x19316a2a8a278c628b1c318818c2)] ?_
  decide +kernel

theorem step13281 : Forces 13 101 8 [1,3,0,0,0,6,0,0,0,2,0,5] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca649cc44f2c518828c2),(1,p 0x19316a329a641cc3cd24418820c2),(1,p 0x19316a269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step13282 : Forces 13 101 8 [1,3,7,0,0,6,0,0,0,2,0,5] [] Required := by
  refine priced 10002 [(230,p 0xc98b51965528e62278c41862083102),(115,p 0xc98b51965528e62268c41852082902),(230,p 0xc98b5195d528e62268c41852082902),(115,p 0xc98b5174d120e61e58841842082102),(230,p 0xc98b5154d120e61e58841842082102),(114,p 0xc98b5154d120e61a58841842082102),(230,p 0x3262d45514483986922106),(115,p 0x3262d45514473986922106),(575,p 0x3262d45511ce71a2108)] ?_
  decide +kernel

theorem step13283 : Forces 13 101 8 [1,3,0,7,0,6,0,0,0,2,0,5] [] Required := by
  refine priced 9999 [(317,p 0xc98b51965728e622414834618830c2),(953,p 0xc98b51955120e61e314824418820c2),(79,p 0xc98b51545120e61e314824418820c2),(397,p 0x2e5ad444739c294a),(159,p 0x172d6a2239ce)] ?_
  decide +kernel

theorem step13284 : Forces 13 101 8 [1,3,0,0,7,6,0,0,0,2,0,5] [] Required := by
  refine priced 10001 [(230,p 0xc98b51965728e610729134618830c2),(115,p 0xc98b51965528e610728f34618830c2),(460,p 0xc98b51955120e60e728d24418820c2),(344,p 0xc98b51755120e60e728d24318818c2),(575,p 0x64c5a8aa288e730b1c318818c2),(230,p 0xb5ac4210)] ?_
  decide +kernel

theorem step13285 : Forces 13 101 8 [1,3,0,0,0,6,7,0,0,2,0,5] [] Required := by
  refine priced 10002 [(476,p 0xc98b51954941c420c44f24418820c2),(476,p 0xc98b51954941c420c3cd24418820c2),(477,p 0xc98b51754841c420c3cd24418820c2),(476,p 0xc98b51544841c420c3cb1c318818c2)] ?_
  decide +kernel

theorem step28931 : Forces 13 101 9 [1,3,0,0,0,6,0,7,0,2,0,5] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step28932 : Forces 13 101 9 [1,3,8,0,0,6,0,7,0,2,0,5] [] Required := by
  refine priced 8 [(1,p 0x64c5a8a94941120e61a58841842082102),(1,p 0x19316a2a52504483986962106)] ?_
  decide +kernel

theorem step28933 : Forces 13 101 9 [1,3,0,8,0,6,0,7,0,2,0,5] [] Required := by
  refine priced 9999 [(270,p 0x64c5a8c98941728e622414834618830c2),(271,p 0x64c5a8c96941520e62239482c418820c2),(810,p 0x64c5a8b94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step61605 : Forces 13 101 10 [1,3,0,0,8,6,0,7,0,2,0,5] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step61606 : Forces 13 101 10 [1,3,9,0,8,6,0,7,0,2,0,5] [] Required := by
  refine priced 33 [(1,p 0x3262d464c4a0a94730839478c41862083102),(1,p 0x3262d464c4a0a90730839468c41862082902),(1,p 0x3262d45ca4a0890730739468841842082102),(3,p 0x64c5a852524473982108)] ?_
  decide +kernel

theorem step61607 : Forces 13 101 10 [1,3,0,9,8,6,0,7,0,2,0,5] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step61608 : Forces 13 101 10 [1,3,0,0,8,6,9,7,0,2,0,5] [] Required := by
  refine priced 10000 [(588,p 0xc98b519312814938f2c518820c2),(588,p 0x64c5a8b94940d24418820c2),(589,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step61609 : Forces 13 101 10 [1,3,0,0,8,6,0,7,9,2,0,5] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step61610 : Forces 13 101 10 [1,3,0,0,8,6,0,7,0,2,9,5] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step28934 : Forces 13 101 9 [1,3,0,0,8,6,0,7,0,2,0,5] [] Required := by
  refine splitGap ?_ step61605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61606⟩, step61607⟩, True.intro⟩, True.intro⟩, step61608⟩, True.intro⟩, step61609⟩, True.intro⟩, step61610⟩, True.intro⟩
  decide +kernel

theorem step28935 : Forces 13 101 9 [1,3,0,0,0,6,8,7,0,2,0,5] [] Required := by
  refine priced 10002 [(233,p 0x64c5a8c98940b49c524c45134518828c2),(232,p 0x3262d464b4a0524e44f24418820c2),(698,p 0x19316a2e52503cd24418820c2),(697,p 0x64c5a8525234b1c318818c2)] ?_
  decide +kernel

theorem step28936 : Forces 13 101 9 [1,3,0,0,0,6,0,7,8,2,0,5] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f2c518828c2),(1,p 0x3262d431692641cc3cd24418820c2),(1,p 0x19316a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step61611 : Forces 13 101 10 [1,3,0,0,0,6,0,7,0,2,8,5] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step61612 : Forces 13 101 10 [1,3,9,0,0,6,0,7,0,2,8,5] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step61613 : Forces 13 101 10 [1,3,0,9,0,6,0,7,0,2,8,5] [] Required := by
  refine priced 10002 [(1667,p 0xc94941120e61e314824418820c2),(1666,p 0x739c294a)] ?_
  decide +kernel

theorem step61614 : Forces 13 101 10 [1,3,0,0,9,6,0,7,0,2,8,5] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step61615 : Forces 13 101 10 [1,3,0,0,0,6,9,7,0,2,8,5] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step61616 : Forces 13 101 10 [1,3,0,0,0,6,0,7,9,2,8,5] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step28937 : Forces 13 101 9 [1,3,0,0,0,6,0,7,0,2,8,5] [] Required := by
  refine splitGap ?_ step61611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61612⟩, step61613⟩, step61614⟩, True.intro⟩, step61615⟩, True.intro⟩, step61616⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13286 : Forces 13 101 8 [1,3,0,0,0,6,0,7,0,2,0,5] [] Required := by
  refine splitGap ?_ step28931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28932⟩, step28933⟩, step28934⟩, True.intro⟩, step28935⟩, True.intro⟩, step28936⟩, True.intro⟩, step28937⟩, True.intro⟩
  decide +kernel

theorem step13287 : Forces 13 101 8 [1,3,0,0,0,6,0,0,7,2,0,5] [] Required := by
  refine priced 10002 [(135,p 0xc98b50c5a4caa51cc4cf34618830c2),(61,p 0xc98b50c5a4aaa49cc3cd2c418820c2),(649,p 0xc98b50c5a4aa641cc3cd2c418820c2),(49,p 0xc98b50c5a4aa639cc3cd2c418820c2),(61,p 0xc98b50c5a4aa639cc3cd24418820c2),(587,p 0xc98b50c5a4aa639cc3cd24318818c2),(61,p 0xc98b50c5a4aa639cc3cb24318818c2),(37,p 0x64b5a899e39cc3491c318818c2)] ?_
  decide +kernel

theorem step13288 : Forces 13 101 8 [1,3,0,0,0,6,0,0,0,2,7,5] [] Required := by
  refine priced 10002 [(1071,p 0x32aa241cc3cd24418820c2),(358,p 0x32aa241cc3cd24318818c2),(714,p 0x2a8a239cc34b1c318818c2),(714,p 0x111ce7162108)] ?_
  decide +kernel

theorem step6253 : Forces 13 101 7 [1,3,0,0,0,6,0,0,0,2,0,5] [] Required := by
  refine splitGap ?_ step13281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13282⟩, step13283⟩, step13284⟩, True.intro⟩, step13285⟩, step13286⟩, step13287⟩, True.intro⟩, step13288⟩, True.intro⟩
  decide +kernel

end Pure13L101
