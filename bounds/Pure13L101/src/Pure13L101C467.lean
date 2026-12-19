import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6068 : Forces 13 101 7 [1,0,5,0,0,0,0,0,2,0,3,4] [6] Required := by
  refine priced 18 [(1,p 0xc98a4994d344f1483162882),(1,p 0xc98a4934d13cd1083122082),(1,p 0x62944d13cd14840e1882)] ?_
  decide +kernel

theorem step6069 : Forces 13 101 7 [1,6,5,0,0,0,0,0,2,0,3,4] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step6070 : Forces 13 101 7 [1,0,5,6,0,0,0,0,2,0,3,4] [] Required := by
  refine priced 10000 [(493,p 0x64c524ca699e394818a3162882),(132,p 0x64c524aa699e394818a3162882),(33,p 0x64c524aa699e314818a3162882),(164,p 0x64c524aa699e314814a3122082),(296,p 0x64c524aa699a314814a3122082),(198,p 0x3262924d344d18a4122082),(197,p 0x113cd14a50e1882),(658,p 0x39ce)] ?_
  decide +kernel

theorem step28515 : Forces 13 101 9 [1,0,5,0,6,0,0,0,2,0,3,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step113710 : Forces 13 101 11 [1,8,5,0,6,0,0,0,2,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step113711 : Forces 13 101 11 [1,8,5,10,6,0,0,0,2,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step181547 : Forces 13 101 12 [1,8,5,0,6,10,0,0,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step181548 : Forces 13 101 12 [1,8,5,11,6,10,0,0,2,0,3,4] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step269409 : Forces 13 101 13 [1,8,5,0,6,10,11,0,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269410 : Forces 13 101 13 [1,8,5,12,6,10,11,0,2,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step269411 : Forces 13 101 13 [1,8,5,0,6,10,11,12,2,0,3,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step269412 : Forces 13 101 13 [1,8,5,0,6,10,11,0,2,12,3,4] [] Required := by
  refine collision 5 7 8 12 21 ?_
  decide +kernel

theorem step181549 : Forces 13 101 12 [1,8,5,0,6,10,11,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step269409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269410⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269411⟩, True.intro⟩, step269412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181550 : Forces 13 101 12 [1,8,5,0,6,10,0,11,2,0,3,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step181551 : Forces 13 101 12 [1,8,5,0,6,10,0,0,2,11,3,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step113712 : Forces 13 101 11 [1,8,5,0,6,10,0,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step181547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181548⟩, True.intro⟩, True.intro⟩, step181549⟩, step181550⟩, True.intro⟩, step181551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181552 : Forces 13 101 12 [1,8,5,0,6,0,10,0,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step181553 : Forces 13 101 12 [1,8,5,11,6,0,10,0,2,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step269413 : Forces 13 101 13 [1,8,5,0,6,11,10,0,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269414 : Forces 13 101 13 [1,8,5,12,6,11,10,0,2,0,3,4] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step269415 : Forces 13 101 13 [1,8,5,0,6,11,10,12,2,0,3,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step269416 : Forces 13 101 13 [1,8,5,0,6,11,10,0,2,12,3,4] [] Required := by
  refine collision 5 7 8 12 21 ?_
  decide +kernel

theorem step181554 : Forces 13 101 12 [1,8,5,0,6,11,10,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step269413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269414⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269415⟩, True.intro⟩, step269416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181555 : Forces 13 101 12 [1,8,5,0,6,0,10,11,2,0,3,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step181556 : Forces 13 101 12 [1,8,5,0,6,0,10,0,2,11,3,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step113713 : Forces 13 101 11 [1,8,5,0,6,0,10,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step181552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181553⟩, True.intro⟩, step181554⟩, True.intro⟩, step181555⟩, True.intro⟩, step181556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113714 : Forces 13 101 11 [1,8,5,0,6,0,0,10,2,0,3,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c731468a41852082902),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step113715 : Forces 13 101 11 [1,8,5,0,6,0,0,0,2,10,3,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step60983 : Forces 13 101 10 [1,8,5,0,6,0,0,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step113710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113711⟩, True.intro⟩, step113712⟩, step113713⟩, step113714⟩, True.intro⟩, step113715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28516 : Forces 13 101 9 [1,8,5,0,6,0,0,0,2,0,3,4] [] Required := by
  refine advance 0 2 ?_ step60983
  decide +kernel

theorem step28517 : Forces 13 101 9 [1,0,5,8,6,0,0,0,2,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x193149329a6418a1cc4162882),(1,p 0x193149269a2398a18c4122082),(1,p 0x18a51344f18c50e1882)] ?_
  decide +kernel

theorem step60984 : Forces 13 101 10 [1,0,5,0,6,8,0,0,2,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step60985 : Forces 13 101 10 [1,9,5,0,6,8,0,0,2,0,3,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step60986 : Forces 13 101 10 [1,0,5,9,6,8,0,0,2,0,3,4] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step60987 : Forces 13 101 10 [1,0,5,0,6,8,9,0,2,0,3,4] [] Required := by
  refine priced 10002 [(247,p 0x19314932620e250612828f18831a3082),(123,p 0x193149324a0e250612828f18831a3082),(247,p 0x193149324a0e250612828f1883162882),(618,p 0x64c524992838b14830e1882)] ?_
  decide +kernel

theorem step60988 : Forces 13 101 10 [1,0,5,0,6,8,0,9,2,0,3,4] [] Required := by
  refine priced 10 [(1,p 0x19314918a41524e612728d1883162882)] ?_
  decide +kernel

theorem step60989 : Forces 13 101 10 [1,0,5,0,6,8,0,0,2,9,3,4] [] Required := by
  refine collision 4 6 8 11 14 ?_
  decide +kernel

theorem step28518 : Forces 13 101 9 [1,0,5,0,6,8,0,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step60984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step60985⟩, True.intro⟩, step60986⟩, True.intro⟩, True.intro⟩, step60987⟩, step60988⟩, True.intro⟩, step60989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28519 : Forces 13 101 9 [1,0,5,0,6,0,8,0,2,0,3,4] [] Required := by
  refine priced 10001 [(625,p 0x32629264a41c992628f1883162882),(417,p 0x3262924c941c78e628b1483122082),(208,p 0x3262924c941c78e628b10830e1882),(625,p 0x18c60a1082)] ?_
  decide +kernel

theorem step28520 : Forces 13 101 9 [1,0,5,0,6,0,0,8,2,0,3,4] [] Required := by
  refine priced 164 [(2,p 0x326292314832a9262911883162882),(2,p 0x326292314832a92628d1883162882),(2,p 0x32629231482e992628d1883162882),(10,p 0x326292314826990628d1883162882),(3,p 0x44d18c50e1882)] ?_
  decide +kernel

theorem step28521 : Forces 13 101 9 [1,0,5,0,6,0,0,0,2,8,3,4] [] Required := by
  refine priced 18 [(1,p 0xca6990628f1483162882),(1,p 0x9a688e628d1083122082),(1,p 0x2689e318a14840e1882)] ?_
  decide +kernel

theorem step13060 : Forces 13 101 8 [1,0,5,0,6,0,0,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step28515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step28516⟩, True.intro⟩, step28517⟩, True.intro⟩, step28518⟩, step28519⟩, step28520⟩, True.intro⟩, step28521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6071 : Forces 13 101 7 [1,0,5,0,6,0,0,0,2,0,3,4] [] Required := by
  refine advance 10 12 ?_ step13060
  decide +kernel

theorem step28522 : Forces 13 101 9 [1,0,5,0,0,6,0,0,2,0,3,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step113716 : Forces 13 101 11 [1,8,5,0,0,6,0,0,2,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step113717 : Forces 13 101 11 [1,8,5,10,0,6,0,0,2,0,3,4] [] Required := by
  refine priced 10000 [(833,p 0x1931492e992730f18a40c51852882942),(417,p 0x64c524ba649cc3c62902946)] ?_
  decide +kernel

theorem step181557 : Forces 13 101 12 [1,8,5,0,10,6,0,0,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step181558 : Forces 13 101 12 [1,8,5,11,10,6,0,0,2,0,3,4] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step269417 : Forces 13 101 13 [1,8,5,0,10,6,11,0,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269418 : Forces 13 101 13 [1,8,5,12,10,6,11,0,2,0,3,4] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step269419 : Forces 13 101 13 [1,8,5,0,10,6,11,12,2,0,3,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step269420 : Forces 13 101 13 [1,8,5,0,10,6,11,0,2,12,3,4] [] Required := by
  refine collision 5 7 8 11 17 ?_
  decide +kernel

theorem step181559 : Forces 13 101 12 [1,8,5,0,10,6,11,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step269417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269418⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269419⟩, True.intro⟩, step269420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181560 : Forces 13 101 12 [1,8,5,0,10,6,0,11,2,0,3,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step181561 : Forces 13 101 12 [1,8,5,0,10,6,0,0,2,11,3,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step113718 : Forces 13 101 11 [1,8,5,0,10,6,0,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step181557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181558⟩, True.intro⟩, True.intro⟩, step181559⟩, step181560⟩, True.intro⟩, step181561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113719 : Forces 13 101 11 [1,8,5,0,0,6,10,0,2,0,3,4] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e68a41842082102)] ?_
  decide +kernel

theorem step113720 : Forces 13 101 11 [1,8,5,0,0,6,0,10,2,0,3,4] [] Required := by
  refine priced 8 [(1,p 0x19314916a41324e61e68a41842082102),(1,p 0x1ce7162108)] ?_
  decide +kernel

theorem step113721 : Forces 13 101 11 [1,8,5,0,0,6,0,0,2,10,3,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step60990 : Forces 13 101 10 [1,8,5,0,0,6,0,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step113716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113717⟩, step113718⟩, True.intro⟩, step113719⟩, step113720⟩, True.intro⟩, step113721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28523 : Forces 13 101 9 [1,8,5,0,0,6,0,0,2,0,3,4] [] Required := by
  refine advance 0 2 ?_ step60990
  decide +kernel

theorem step28524 : Forces 13 101 9 [1,0,5,8,0,6,0,0,2,0,3,4] [] Required := by
  refine priced 7 [(1,p 0x32629255324e61e314818a3122082)] ?_
  decide +kernel

theorem step60991 : Forces 13 101 10 [1,0,5,0,8,6,0,0,2,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step60992 : Forces 13 101 10 [1,9,5,0,8,6,0,0,2,0,3,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step60993 : Forces 13 101 10 [1,0,5,9,8,6,0,0,2,0,3,4] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step60994 : Forces 13 101 10 [1,0,5,0,8,6,9,0,2,0,3,4] [] Required := by
  refine priced 17 [(1,p 0x193149325a0e250612828f1c831a3082),(1,p 0x64c524992838b10830e1882)] ?_
  decide +kernel

theorem step60995 : Forces 13 101 10 [1,0,5,0,8,6,0,9,2,0,3,4] [] Required := by
  refine priced 10 [(1,p 0x19314918a41524e612728d1883162882)] ?_
  decide +kernel

theorem step60996 : Forces 13 101 10 [1,0,5,0,8,6,0,0,2,9,3,4] [] Required := by
  refine collision 4 6 8 11 14 ?_
  decide +kernel

theorem step28525 : Forces 13 101 9 [1,0,5,0,8,6,0,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step60991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step60992⟩, True.intro⟩, step60993⟩, True.intro⟩, True.intro⟩, step60994⟩, step60995⟩, True.intro⟩, step60996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28526 : Forces 13 101 9 [1,0,5,0,0,6,8,0,2,0,3,4] [] Required := by
  refine priced 10003 [(1429,p 0x32629254941c4a0c3cd1483122082),(714,p 0x14a50a1082)] ?_
  decide +kernel

theorem step28527 : Forces 13 101 9 [1,0,5,0,0,6,0,8,2,0,3,4] [] Required := by
  refine priced 10000 [(1111,p 0x32629231482649cc44d1883122082),(556,p 0x41ce2c910830e1882)] ?_
  decide +kernel

theorem step28528 : Forces 13 101 9 [1,0,5,0,0,6,0,0,2,8,3,4] [] Required := by
  refine priced 18 [(1,p 0xca649cc44f1483162882),(1,p 0x9a641cc3cd1083122082),(1,p 0x2688e730d14840e1882)] ?_
  decide +kernel

theorem step13061 : Forces 13 101 8 [1,0,5,0,0,6,0,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step28522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step28523⟩, True.intro⟩, step28524⟩, step28525⟩, True.intro⟩, step28526⟩, step28527⟩, True.intro⟩, step28528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6072 : Forces 13 101 7 [1,0,5,0,0,6,0,0,2,0,3,4] [] Required := by
  refine advance 10 12 ?_ step13061
  decide +kernel

theorem step6073 : Forces 13 101 7 [1,0,5,0,0,0,6,0,2,0,3,4] [] Required := by
  refine priced 10002 [(133,p 0x64c524c9683934cf1c83162882),(221,p 0x64c524c9683934cf1883162882),(354,p 0x64c52499283933cb1483122082),(619,p 0x64c52499283913cb1483122082),(45,p 0x64c524992838f3cb10830e1882),(575,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step6074 : Forces 13 101 7 [1,0,5,0,0,0,0,6,2,0,3,4] [] Required := by
  refine priced 9999 [(648,p 0x64c52462904d34cd1883162882),(185,p 0x64c52462904d344d1483122082),(278,p 0x64c52462904d334b1483122082),(46,p 0x44d2c910830e1882),(417,p 0x1134b10840e1882),(46,p 0x22318c10840e1882)] ?_
  decide +kernel

theorem step6075 : Forces 13 101 7 [1,0,5,0,0,0,0,0,2,6,3,4] [] Required := by
  refine priced 18 [(1,p 0x194d344f1483162882),(1,p 0x134d13cd1083122082),(1,p 0x4d13cd14840e1882)] ?_
  decide +kernel

theorem step2349 : Forces 13 101 6 [1,0,5,0,0,0,0,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step6068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6069⟩, True.intro⟩, step6070⟩, step6071⟩, step6072⟩, step6073⟩, step6074⟩, True.intro⟩, step6075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2350 : Forces 13 101 6 [1,0,0,5,0,0,0,0,2,0,3,4] [] Required := by
  refine priced 10000 [(149,p 0xc98a4995d33c72906962882),(299,p 0xc98a4974d33c72906962882),(149,p 0xc98a4974d33c72905962882),(597,p 0xc98a4974d33c72905922082),(149,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step6076 : Forces 13 101 7 [1,0,0,0,5,0,0,0,2,0,3,4] [6] Required := by
  refine priced 18 [(1,p 0xc98a4994d320c51e5962882),(1,p 0xc98a4934d11cc51a4922082),(1,p 0x18a51344f18c51638e1882)] ?_
  decide +kernel

theorem step6077 : Forces 13 101 7 [1,6,0,0,5,0,0,0,2,0,3,4] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step28529 : Forces 13 101 9 [1,0,6,0,5,0,0,0,2,0,3,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step113722 : Forces 13 101 11 [1,8,6,0,5,0,0,0,2,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step113723 : Forces 13 101 11 [1,8,6,10,5,0,0,0,2,0,3,4] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step113724 : Forces 13 101 11 [1,8,6,0,5,10,0,0,2,0,3,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step181562 : Forces 13 101 12 [1,8,6,0,5,0,10,0,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step181563 : Forces 13 101 12 [1,8,6,11,5,0,10,0,2,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step269421 : Forces 13 101 13 [1,8,6,0,5,11,10,0,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269422 : Forces 13 101 13 [1,8,6,12,5,11,10,0,2,0,3,4] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step269423 : Forces 13 101 13 [1,8,6,0,5,11,10,12,2,0,3,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step269424 : Forces 13 101 13 [1,8,6,0,5,11,10,0,2,12,3,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step181564 : Forces 13 101 12 [1,8,6,0,5,11,10,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step269421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269422⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269423⟩, True.intro⟩, step269424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181565 : Forces 13 101 12 [1,8,6,0,5,0,10,11,2,0,3,4] [] Required := by
  refine priced 42 [(1,p 0xc98a48c520628e4c931478c41852082902),(2,p 0xc98a48c520528e4c931478c41852082902),(1,p 0xc98a48c520528e4c931468a41852082902)] ?_
  decide +kernel

theorem step181566 : Forces 13 101 12 [1,8,6,0,5,0,10,0,2,11,3,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step113725 : Forces 13 101 11 [1,8,6,0,5,0,10,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step181562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181563⟩, True.intro⟩, step181564⟩, True.intro⟩, step181565⟩, True.intro⟩, step181566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113726 : Forces 13 101 11 [1,8,6,0,5,0,0,10,2,0,3,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c731468a41852082902),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step113727 : Forces 13 101 11 [1,8,6,0,5,0,0,0,2,10,3,4] [] Required := by
  refine collision 0 3 8 11 15 ?_
  decide +kernel

theorem step60997 : Forces 13 101 10 [1,8,6,0,5,0,0,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step113722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113723⟩, True.intro⟩, step113724⟩, step113725⟩, step113726⟩, True.intro⟩, step113727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28530 : Forces 13 101 9 [1,8,6,0,5,0,0,0,2,0,3,4] [] Required := by
  refine advance 0 2 ?_ step60997
  decide +kernel

theorem step28531 : Forces 13 101 9 [1,0,6,8,5,0,0,0,2,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x193149329a6418a1cc4162882),(1,p 0x193149269a2398a18c4122082),(1,p 0x18a51344f18c50e1882)] ?_
  decide +kernel

theorem step28532 : Forces 13 101 9 [1,0,6,0,5,8,0,0,2,0,3,4] [] Required := by
  refine priced 10001 [(667,p 0x32629265324e612728f1883162882),(333,p 0x3262924d31ce60e728d14830e1882),(333,p 0x3262924d31ce60e728b10830e1882)] ?_
  decide +kernel

theorem step28533 : Forces 13 101 9 [1,0,6,0,5,0,8,0,2,0,3,4] [] Required := by
  refine priced 10001 [(625,p 0x32629264a41c992628f1883162882),(417,p 0x3262924c941c78e628b1483122082),(208,p 0x3262924c941c78e628b10830e1882),(625,p 0x18c60a1082)] ?_
  decide +kernel

theorem step28534 : Forces 13 101 9 [1,0,6,0,5,0,0,8,2,0,3,4] [] Required := by
  refine priced 164 [(2,p 0x326292314832a9262911883162882),(2,p 0x326292314832a92628d1883162882),(2,p 0x32629231482e992628d1883162882),(10,p 0x326292314826990628d1883162882),(3,p 0x44d18c50e1882)] ?_
  decide +kernel

theorem step28535 : Forces 13 101 9 [1,0,6,0,5,0,0,0,2,8,3,4] [] Required := by
  refine priced 18 [(1,p 0xca6990628f1483162882),(1,p 0x9a688e628d1083122082),(1,p 0x2689e318a14840e1882)] ?_
  decide +kernel

theorem step13062 : Forces 13 101 8 [1,0,6,0,5,0,0,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step28529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step28530⟩, True.intro⟩, step28531⟩, True.intro⟩, step28532⟩, step28533⟩, step28534⟩, True.intro⟩, step28535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6078 : Forces 13 101 7 [1,0,6,0,5,0,0,0,2,0,3,4] [] Required := by
  refine advance 10 12 ?_ step13062
  decide +kernel

theorem step6079 : Forces 13 101 7 [1,0,0,6,5,0,0,0,2,0,3,4] [] Required := by
  refine priced 20 [(2,p 0x64c524caa98e62873106962882),(1,p 0x3cd18c50a1082),(1,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step6080 : Forces 13 101 7 [1,0,0,0,5,6,0,0,2,0,3,4] [] Required := by
  refine priced 10001 [(667,p 0x64c524ca649cc24e51e6962882),(666,p 0x64c5249a639cc1ce51a48e1882),(667,p 0x38a1082),(333,p 0xa1082)] ?_
  decide +kernel

theorem step6081 : Forces 13 101 7 [1,0,0,0,5,0,6,0,2,0,3,4] [] Required := by
  refine priced 16 [(1,p 0x64c524c94839324c51e6962882),(1,p 0x64c524992838f1cc51a58e1882),(1,p 0x38a1082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step6082 : Forces 13 101 7 [1,0,0,0,5,0,0,6,2,0,3,4] [] Required := by
  refine priced 40 [(1,p 0x64c524629065524c51e6962882),(2,p 0x64c52462904d324c51a6962882),(1,p 0x64c52462904d320c51a5962882)] ?_
  decide +kernel

theorem step6083 : Forces 13 101 7 [1,0,0,0,5,0,0,0,2,6,3,4] [] Required := by
  refine priced 18 [(1,p 0x194d320c51e5962882),(1,p 0x134d11cc51a4922082),(1,p 0x1344f18c51638e1882)] ?_
  decide +kernel

theorem step2351 : Forces 13 101 6 [1,0,0,0,5,0,0,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step6076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6077⟩, step6078⟩, step6079⟩, True.intro⟩, step6080⟩, step6081⟩, step6082⟩, True.intro⟩, step6083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6084 : Forces 13 101 7 [1,0,0,0,0,5,0,0,2,0,3,4] [6] Required := by
  refine priced 18 [(1,p 0xc98a4994c939889e5962882),(1,p 0xc98a4934c839879a4922082),(1,p 0x18a51344739869638e1882)] ?_
  decide +kernel

theorem step6085 : Forces 13 101 7 [1,6,0,0,0,5,0,0,2,0,3,4] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step28536 : Forces 13 101 9 [1,0,6,0,0,5,0,0,2,0,3,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step113728 : Forces 13 101 11 [1,8,6,0,0,5,0,0,2,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step113729 : Forces 13 101 11 [1,8,6,10,0,5,0,0,2,0,3,4] [] Required := by
  refine priced 10000 [(833,p 0x1931492e992730f18a40c51852882942),(417,p 0x64c524ba649cc3c62902946)] ?_
  decide +kernel

theorem step113730 : Forces 13 101 11 [1,8,6,0,10,5,0,0,2,0,3,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step113731 : Forces 13 101 11 [1,8,6,0,0,5,10,0,2,0,3,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step113732 : Forces 13 101 11 [1,8,6,0,0,5,0,10,2,0,3,4] [] Required := by
  refine priced 8 [(1,p 0x19314916a41324e61e68a41842082102),(1,p 0x1ce7162108)] ?_
  decide +kernel

theorem step113733 : Forces 13 101 11 [1,8,6,0,0,5,0,0,2,10,3,4] [] Required := by
  refine collision 0 3 8 11 15 ?_
  decide +kernel

theorem step60998 : Forces 13 101 10 [1,8,6,0,0,5,0,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step113728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113729⟩, step113730⟩, True.intro⟩, step113731⟩, step113732⟩, True.intro⟩, step113733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28537 : Forces 13 101 9 [1,8,6,0,0,5,0,0,2,0,3,4] [] Required := by
  refine advance 0 2 ?_ step60998
  decide +kernel

theorem step28538 : Forces 13 101 9 [1,0,6,8,0,5,0,0,2,0,3,4] [] Required := by
  refine priced 10002 [(238,p 0x32629265324e61e394818a31a3082),(238,p 0x32629265324e61e314818a3122082),(714,p 0x3262924d324e61e314814a3122082),(239,p 0x3262924d324e61a314814a3122082)] ?_
  decide +kernel

theorem step60999 : Forces 13 101 10 [1,0,6,0,8,5,0,0,2,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step181567 : Forces 13 101 12 [1,9,6,0,8,5,0,0,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step181568 : Forces 13 101 12 [1,9,6,11,8,5,0,0,2,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step181569 : Forces 13 101 12 [1,9,6,0,8,5,11,0,2,0,3,4] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step181570 : Forces 13 101 12 [1,9,6,0,8,5,0,11,2,0,3,4] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step181571 : Forces 13 101 12 [1,9,6,0,8,5,0,0,2,11,3,4] [] Required := by
  refine collision 0 3 8 11 16 ?_
  decide +kernel

theorem step113734 : Forces 13 101 11 [1,9,6,0,8,5,0,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step181567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181568⟩, True.intro⟩, True.intro⟩, step181569⟩, step181570⟩, True.intro⟩, step181571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61000 : Forces 13 101 10 [1,9,6,0,8,5,0,0,2,0,3,4] [] Required := by
  refine advance 0 2 ?_ step113734
  decide +kernel

theorem step61001 : Forces 13 101 10 [1,0,6,9,8,5,0,0,2,0,3,4] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step61002 : Forces 13 101 10 [1,0,6,0,8,5,9,0,2,0,3,4] [] Required := by
  refine priced 17 [(1,p 0x193149325a0e250612828f1c831a3082),(1,p 0x64c524992838b10830e1882)] ?_
  decide +kernel

theorem step61003 : Forces 13 101 10 [1,0,6,0,8,5,0,9,2,0,3,4] [] Required := by
  refine priced 10 [(1,p 0x19314918a41524e612728d1883162882)] ?_
  decide +kernel

theorem step61004 : Forces 13 101 10 [1,0,6,0,8,5,0,0,2,9,3,4] [] Required := by
  refine priced 18 [(1,p 0x65324e610728f1483162882),(1,p 0x4d320e60e728d1083122082),(1,p 0x9a239cc14840e1882)] ?_
  decide +kernel

theorem step28539 : Forces 13 101 9 [1,0,6,0,8,5,0,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step60999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step61000⟩, True.intro⟩, step61001⟩, True.intro⟩, True.intro⟩, step61002⟩, step61003⟩, True.intro⟩, step61004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28540 : Forces 13 101 9 [1,0,6,0,0,5,8,0,2,0,3,4] [] Required := by
  refine priced 10003 [(1429,p 0x32629254941c4a0c3cd1483122082),(714,p 0x14a50a1082)] ?_
  decide +kernel

theorem step28541 : Forces 13 101 9 [1,0,6,0,0,5,0,8,2,0,3,4] [] Required := by
  refine priced 10000 [(1111,p 0x32629231482649cc44d1883122082),(556,p 0x41ce2c910830e1882)] ?_
  decide +kernel

theorem step28542 : Forces 13 101 9 [1,0,6,0,0,5,0,0,2,8,3,4] [] Required := by
  refine priced 18 [(1,p 0xca649cc44f1483162882),(1,p 0x9a641cc3cd1083122082),(1,p 0x2688e730d14840e1882)] ?_
  decide +kernel

theorem step13063 : Forces 13 101 8 [1,0,6,0,0,5,0,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step28536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step28537⟩, True.intro⟩, step28538⟩, step28539⟩, True.intro⟩, step28540⟩, step28541⟩, True.intro⟩, step28542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6086 : Forces 13 101 7 [1,0,6,0,0,5,0,0,2,0,3,4] [] Required := by
  refine advance 10 12 ?_ step13063
  decide +kernel

theorem step6087 : Forces 13 101 7 [1,0,0,6,0,5,0,0,2,0,3,4] [] Required := by
  refine priced 10004 [(55,p 0x64c524caa49cc4c72906962882),(361,p 0x64c524ca649cc3c72906962882),(221,p 0x64c524ba649cc3c72905922082),(388,p 0x64c524aa649cc3c72905922082),(222,p 0x64c524aa649cc3c62905922082),(27,p 0x64c52499e39cc3c629038a1082),(817,p 0xa1082)] ?_
  decide +kernel

theorem step6088 : Forces 13 101 7 [1,0,0,0,6,5,0,0,2,0,3,4] [] Required := by
  refine priced 10001 [(667,p 0x64c524ca649cc24e51e6962882),(666,p 0x64c5249a639cc1ce51a48e1882),(667,p 0x38a1082),(333,p 0xa1082)] ?_
  decide +kernel

theorem step6089 : Forces 13 101 7 [1,0,0,0,0,5,6,0,2,0,3,4] [] Required := by
  refine priced 10002 [(1000,p 0x64c524992838941879e5922082),(667,p 0x64c524992838941879648e1882),(333,p 0x529438a1082),(333,p 0xa1082)] ?_
  decide +kernel

theorem step6090 : Forces 13 101 7 [1,0,0,0,0,5,0,6,2,0,3,4] [] Required := by
  refine priced 10003 [(526,p 0x64c524629054939899a6962882),(527,p 0x64c52462904c939899a5922082),(1052,p 0x1238a1082)] ?_
  decide +kernel

theorem step6091 : Forces 13 101 7 [1,0,0,0,0,5,0,0,2,6,3,4] [] Required := by
  refine priced 18 [(1,p 0x194c939889e5962882),(1,p 0x134c839879a4922082),(1,p 0x1344739869638e1882)] ?_
  decide +kernel

theorem step2352 : Forces 13 101 6 [1,0,0,0,0,5,0,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step6084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6085⟩, step6086⟩, step6087⟩, step6088⟩, True.intro⟩, step6089⟩, step6090⟩, True.intro⟩, step6091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6092 : Forces 13 101 7 [1,0,0,0,0,0,5,0,2,0,3,4] [6] Required := by
  refine priced 18 [(1,p 0xc98a49925072689e5962882),(1,p 0xc98a49325072279a4922082),(1,p 0x18a51321071e69638e1882)] ?_
  decide +kernel

theorem step6093 : Forces 13 101 7 [1,6,0,0,0,0,5,0,2,0,3,4] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step6094 : Forces 13 101 7 [1,0,6,0,0,0,5,0,2,0,3,4] [] Required := by
  refine priced 10002 [(133,p 0x64c524c9683934cf1c83162882),(221,p 0x64c524c9683934cf1883162882),(354,p 0x64c52499283933cb1483122082),(619,p 0x64c52499283913cb1483122082),(45,p 0x64c524992838f3cb10830e1882),(575,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step6095 : Forces 13 101 7 [1,0,0,6,0,0,5,0,2,0,3,4] [] Required := by
  refine priced 16 [(1,p 0x64c524a9483933c72905962882),(1,p 0x64c524a9483933c72905922082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step28543 : Forces 13 101 9 [1,0,0,0,6,0,5,0,2,0,3,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step113735 : Forces 13 101 11 [1,8,0,0,6,0,5,0,2,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step181572 : Forces 13 101 12 [1,8,10,0,6,0,5,0,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step181573 : Forces 13 101 12 [1,8,10,11,6,0,5,0,2,0,3,4] [] Required := by
  refine priced 10004 [(385,p 0x32629264c41c99262873103986),(769,p 0x1931492a4a0e4473143988)] ?_
  decide +kernel

theorem step269425 : Forces 13 101 13 [1,8,10,0,6,11,5,0,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269426 : Forces 13 101 13 [1,8,10,12,6,11,5,0,2,0,3,4] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step269427 : Forces 13 101 13 [1,8,10,0,6,11,5,12,2,0,3,4] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step269428 : Forces 13 101 13 [1,8,10,0,6,11,5,0,2,12,3,4] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step181574 : Forces 13 101 12 [1,8,10,0,6,11,5,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step269425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269426⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269427⟩, True.intro⟩, step269428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181575 : Forces 13 101 12 [1,8,10,0,6,0,5,11,2,0,3,4] [] Required := by
  refine collision 1 3 6 9 18 ?_
  decide +kernel

theorem step181576 : Forces 13 101 12 [1,8,10,0,6,0,5,0,2,11,3,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step113736 : Forces 13 101 11 [1,8,10,0,6,0,5,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step181572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181573⟩, True.intro⟩, step181574⟩, True.intro⟩, step181575⟩, True.intro⟩, step181576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113737 : Forces 13 101 11 [1,8,0,10,6,0,5,0,2,0,3,4] [] Required := by
  refine priced 10001 [(417,p 0x193149325a0e4c9314398834518828c2),(416,p 0x1931492a4a0e4c731439882c418820c2),(417,p 0x193149264a0e3c731431882c418820c2)] ?_
  decide +kernel

theorem step113738 : Forces 13 101 11 [1,8,0,0,6,10,5,0,2,0,3,4] [] Required := by
  refine priced 17 [(1,p 0x193149325a0e250612828f3c518828c2),(1,p 0x64c524992838d2c318818c2)] ?_
  decide +kernel

theorem step113739 : Forces 13 101 11 [1,8,0,0,6,0,5,10,2,0,3,4] [] Required := by
  refine priced 41 [(1,p 0x19314918a40c51ca92628f2c518828c2),(3,p 0xc98a48c520990628f2c518828c2),(1,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step113740 : Forces 13 101 11 [1,8,0,0,6,0,5,0,2,10,3,4] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step61005 : Forces 13 101 10 [1,8,0,0,6,0,5,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step113735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113736⟩, step113737⟩, True.intro⟩, step113738⟩, True.intro⟩, step113739⟩, True.intro⟩, step113740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28544 : Forces 13 101 9 [1,8,0,0,6,0,5,0,2,0,3,4] [] Required := by
  refine advance 0 2 ?_ step61005
  decide +kernel

theorem step28545 : Forces 13 101 9 [1,0,8,0,6,0,5,0,2,0,3,4] [] Required := by
  refine priced 10001 [(625,p 0x32629264a41c992628f1883162882),(417,p 0x3262924c941c78e628b1483122082),(208,p 0x3262924c941c78e628b10830e1882),(625,p 0x18c60a1082)] ?_
  decide +kernel

theorem step28546 : Forces 13 101 9 [1,0,0,8,6,0,5,0,2,0,3,4] [] Required := by
  refine priced 10001 [(155,p 0x32629264c41ca9262873107962882),(260,p 0x32629264b41c99262873107962882),(155,p 0x32629264b41c99262873106962882),(259,p 0x3262924c941c78e62873105962882),(52,p 0x3262924c941c78e628731058e1882),(259,p 0x3262924c941c78e628631058e1882)] ?_
  decide +kernel

theorem step28547 : Forces 13 101 9 [1,0,0,0,6,8,5,0,2,0,3,4] [] Required := by
  refine priced 10004 [(278,p 0x32629264c41c520c25051e79a3082),(278,p 0x32629264b41c4a0c25051e7962882),(555,p 0xc98a49325071a58e1882),(556,p 0x38a1082)] ?_
  decide +kernel

theorem step28548 : Forces 13 101 9 [1,0,0,0,6,0,5,8,2,0,3,4] [] Required := by
  refine priced 9996 [(172,p 0x326292314818a39524c51e5962882),(690,p 0x19314918a41320c51e5962882),(172,p 0x19314918a41320c51e5922082),(115,p 0x3c631438a1082)] ?_
  decide +kernel

theorem step28549 : Forces 13 101 9 [1,0,0,0,6,0,5,0,2,8,3,4] [] Required := by
  refine priced 18 [(1,p 0xc92839320c51e5962882),(1,p 0x99283911cc51a4922082),(1,p 0x990838f18c51638e1882)] ?_
  decide +kernel

theorem step13064 : Forces 13 101 8 [1,0,0,0,6,0,5,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step28543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step28544⟩, step28545⟩, step28546⟩, True.intro⟩, step28547⟩, True.intro⟩, step28548⟩, True.intro⟩, step28549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6096 : Forces 13 101 7 [1,0,0,0,6,0,5,0,2,0,3,4] [] Required := by
  refine advance 10 12 ?_ step13064
  decide +kernel

theorem step6097 : Forces 13 101 7 [1,0,0,0,0,6,5,0,2,0,3,4] [] Required := by
  refine priced 10002 [(1000,p 0x64c524992838941879e5922082),(667,p 0x64c524992838941879648e1882),(333,p 0x529438a1082),(333,p 0xa1082)] ?_
  decide +kernel

theorem step6098 : Forces 13 101 7 [1,0,0,0,0,0,5,6,2,0,3,4] [] Required := by
  refine priced 10004 [(186,p 0x64c52462903147329a67962882),(143,p 0x64c524629031472689e5962882),(414,p 0x32629231482689e5962882),(143,p 0x3262923148267965922082),(485,p 0x294a1e59248e1882)] ?_
  decide +kernel

theorem step6099 : Forces 13 101 7 [1,0,0,0,0,0,5,0,2,6,3,4] [] Required := by
  refine priced 18 [(1,p 0x1925072689e5962882),(1,p 0x1325072279a4922082),(1,p 0x1321071e69638e1882)] ?_
  decide +kernel

theorem step2353 : Forces 13 101 6 [1,0,0,0,0,0,5,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step6092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6093⟩, step6094⟩, step6095⟩, step6096⟩, step6097⟩, True.intro⟩, step6098⟩, True.intro⟩, step6099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2354 : Forces 13 101 6 [1,0,0,0,0,0,0,5,2,0,3,4] [] Required := by
  refine collision 7 9 10 12 7 ?_
  decide +kernel

theorem step2355 : Forces 13 101 6 [1,0,0,0,0,0,0,0,2,5,3,4] [] Required := by
  refine collision 8 10 10 12 7 ?_
  decide +kernel

end Pure13L101
