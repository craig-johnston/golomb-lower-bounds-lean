import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7850 : Forces 13 101 7 [1,0,4,0,0,0,3,0,0,5,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32c92839344f1483162882),(1,p 0x19316a3299283913cd1083122082),(1,p 0x64c5a89a6420e3cd14840e1882)] ?_
  decide +kernel

theorem step37997 : Forces 13 101 9 [1,6,4,0,0,0,3,0,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a278a41852082902),(1,p 0xc98b5194c941c89e68841842082102),(1,p 0xc98b5134c841c79a2908)] ?_
  decide +kernel

theorem step37998 : Forces 13 101 9 [1,6,4,8,0,0,3,0,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb25a0e55320a41051862883142),(104,p 0x64c5a8cb25a0e5531ca40e51862883142),(48,p 0x64c5a8cb25a0e5511ca40e51862883142),(19,p 0x64c5a8cb25a0e4511ca40e51852882942),(200,p 0x64c5a8cb25a0e45118a40c51852882942),(200,p 0x64c5a8cb2520e45118a40c51852882942),(19,p 0x64c5a8cae520e45118a40c51852882942),(19,p 0x64c5a8cae420e44f18a40a51852882942),(57,p 0x19316a32b9083913c52902946),(38,p 0x19316a32a9083913c52902946),(19,p 0x19316a2aa9083913452902946),(915,p 0x3262d455121071e314a)] ?_
  decide +kernel

theorem step37999 : Forces 13 101 9 [1,6,4,0,8,0,3,0,0,5,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a8caa520e44831458a41852082902),(1,p 0x19316a2a890838f1cc5122106)] ?_
  decide +kernel

theorem step38000 : Forces 13 101 9 [1,6,4,0,0,8,3,0,0,5,0,2] [] Required := by
  refine collision 0 3 5 7 11 ?_
  decide +kernel

theorem step38001 : Forces 13 101 9 [1,6,4,0,0,0,3,8,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 11 ?_
  decide +kernel

theorem step38002 : Forces 13 101 9 [1,6,4,0,0,0,3,0,8,5,0,2] [] Required := by
  refine priced 10002 [(1667,p 0x64c5a862d254941c89e58a41842082102),(1666,p 0x1a294a)] ?_
  decide +kernel

theorem step38003 : Forces 13 101 9 [1,6,4,0,0,0,3,0,0,5,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step17043 : Forces 13 101 8 [1,6,4,0,0,0,3,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step37997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37998⟩, step37999⟩, step38000⟩, True.intro⟩, step38001⟩, step38002⟩, True.intro⟩, step38003⟩, True.intro⟩
  decide +kernel

theorem step7851 : Forces 13 101 7 [1,6,4,0,0,0,3,0,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step17043
  decide +kernel

theorem step7852 : Forces 13 101 7 [1,0,4,6,0,0,3,0,0,5,0,2] [] Required := by
  refine priced 4999 [(104,p 0xc98b51964c41caa2414820a31e3882),(417,p 0xc98b51954941c89e314814a3122082),(208,p 0xc98b5154c841c896294814a3122082)] ?_
  decide +kernel

theorem step17044 : Forces 13 101 8 [1,0,4,0,6,0,3,0,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f1483162882),(1,p 0xc98b5194c941c88e628d1083122082),(1,p 0x3262d44d321071e318a14840e1882)] ?_
  decide +kernel

theorem step17045 : Forces 13 101 8 [1,7,4,0,6,0,3,0,0,5,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a8caa520e44831458a41852082902),(1,p 0x19316a2a890838f1cc5122106)] ?_
  decide +kernel

theorem step17046 : Forces 13 101 8 [1,0,4,7,6,0,3,0,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb25a0e549314418820c31a3082),(104,p 0x64c5a8cb25a0e54931439881cc31a3082),(48,p 0x64c5a8cb25a0e54831439881cc31a3082),(19,p 0x64c5a8cb25a0e44831439881cc3162882),(200,p 0x64c5a8cb25a0e448314318818c3162882),(200,p 0x64c5a8cb2520e448314318818c3162882),(19,p 0x64c5a8cae520e448314318818c3162882),(19,p 0x3262d4657210722398a18c4162882),(57,p 0x19316a32b9083911cc5122082),(38,p 0x19316a32a9083911cc5122082),(19,p 0x19316a2aa90839118c5122082),(915,p 0x19316a2a890838f18c50e1882)] ?_
  decide +kernel

theorem step17047 : Forces 13 101 8 [1,0,4,0,6,7,3,0,0,5,0,2] [] Required := by
  refine priced 10006 [(417,p 0x64c5a8cb2620e310614828f1c831e3882),(833,p 0x19316a2a890838b14830e1882),(417,p 0x3262d455121070e1882)] ?_
  decide +kernel

theorem step38004 : Forces 13 101 9 [1,0,4,0,6,0,3,7,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step38005 : Forces 13 101 9 [1,8,4,0,6,0,3,7,0,5,0,2] [] Required := by
  refine priced 10000 [(1000,p 0x3262d464a4a0524e44831458a41852082902),(286,p 0xc98b515252812939120c5162906),(285,p 0x64c5a8a9294111cc5162106),(858,p 0xc5ac318c)] ?_
  decide +kernel

theorem step38006 : Forces 13 101 9 [1,0,4,8,6,0,3,7,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step38007 : Forces 13 101 9 [1,0,4,0,6,8,3,7,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step38008 : Forces 13 101 9 [1,0,4,0,6,0,3,7,8,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step38009 : Forces 13 101 9 [1,0,4,0,6,0,3,7,0,5,8,2] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step17048 : Forces 13 101 8 [1,0,4,0,6,0,3,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step38004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38005⟩, True.intro⟩, step38006⟩, True.intro⟩, step38007⟩, True.intro⟩, True.intro⟩, step38008⟩, True.intro⟩, step38009⟩, True.intro⟩
  decide +kernel

theorem step17049 : Forces 13 101 8 [1,0,4,0,6,0,3,0,7,5,0,2] [] Required := by
  refine priced 10004 [(36,p 0x64c5a862d264c41ca94628f1c831e3882),(393,p 0x64c5a862d254a41c990628f1c83162882),(1178,p 0x64c5a862d254941c78e628b14830e1882),(107,p 0x18b58f18c50e1882)] ?_
  decide +kernel

theorem step38010 : Forces 13 101 9 [1,0,4,0,6,0,3,0,0,5,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step38011 : Forces 13 101 9 [1,8,4,0,6,0,3,0,0,5,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step38012 : Forces 13 101 9 [1,0,4,8,6,0,3,0,0,5,7,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step38013 : Forces 13 101 9 [1,0,4,0,6,8,3,0,0,5,7,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step140413 : Forces 13 101 11 [1,0,4,0,6,0,3,8,0,5,7,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step140414 : Forces 13 101 11 [1,10,4,0,6,0,3,8,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step140415 : Forces 13 101 11 [1,0,4,10,6,0,3,8,0,5,7,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step140416 : Forces 13 101 11 [1,0,4,0,6,10,3,8,0,5,7,2] [] Required := by
  refine priced 10002 [(625,p 0x326250292712930f1883122082),(938,p 0x14948910830e1882),(1250,p 0x12948910830a1082)] ?_
  decide +kernel

theorem step140417 : Forces 13 101 11 [1,0,4,0,6,0,3,8,10,5,7,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step79856 : Forces 13 101 10 [1,0,4,0,6,0,3,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step140413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step140414⟩, True.intro⟩, step140415⟩, True.intro⟩, step140416⟩, True.intro⟩, True.intro⟩, step140417⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38014 : Forces 13 101 9 [1,0,4,0,6,0,3,8,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step79856
  decide +kernel

theorem step38015 : Forces 13 101 9 [1,0,4,0,6,0,3,0,8,5,7,2] [] Required := by
  refine priced 8 [(1,p 0x54941c78e628b14830e1882),(1,p 0x4c841c78c628b14830e1882)] ?_
  decide +kernel

theorem step17050 : Forces 13 101 8 [1,0,4,0,6,0,3,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step38010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38011⟩, True.intro⟩, step38012⟩, True.intro⟩, step38013⟩, True.intro⟩, step38014⟩, step38015⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7853 : Forces 13 101 7 [1,0,4,0,6,0,3,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step17044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17045⟩, True.intro⟩, step17046⟩, True.intro⟩, step17047⟩, True.intro⟩, step17048⟩, step17049⟩, True.intro⟩, step17050⟩, True.intro⟩
  decide +kernel

theorem step7854 : Forces 13 101 7 [1,0,4,0,0,6,3,0,0,5,0,2] [] Required := by
  refine priced 20 [(1,p 0xc98b51954a41c4a0c3cf1883122082),(1,p 0xc98b51954941c420c3cd1483122082),(2,p 0xc98b51544841c420c3c910830e1882)] ?_
  decide +kernel

theorem step17051 : Forces 13 101 8 [1,0,4,0,0,0,3,6,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f1483162882),(1,p 0xc98b51925281293913cd1083122082),(1,p 0x19316a264a503cd14840e1882)] ?_
  decide +kernel

theorem step17052 : Forces 13 101 8 [1,7,4,0,0,0,3,6,0,5,0,2] [] Required := by
  refine priced 10002 [(278,p 0x64c5a8c94940a49c9a258a41852082902),(555,p 0x64c5a8a94940949c89e58a41842082102),(278,p 0x64c5a8a94940949c89e58841842082102),(556,p 0x64c5a8a92940949c89e58841842082102),(277,p 0x18b5894a46962108),(834,p 0x62d625291a294a),(278,p 0xc5ac294a)] ?_
  decide +kernel

theorem step17053 : Forces 13 101 8 [1,0,4,7,0,0,3,6,0,5,0,2] [] Required := by
  refine priced 10002 [(189,p 0x64c5a8c98940c49cca241481ca3162882),(283,p 0x64c5a8c98940c49c8a239481ca3162882),(94,p 0x64c5a8c94940a49c89a294814a3122082),(943,p 0x3262d45494a089a294814a3122082),(189,p 0x64b5a8318c)] ?_
  decide +kernel

theorem step38016 : Forces 13 101 9 [1,0,4,0,7,0,3,6,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step38017 : Forces 13 101 9 [1,8,4,0,7,0,3,6,0,5,0,2] [] Required := by
  refine collision 0 2 6 8 9 ?_
  decide +kernel

theorem step38018 : Forces 13 101 9 [1,0,4,8,7,0,3,6,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step38019 : Forces 13 101 9 [1,0,4,0,7,8,3,6,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step38020 : Forces 13 101 9 [1,0,4,0,7,0,3,6,8,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step218103 : Forces 13 101 12 [1,0,4,0,7,0,3,6,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step218104 : Forces 13 101 12 [1,11,4,0,7,0,3,6,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step218105 : Forces 13 101 12 [1,0,4,11,7,0,3,6,0,5,8,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step218106 : Forces 13 101 12 [1,0,4,0,7,11,3,6,0,5,8,2] [] Required := by
  refine priced 10 [(1,p 0x19252812938b1483122082),(1,p 0x15252812938b14830e1882)] ?_
  decide +kernel

theorem step218107 : Forces 13 101 12 [1,0,4,0,7,0,3,6,11,5,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step140418 : Forces 13 101 11 [1,0,4,0,7,0,3,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step218103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step218104⟩, True.intro⟩, step218105⟩, True.intro⟩, step218106⟩, True.intro⟩, True.intro⟩, step218107⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79857 : Forces 13 101 10 [1,0,4,0,7,0,3,6,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step140418
  decide +kernel

theorem step38021 : Forces 13 101 9 [1,0,4,0,7,0,3,6,0,5,8,2] [] Required := by
  refine advance 6 8 ?_ step79857
  decide +kernel

theorem step17054 : Forces 13 101 8 [1,0,4,0,7,0,3,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step38016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38017⟩, True.intro⟩, step38018⟩, True.intro⟩, step38019⟩, True.intro⟩, True.intro⟩, step38020⟩, True.intro⟩, step38021⟩, True.intro⟩
  decide +kernel

theorem step17055 : Forces 13 101 8 [1,0,4,0,0,7,3,6,0,5,0,2] [] Required := by
  refine priced 10005 [(323,p 0x64c5a8c98940c49c624c55120831e3882),(161,p 0x64c5a8c98940a49c524c44f1883162882),(564,p 0x19316a2a525034910830e1882),(646,p 0x3262d42c910830e1882)] ?_
  decide +kernel

theorem step17056 : Forces 13 101 8 [1,0,4,0,0,0,3,6,7,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f1483162882),(1,p 0x19316a18b4913cd1083122082),(1,p 0x3262d43cd14840e1882)] ?_
  decide +kernel

theorem step17057 : Forces 13 101 8 [1,0,4,0,0,0,3,6,0,5,7,2] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step7855 : Forces 13 101 7 [1,0,4,0,0,0,3,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step17051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17052⟩, True.intro⟩, step17053⟩, step17054⟩, step17055⟩, True.intro⟩, True.intro⟩, step17056⟩, True.intro⟩, step17057⟩, True.intro⟩
  decide +kernel

theorem step7856 : Forces 13 101 7 [1,0,4,0,0,0,3,0,6,5,0,2] [] Required := by
  refine priced 10007 [(216,p 0xc98b50c5a4c98839554f1c831e3882),(603,p 0xc98b50c5a4a9483913cb1483122082),(345,p 0xc98b50c5a4990838f3cb1483122082),(431,p 0xc98b50b5a4990838f3c910830e1882)] ?_
  decide +kernel

theorem step17058 : Forces 13 101 8 [1,0,4,0,0,0,3,0,0,5,6,2] [7] Required := by
  refine priced 18 [(1,p 0x32c92839344f1483162882),(1,p 0x3299283913cd1083122082),(1,p 0x9a6420e3cd14840e1882)] ?_
  decide +kernel

theorem step17059 : Forces 13 101 8 [1,7,4,0,0,0,3,0,0,5,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step17060 : Forces 13 101 8 [1,0,4,7,0,0,3,0,0,5,6,2] [] Required := by
  refine collision 2 4 9 11 11 ?_
  decide +kernel

theorem step79858 : Forces 13 101 10 [1,0,4,0,7,0,3,0,0,5,6,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step79859 : Forces 13 101 10 [1,9,4,0,7,0,3,0,0,5,6,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step79860 : Forces 13 101 10 [1,0,4,9,7,0,3,0,0,5,6,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step79861 : Forces 13 101 10 [1,0,4,0,7,9,3,0,0,5,6,2] [] Required := by
  refine priced 10003 [(77,p 0xcaa4a0e210610828f1c83162882),(154,p 0xcaa4a0e210610828f1883122082),(77,p 0xca64a0e210610828f1883122082),(923,p 0x653250710830b14830e1882),(77,p 0x653210710830b14830e1882),(1000,p 0x551210710830b10830e1882)] ?_
  decide +kernel

theorem step140419 : Forces 13 101 11 [1,0,4,0,7,0,3,9,0,5,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step140420 : Forces 13 101 11 [1,10,4,0,7,0,3,9,0,5,6,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step140421 : Forces 13 101 11 [1,0,4,10,7,0,3,9,0,5,6,2] [] Required := by
  refine priced 16 [(1,p 0x64c4a0624e44831439881cc3162882),(2,p 0x992940f18c50e1882)] ?_
  decide +kernel

theorem step140422 : Forces 13 101 11 [1,0,4,0,7,10,3,9,0,5,6,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step140423 : Forces 13 101 11 [1,0,4,0,7,0,3,9,10,5,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step79862 : Forces 13 101 10 [1,0,4,0,7,0,3,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step140419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step140420⟩, True.intro⟩, step140421⟩, True.intro⟩, step140422⟩, True.intro⟩, True.intro⟩, step140423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79863 : Forces 13 101 10 [1,0,4,0,7,0,3,0,9,5,6,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step38022 : Forces 13 101 9 [1,0,4,0,7,0,3,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step79858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step79859⟩, True.intro⟩, step79860⟩, True.intro⟩, step79861⟩, True.intro⟩, step79862⟩, step79863⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17061 : Forces 13 101 8 [1,0,4,0,7,0,3,0,0,5,6,2] [] Required := by
  refine advance 10 12 ?_ step38022
  decide +kernel

theorem step17062 : Forces 13 101 8 [1,0,4,0,0,7,3,0,0,5,6,2] [] Required := by
  refine priced 9998 [(319,p 0x1964c41c520c44f1c83162882),(319,p 0x1954941c420c3cf1883122082),(532,p 0x1744841c420c3cb10830e1882),(319,p 0x1544841c420c3c910830e1882),(532,p 0xaa2420e2c910830e1882)] ?_
  decide +kernel

theorem step17063 : Forces 13 101 8 [1,0,4,0,0,0,3,7,0,5,6,2] [] Required := by
  refine priced 16 [(1,p 0x19312818939544f1c83162882),(2,p 0x12948f2c910830e1882)] ?_
  decide +kernel

theorem step17064 : Forces 13 101 8 [1,0,4,0,0,0,3,0,7,5,6,2] [] Required := by
  refine priced 10 [(1,p 0x99283913cb1483122082),(1,p 0x99283913cb14830e1882)] ?_
  decide +kernel

theorem step7857 : Forces 13 101 7 [1,0,4,0,0,0,3,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step17058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17059⟩, True.intro⟩, step17060⟩, step17061⟩, step17062⟩, True.intro⟩, step17063⟩, step17064⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3060 : Forces 13 101 6 [1,0,4,0,0,0,3,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step7850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7851⟩, True.intro⟩, step7852⟩, step7853⟩, step7854⟩, True.intro⟩, step7855⟩, step7856⟩, True.intro⟩, step7857⟩, True.intro⟩
  decide +kernel

theorem step7858 : Forces 13 101 7 [1,0,4,0,0,0,3,0,0,0,5,2] [6] Required := by
  refine priced 18 [(1,p 0xcb2c92839344f1483162882),(1,p 0xcb299283913cd1083122082),(1,p 0x329a6420e3cd14840e1882)] ?_
  decide +kernel

theorem step7859 : Forces 13 101 7 [1,6,4,0,0,0,3,0,0,0,5,2] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step7860 : Forces 13 101 7 [1,0,4,6,0,0,3,0,0,0,5,2] [] Required := by
  refine priced 10005 [(116,p 0x65964c41caa241481ca3162882),(117,p 0x65964c41c9a241481ca3162882),(310,p 0x6594c941c89e394818a3122082),(504,p 0x6594c941c89e294814a3122082),(465,p 0x6554c941c89a294814a3122082),(116,p 0xca6890838f14a50e1882)] ?_
  decide +kernel

theorem step38023 : Forces 13 101 9 [1,0,4,0,6,0,3,0,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step140424 : Forces 13 101 11 [1,8,4,0,6,0,3,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step140425 : Forces 13 101 11 [1,8,4,10,6,0,3,0,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step140426 : Forces 13 101 11 [1,8,4,0,6,10,3,0,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step140427 : Forces 13 101 11 [1,8,4,0,6,0,3,10,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step218108 : Forces 13 101 12 [1,8,4,0,6,0,3,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step218109 : Forces 13 101 12 [1,8,4,11,6,0,3,0,10,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step439798 : Forces 13 101 16 [1,8,4,0,6,11,3,0,10,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step439799 : Forces 13 101 16 [1,8,4,15,6,11,3,0,10,0,5,2] [] Required := by
  refine priced 10000 [(526,p 0x64c524a9283894184a0a),(1053,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step447378 : Forces 13 101 17 [1,8,4,0,6,11,3,15,10,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step447379 : Forces 13 101 17 [1,8,4,16,6,11,3,15,10,0,5,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step450948 : Forces 13 101 20 [1,8,4,0,6,11,3,15,10,16,5,2] [19] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step450949 : Forces 13 101 20 [1,8,4,19,6,11,3,15,10,16,5,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step450722 : Forces 13 101 19 [1,8,4,0,6,11,3,15,10,16,5,2] [] Required := by
  refine splitGap ?_ step450948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450949⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step450039 : Forces 13 101 18 [1,8,4,0,6,11,3,15,10,16,5,2] [] Required := by
  refine advance 6 8 ?_ step450722
  decide +kernel

theorem step447380 : Forces 13 101 17 [1,8,4,0,6,11,3,15,10,16,5,2] [] Required := by
  refine advance 4 6 ?_ step450039
  decide +kernel

theorem step439800 : Forces 13 101 16 [1,8,4,0,6,11,3,15,10,0,5,2] [] Required := by
  refine splitGap ?_ step447378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447379⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439801 : Forces 13 101 16 [1,8,4,0,6,11,3,0,10,15,5,2] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step421341 : Forces 13 101 15 [1,8,4,0,6,11,3,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step439798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439799⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439800⟩, True.intro⟩, step439801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382603 : Forces 13 101 14 [1,8,4,0,6,11,3,0,10,0,5,2] [] Required := by
  refine advance 5 7 ?_ step421341
  decide +kernel

theorem step311251 : Forces 13 101 13 [1,8,4,0,6,11,3,0,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step382603
  decide +kernel

theorem step218110 : Forces 13 101 12 [1,8,4,0,6,11,3,0,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step311251
  decide +kernel

theorem step439802 : Forces 13 101 16 [1,8,4,0,6,0,3,11,10,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step439803 : Forces 13 101 16 [1,8,4,15,6,0,3,11,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step439804 : Forces 13 101 16 [1,8,4,0,6,15,3,11,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step447381 : Forces 13 101 17 [1,8,4,0,6,0,3,11,10,15,5,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step447382 : Forces 13 101 17 [1,8,4,16,6,0,3,11,10,15,5,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step447383 : Forces 13 101 17 [1,8,4,0,6,16,3,11,10,15,5,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step439805 : Forces 13 101 16 [1,8,4,0,6,0,3,11,10,15,5,2] [] Required := by
  refine splitGap ?_ step447381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447382⟩, True.intro⟩, step447383⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421342 : Forces 13 101 15 [1,8,4,0,6,0,3,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step439802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439803⟩, True.intro⟩, step439804⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382604 : Forces 13 101 14 [1,8,4,0,6,0,3,11,10,0,5,2] [] Required := by
  refine advance 6 8 ?_ step421342
  decide +kernel

theorem step311252 : Forces 13 101 13 [1,8,4,0,6,0,3,11,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step382604
  decide +kernel

theorem step218111 : Forces 13 101 12 [1,8,4,0,6,0,3,11,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step311252
  decide +kernel

theorem step218112 : Forces 13 101 12 [1,8,4,0,6,0,3,0,10,11,5,2] [] Required := by
  refine priced 10000 [(833,p 0x264a0e3c731458a41842082102),(1667,p 0x992838f1cc5162106)] ?_
  decide +kernel

theorem step140428 : Forces 13 101 11 [1,8,4,0,6,0,3,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step218108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218109⟩, True.intro⟩, step218110⟩, True.intro⟩, step218111⟩, True.intro⟩, step218112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140429 : Forces 13 101 11 [1,8,4,0,6,0,3,0,0,10,5,2] [] Required := by
  refine priced 8 [(1,p 0xca64a0e3c731458a41842082102),(2,p 0x2689083873182108)] ?_
  decide +kernel

theorem step79864 : Forces 13 101 10 [1,8,4,0,6,0,3,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step140424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step140425⟩, True.intro⟩, step140426⟩, True.intro⟩, step140427⟩, step140428⟩, step140429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38024 : Forces 13 101 9 [1,8,4,0,6,0,3,0,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step79864
  decide +kernel

theorem step38025 : Forces 13 101 9 [1,0,4,8,6,0,3,0,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x32cb2520e44831439881cc3162882)] ?_
  decide +kernel

theorem step79865 : Forces 13 101 10 [1,0,4,0,6,8,3,0,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step79866 : Forces 13 101 10 [1,9,4,0,6,8,3,0,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step79867 : Forces 13 101 10 [1,0,4,9,6,8,3,0,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step79868 : Forces 13 101 10 [1,0,4,0,6,8,3,9,0,0,5,2] [] Required := by
  refine priced 10002 [(152,p 0x1964c4a0624e312614929320831e3882),(252,p 0x1964c4a0624e312612929120831a3082),(1263,p 0x32992940910830e1882),(303,p 0x4a5210840a1082)] ?_
  decide +kernel

theorem step140430 : Forces 13 101 11 [1,0,4,0,6,8,3,0,9,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step140431 : Forces 13 101 11 [1,10,4,0,6,8,3,0,9,0,5,2] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step140432 : Forces 13 101 11 [1,0,4,10,6,8,3,0,9,0,5,2] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step140433 : Forces 13 101 11 [1,0,4,0,6,8,3,10,9,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x19314914a40f1c83122082),(1,p 0xc98a48b10830e1882)] ?_
  decide +kernel

theorem step140434 : Forces 13 101 11 [1,0,4,0,6,8,3,0,9,10,5,2] [] Required := by
  refine collision 4 7 9 12 17 ?_
  decide +kernel

theorem step79869 : Forces 13 101 10 [1,0,4,0,6,8,3,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step140430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step140431⟩, True.intro⟩, step140432⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140433⟩, True.intro⟩, step140434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79870 : Forces 13 101 10 [1,0,4,0,6,8,3,0,0,9,5,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step38026 : Forces 13 101 9 [1,0,4,0,6,8,3,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step79865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step79866⟩, True.intro⟩, step79867⟩, True.intro⟩, True.intro⟩, True.intro⟩, step79868⟩, step79869⟩, step79870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79871 : Forces 13 101 10 [1,0,4,0,6,0,3,8,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step311253 : Forces 13 101 13 [1,9,4,0,6,0,3,8,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step311254 : Forces 13 101 13 [1,9,4,12,6,0,3,8,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step311255 : Forces 13 101 13 [1,9,4,0,6,12,3,8,0,0,5,2] [] Required := by
  refine priced 5 [(1,p 0x6532528162106),(1,p 0x5d32528122106),(1,p 0x4a52)] ?_
  decide +kernel

theorem step439806 : Forces 13 101 16 [1,9,4,0,6,0,3,8,12,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step447384 : Forces 13 101 17 [1,9,4,15,6,0,3,8,12,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step447385 : Forces 13 101 17 [1,9,4,15,6,16,3,8,12,0,5,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step447386 : Forces 13 101 17 [1,9,4,15,6,0,3,8,12,16,5,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step439807 : Forces 13 101 16 [1,9,4,15,6,0,3,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step447384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447385⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step447387 : Forces 13 101 17 [1,9,4,0,6,15,3,8,12,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step447388 : Forces 13 101 17 [1,9,4,16,6,15,3,8,12,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step447389 : Forces 13 101 17 [1,9,4,0,6,15,3,8,12,16,5,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step439808 : Forces 13 101 16 [1,9,4,0,6,15,3,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step447387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447388⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439809 : Forces 13 101 16 [1,9,4,0,6,0,3,8,12,15,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step421343 : Forces 13 101 15 [1,9,4,0,6,0,3,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step439806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439807⟩, True.intro⟩, step439808⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382605 : Forces 13 101 14 [1,9,4,0,6,0,3,8,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step421343
  decide +kernel

theorem step311256 : Forces 13 101 13 [1,9,4,0,6,0,3,8,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step382605
  decide +kernel

theorem step439810 : Forces 13 101 16 [1,9,4,0,6,0,3,8,0,12,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step439811 : Forces 13 101 16 [1,9,4,15,6,0,3,8,0,12,5,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step439812 : Forces 13 101 16 [1,9,4,0,6,15,3,8,0,12,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x132528122106),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step447390 : Forces 13 101 17 [1,9,4,0,6,0,3,8,15,12,5,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step447391 : Forces 13 101 17 [1,9,4,16,6,0,3,8,15,12,5,2] [] Required := by
  refine collision 1 5 7 10 35 ?_
  decide +kernel

theorem step447392 : Forces 13 101 17 [1,9,4,0,6,16,3,8,15,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step439813 : Forces 13 101 16 [1,9,4,0,6,0,3,8,15,12,5,2] [] Required := by
  refine splitGap ?_ step447390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447391⟩, True.intro⟩, step447392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421344 : Forces 13 101 15 [1,9,4,0,6,0,3,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step439810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439811⟩, True.intro⟩, step439812⟩, True.intro⟩, True.intro⟩, step439813⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382606 : Forces 13 101 14 [1,9,4,0,6,0,3,8,0,12,5,2] [] Required := by
  refine advance 0 3 ?_ step421344
  decide +kernel

theorem step311257 : Forces 13 101 13 [1,9,4,0,6,0,3,8,0,12,5,2] [] Required := by
  refine advance 1 3 ?_ step382606
  decide +kernel

theorem step218113 : Forces 13 101 12 [1,9,4,0,6,0,3,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step311253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311254⟩, True.intro⟩, step311255⟩, True.intro⟩, True.intro⟩, step311256⟩, step311257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140435 : Forces 13 101 11 [1,9,4,0,6,0,3,8,0,0,5,2] [] Required := by
  refine advance 6 8 ?_ step218113
  decide +kernel

theorem step79872 : Forces 13 101 10 [1,9,4,0,6,0,3,8,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step140435
  decide +kernel

theorem step79873 : Forces 13 101 10 [1,0,4,9,6,0,3,8,0,0,5,2] [] Required := by
  refine priced 10004 [(149,p 0x1964c4a0624e4c831441881cc3162882),(373,p 0x1964c4a0624e44831441881cc3162882),(150,p 0x195494a04a4e44831441881cc3162882),(671,p 0x655252812938f18c5122082),(150,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step79874 : Forces 13 101 10 [1,0,4,0,6,9,3,8,0,0,5,2] [] Required := by
  refine priced 10002 [(152,p 0x1964c4a0624e312614929320831e3882),(252,p 0x1964c4a0624e312612929120831a3082),(1263,p 0x32992940910830e1882),(303,p 0x4a5210840a1082)] ?_
  decide +kernel

theorem step79875 : Forces 13 101 10 [1,0,4,0,6,0,3,8,9,0,5,2] [] Required := by
  refine priced 9998 [(625,p 0x19314918a40c51c99262911c83162882),(208,p 0x19314918a40c51c992628d1483162882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step140436 : Forces 13 101 11 [1,0,4,0,6,0,3,8,0,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step140437 : Forces 13 101 11 [1,10,4,0,6,0,3,8,0,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step140438 : Forces 13 101 11 [1,0,4,10,6,0,3,8,0,9,5,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step140439 : Forces 13 101 11 [1,0,4,0,6,10,3,8,0,9,5,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step140440 : Forces 13 101 11 [1,0,4,0,6,0,3,8,10,9,5,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step79876 : Forces 13 101 10 [1,0,4,0,6,0,3,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step140436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step140437⟩, True.intro⟩, step140438⟩, True.intro⟩, step140439⟩, True.intro⟩, True.intro⟩, step140440⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38027 : Forces 13 101 9 [1,0,4,0,6,0,3,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step79871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step79872⟩, True.intro⟩, step79873⟩, True.intro⟩, step79874⟩, True.intro⟩, True.intro⟩, step79875⟩, step79876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79877 : Forces 13 101 10 [1,0,4,0,6,0,3,0,8,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step218114 : Forces 13 101 12 [1,9,4,0,6,0,3,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step218115 : Forces 13 101 12 [1,9,4,11,6,0,3,0,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step218116 : Forces 13 101 12 [1,9,4,0,6,11,3,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step218117 : Forces 13 101 12 [1,9,4,0,6,0,3,11,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step218118 : Forces 13 101 12 [1,9,4,0,6,0,3,0,8,11,5,2] [] Required := by
  refine priced 10 [(1,p 0x264a0e44731458a41842082102),(1,p 0x99283911cc5162906)] ?_
  decide +kernel

theorem step140441 : Forces 13 101 11 [1,9,4,0,6,0,3,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step218114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218115⟩, True.intro⟩, step218116⟩, True.intro⟩, step218117⟩, True.intro⟩, step218118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79878 : Forces 13 101 10 [1,9,4,0,6,0,3,0,8,0,5,2] [] Required := by
  refine advance 0 2 ?_ step140441
  decide +kernel

theorem step79879 : Forces 13 101 10 [1,0,4,9,6,0,3,0,8,0,5,2] [] Required := by
  refine priced 10003 [(227,p 0x19314932620e4c931439881cc3162882),(228,p 0x19314932620e4c831439881cc3162882),(227,p 0x193149264a0e4c831439881cc3162882),(341,p 0x64c524992838f1cc5162882),(227,p 0x64b524992838f1cc5162882)] ?_
  decide +kernel

theorem step140442 : Forces 13 101 11 [1,0,4,0,6,9,3,0,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step140443 : Forces 13 101 11 [1,10,4,0,6,9,3,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step140444 : Forces 13 101 11 [1,0,4,10,6,9,3,0,8,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step140445 : Forces 13 101 11 [1,0,4,0,6,9,3,10,8,0,5,2] [] Required := by
  refine collision 4 7 7 9 18 ?_
  decide +kernel

theorem step140446 : Forces 13 101 11 [1,0,4,0,6,9,3,0,8,10,5,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step79880 : Forces 13 101 10 [1,0,4,0,6,9,3,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step140442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step140443⟩, True.intro⟩, step140444⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140445⟩, True.intro⟩, step140446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79881 : Forces 13 101 10 [1,0,4,0,6,0,3,9,8,0,5,2] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992628f1c83162882)] ?_
  decide +kernel

theorem step79882 : Forces 13 101 10 [1,0,4,0,6,0,3,0,8,9,5,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step38028 : Forces 13 101 9 [1,0,4,0,6,0,3,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step79877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step79878⟩, True.intro⟩, step79879⟩, True.intro⟩, step79880⟩, True.intro⟩, step79881⟩, True.intro⟩, step79882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79883 : Forces 13 101 10 [1,0,4,0,6,0,3,0,0,8,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step79884 : Forces 13 101 10 [1,9,4,0,6,0,3,0,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step79885 : Forces 13 101 10 [1,0,4,9,6,0,3,0,0,8,5,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step79886 : Forces 13 101 10 [1,0,4,0,6,9,3,0,0,8,5,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step140447 : Forces 13 101 11 [1,0,4,0,6,0,3,9,0,8,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step140448 : Forces 13 101 11 [1,10,4,0,6,0,3,9,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step140449 : Forces 13 101 11 [1,0,4,10,6,0,3,9,0,8,5,2] [] Required := by
  refine priced 16 [(1,p 0x64c4a0624e44831439881cc3162882),(2,p 0x992940f18c50e1882)] ?_
  decide +kernel

theorem step140450 : Forces 13 101 11 [1,0,4,0,6,10,3,9,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step140451 : Forces 13 101 11 [1,0,4,0,6,0,3,9,10,8,5,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step79887 : Forces 13 101 10 [1,0,4,0,6,0,3,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step140447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step140448⟩, True.intro⟩, step140449⟩, True.intro⟩, step140450⟩, True.intro⟩, True.intro⟩, step140451⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79888 : Forces 13 101 10 [1,0,4,0,6,0,3,0,9,8,5,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step38029 : Forces 13 101 9 [1,0,4,0,6,0,3,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step79883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step79884⟩, True.intro⟩, step79885⟩, True.intro⟩, step79886⟩, True.intro⟩, step79887⟩, step79888⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17065 : Forces 13 101 8 [1,0,4,0,6,0,3,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step38023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38024⟩, True.intro⟩, step38025⟩, True.intro⟩, step38026⟩, True.intro⟩, step38027⟩, step38028⟩, step38029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7861 : Forces 13 101 7 [1,0,4,0,6,0,3,0,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step17065
  decide +kernel

end Pure13L101
