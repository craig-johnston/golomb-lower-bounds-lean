import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6979 : Forces 13 101 7 [1,0,3,0,0,0,4,0,0,5,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32c92839344f1483162882),(1,p 0x19316a3299283913cd1083122082),(1,p 0x64c5a89a6420e3cd14840e1882)] ?_
  decide +kernel

theorem step6980 : Forces 13 101 7 [1,6,3,0,0,0,4,0,0,5,0,2] [] Required := by
  refine priced 10001 [(270,p 0xc98b51954a41c8a268a41852082902),(406,p 0xc98b51954a41c8a258a41852082902),(270,p 0xc98b51954a41c89e58a41842082102),(270,p 0xc98b5154c841c89e48841842082102),(541,p 0x3262d455121071e7922106),(270,p 0x3262d455121071e6922106)] ?_
  decide +kernel

theorem step6981 : Forces 13 101 7 [1,0,3,6,0,0,4,0,0,5,0,2] [] Required := by
  refine priced 4999 [(104,p 0xc98b51964c41caa2414820a31e3882),(417,p 0xc98b51954941c89e314814a3122082),(208,p 0xc98b5154c841c896294814a3122082)] ?_
  decide +kernel

theorem step15120 : Forces 13 101 8 [1,0,3,0,6,0,4,0,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f1483162882),(1,p 0xc98b5194c941c88e628d1083122082),(1,p 0x3262d44d321071e318a14840e1882)] ?_
  decide +kernel

theorem step15121 : Forces 13 101 8 [1,7,3,0,6,0,4,0,0,5,0,2] [] Required := by
  refine priced 10000 [(714,p 0x64c5a8caa520e44831458a41852082902),(1429,p 0x19316a2a990838f1cc5162106)] ?_
  decide +kernel

theorem step15122 : Forces 13 101 8 [1,0,3,7,6,0,4,0,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb25a0e549314418820c31a3082),(104,p 0x64c5a8cb25a0e54931439881cc31a3082),(48,p 0x64c5a8cb25a0e54831439881cc31a3082),(19,p 0x64c5a8cb25a0e44831439881cc3162882),(200,p 0x64c5a8cb25a0e448314318818c3162882),(200,p 0x64c5a8cb2520e448314318818c3162882),(19,p 0x64c5a8cae520e448314318818c3162882),(19,p 0x3262d4657210722398a18c4162882),(57,p 0x19316a32b9083911cc5122082),(38,p 0x19316a32a9083911cc5122082),(19,p 0x19316a2aa90839118c5122082),(915,p 0x19316a2a890838f18c50e1882)] ?_
  decide +kernel

theorem step15123 : Forces 13 101 8 [1,0,3,0,6,7,4,0,0,5,0,2] [] Required := by
  refine priced 10001 [(318,p 0x64c5a8cb2620e290614828f1c831e3882),(364,p 0x3262d4655250710830b14830e1882),(454,p 0x19316a2a990838b14830e1882),(182,p 0x19316a2a890838b14830e1882),(91,p 0x64c5a8aa2420e14840e1882),(364,p 0x64c5a89a2420e14840e1882),(91,p 0xc96b51321080e1882)] ?_
  decide +kernel

theorem step34057 : Forces 13 101 9 [1,0,3,0,6,0,4,7,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step34058 : Forces 13 101 9 [1,8,3,0,6,0,4,7,0,5,0,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step34059 : Forces 13 101 9 [1,0,3,8,6,0,4,7,0,5,0,2] [] Required := by
  refine collision 2 4 6 8 11 ?_
  decide +kernel

theorem step34060 : Forces 13 101 9 [1,0,3,0,6,8,4,7,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step34061 : Forces 13 101 9 [1,0,3,0,6,0,4,7,8,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step73125 : Forces 13 101 10 [1,0,3,0,6,0,4,7,0,5,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step73126 : Forces 13 101 10 [1,9,3,0,6,0,4,7,0,5,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step73127 : Forces 13 101 10 [1,0,3,9,6,0,4,7,0,5,8,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step73128 : Forces 13 101 10 [1,0,3,0,6,9,4,7,0,5,8,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step73129 : Forces 13 101 10 [1,0,3,0,6,0,4,7,9,5,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step34062 : Forces 13 101 9 [1,0,3,0,6,0,4,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step73125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73126⟩, True.intro⟩, step73127⟩, True.intro⟩, step73128⟩, True.intro⟩, True.intro⟩, step73129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15124 : Forces 13 101 8 [1,0,3,0,6,0,4,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step34057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34058⟩, True.intro⟩, step34059⟩, True.intro⟩, step34060⟩, True.intro⟩, True.intro⟩, step34061⟩, True.intro⟩, step34062⟩, True.intro⟩
  decide +kernel

theorem step15125 : Forces 13 101 8 [1,0,3,0,6,0,4,0,7,5,0,2] [] Required := by
  refine priced 10004 [(36,p 0x64c5a862d264c41ca94628f1c831e3882),(393,p 0x64c5a862d254a41c990628f1c83162882),(1178,p 0x64c5a862d254941c78e628b14830e1882),(107,p 0x18b58f18c50e1882)] ?_
  decide +kernel

theorem step34063 : Forces 13 101 9 [1,0,3,0,6,0,4,0,0,5,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step34064 : Forces 13 101 9 [1,8,3,0,6,0,4,0,0,5,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step34065 : Forces 13 101 9 [1,0,3,8,6,0,4,0,0,5,7,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step34066 : Forces 13 101 9 [1,0,3,0,6,8,4,0,0,5,7,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step34067 : Forces 13 101 9 [1,0,3,0,6,0,4,8,0,5,7,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step34068 : Forces 13 101 9 [1,0,3,0,6,0,4,0,8,5,7,2] [] Required := by
  refine priced 10000 [(208,p 0x64a41c78e628d1883162882),(417,p 0x54941c78e628d14830e1882),(833,p 0x54941c78e628b14830e1882),(417,p 0x4c841c78e628b14830e1882),(417,p 0x25081e318a14840e1882)] ?_
  decide +kernel

theorem step15126 : Forces 13 101 8 [1,0,3,0,6,0,4,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step34063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34064⟩, True.intro⟩, step34065⟩, True.intro⟩, step34066⟩, True.intro⟩, step34067⟩, step34068⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6982 : Forces 13 101 7 [1,0,3,0,6,0,4,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step15120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15121⟩, True.intro⟩, step15122⟩, True.intro⟩, step15123⟩, True.intro⟩, step15124⟩, step15125⟩, True.intro⟩, step15126⟩, True.intro⟩
  decide +kernel

theorem step6983 : Forces 13 101 7 [1,0,3,0,0,6,4,0,0,5,0,2] [] Required := by
  refine priced 20 [(1,p 0xc98b51954a41c4a0c3cf1883122082),(1,p 0xc98b51954941c420c3cd1483122082),(2,p 0xc98b51544841c420c3c910830e1882)] ?_
  decide +kernel

theorem step15127 : Forces 13 101 8 [1,0,3,0,0,0,4,6,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f1483162882),(1,p 0xc98b51925281293913cd1083122082),(1,p 0x19316a264a503cd14840e1882)] ?_
  decide +kernel

theorem step15128 : Forces 13 101 8 [1,7,3,0,0,0,4,6,0,5,0,2] [] Required := by
  refine collision 1 3 6 8 10 ?_
  decide +kernel

theorem step15129 : Forces 13 101 8 [1,0,3,7,0,0,4,6,0,5,0,2] [] Required := by
  refine collision 2 4 6 8 10 ?_
  decide +kernel

theorem step34069 : Forces 13 101 9 [1,0,3,0,7,0,4,6,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step34070 : Forces 13 101 9 [1,8,3,0,7,0,4,6,0,5,0,2] [] Required := by
  refine priced 10002 [(1667,p 0x3262d454a4a0524e44831458a41842082102),(1111,p 0x325ad4)] ?_
  decide +kernel

theorem step34071 : Forces 13 101 9 [1,0,3,8,7,0,4,6,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step34072 : Forces 13 101 9 [1,0,3,0,7,8,4,6,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step34073 : Forces 13 101 9 [1,0,3,0,7,0,4,6,8,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step34074 : Forces 13 101 9 [1,0,3,0,7,0,4,6,0,5,8,2] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step15130 : Forces 13 101 8 [1,0,3,0,7,0,4,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step34069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34070⟩, True.intro⟩, step34071⟩, True.intro⟩, step34072⟩, True.intro⟩, True.intro⟩, step34073⟩, True.intro⟩, step34074⟩, True.intro⟩
  decide +kernel

theorem step15131 : Forces 13 101 8 [1,0,3,0,0,7,4,6,0,5,0,2] [] Required := by
  refine priced 10000 [(326,p 0x64c5a8c98940c49c624c55120831e3882),(435,p 0x19316a2a4a5034b10830e1882),(652,p 0x19316a2a4a5034910830e1882),(435,p 0x64c5a8992940d10840e1882)] ?_
  decide +kernel

theorem step15132 : Forces 13 101 8 [1,0,3,0,0,0,4,6,7,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f1483162882),(1,p 0x19316a18b4913cd1083122082),(1,p 0x3262d43cd14840e1882)] ?_
  decide +kernel

theorem step15133 : Forces 13 101 8 [1,0,3,0,0,0,4,6,0,5,7,2] [] Required := by
  refine priced 16 [(1,p 0x19312818939544f1c83162882),(2,p 0x12948f2c910830e1882)] ?_
  decide +kernel

theorem step6984 : Forces 13 101 7 [1,0,3,0,0,0,4,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step15127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15128⟩, True.intro⟩, step15129⟩, step15130⟩, step15131⟩, True.intro⟩, True.intro⟩, step15132⟩, True.intro⟩, step15133⟩, True.intro⟩
  decide +kernel

theorem step6985 : Forces 13 101 7 [1,0,3,0,0,0,4,0,6,5,0,2] [] Required := by
  refine priced 10007 [(216,p 0xc98b50c5a4c98839554f1c831e3882),(603,p 0xc98b50c5a4a9483913cb1483122082),(345,p 0xc98b50c5a4990838f3cb1483122082),(431,p 0xc98b50b5a4990838f3c910830e1882)] ?_
  decide +kernel

theorem step15134 : Forces 13 101 8 [1,0,3,0,0,0,4,0,0,5,6,2] [7] Required := by
  refine priced 18 [(1,p 0x32c92839344f1483162882),(1,p 0x3299283913cd1083122082),(1,p 0x9a6420e3cd14840e1882)] ?_
  decide +kernel

theorem step15135 : Forces 13 101 8 [1,7,3,0,0,0,4,0,0,5,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step15136 : Forces 13 101 8 [1,0,3,7,0,0,4,0,0,5,6,2] [] Required := by
  refine priced 10002 [(278,p 0x1964c41c9a239481ca3162882),(486,p 0x1954941c89e394818a3122082),(347,p 0x1954941c89a294814a3122082),(278,p 0x1544841c89a294814a3122082),(278,p 0x890838f14a50e1882)] ?_
  decide +kernel

theorem step73130 : Forces 13 101 10 [1,0,3,0,7,0,4,0,0,5,6,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step73131 : Forces 13 101 10 [1,9,3,0,7,0,4,0,0,5,6,2] [] Required := by
  refine collision 0 3 9 12 13 ?_
  decide +kernel

theorem step73132 : Forces 13 101 10 [1,0,3,9,7,0,4,0,0,5,6,2] [] Required := by
  refine priced 10000 [(48,p 0xcb25a0e549314418820c31a3082),(104,p 0xcb25a0e54931439881cc31a3082),(48,p 0xcb25a0e54831439881cc31a3082),(19,p 0xcb25a0e44831439881cc3162882),(200,p 0xcb25a0e448314318818c3162882),(200,p 0xcb2520e448314318818c3162882),(19,p 0xcae520e448314318818c3162882),(19,p 0x657210722398a18c4162882),(57,p 0x32b9083911cc5122082),(38,p 0x32a9083911cc5122082),(19,p 0x2aa90839118c5122082),(915,p 0x2a890838f18c50e1882)] ?_
  decide +kernel

theorem step73133 : Forces 13 101 10 [1,0,3,0,7,9,4,0,0,5,6,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step73134 : Forces 13 101 10 [1,0,3,0,7,0,4,9,0,5,6,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step73135 : Forces 13 101 10 [1,0,3,0,7,0,4,0,9,5,6,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step34075 : Forces 13 101 9 [1,0,3,0,7,0,4,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step73130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73131⟩, True.intro⟩, step73132⟩, True.intro⟩, step73133⟩, True.intro⟩, step73134⟩, step73135⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15137 : Forces 13 101 8 [1,0,3,0,7,0,4,0,0,5,6,2] [] Required := by
  refine advance 10 12 ?_ step34075
  decide +kernel

theorem step15138 : Forces 13 101 8 [1,0,3,0,0,7,4,0,0,5,6,2] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step15139 : Forces 13 101 8 [1,0,3,0,0,0,4,7,0,5,6,2] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step15140 : Forces 13 101 8 [1,0,3,0,0,0,4,0,7,5,6,2] [] Required := by
  refine priced 10000 [(48,p 0xc9683954d120831a3082),(104,p 0xc9683954cf1c831a3082),(48,p 0xc96839544f1c831a3082),(19,p 0xc96839144f1c83162882),(200,p 0xc96839144d1883162882),(200,p 0xc94839144d1883162882),(19,p 0xb94839144d1883162882),(19,p 0xb9083913cd1483162882),(57,p 0xb9083913cb1483122082),(38,p 0xa9083913cb1483122082),(19,p 0xa90839134b1483122082),(915,p 0x890838f34910830e1882)] ?_
  decide +kernel

theorem step6986 : Forces 13 101 7 [1,0,3,0,0,0,4,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step15134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15135⟩, True.intro⟩, step15136⟩, step15137⟩, step15138⟩, True.intro⟩, step15139⟩, step15140⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2822 : Forces 13 101 6 [1,0,3,0,0,0,4,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step6979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6980⟩, True.intro⟩, step6981⟩, step6982⟩, step6983⟩, True.intro⟩, step6984⟩, step6985⟩, True.intro⟩, step6986⟩, True.intro⟩
  decide +kernel

theorem step6987 : Forces 13 101 7 [1,0,3,0,0,0,4,0,0,0,5,2] [6] Required := by
  refine priced 18 [(1,p 0xcb2c92839344f1483162882),(1,p 0xcb299283913cd1083122082),(1,p 0x329a6420e3cd14840e1882)] ?_
  decide +kernel

theorem step6988 : Forces 13 101 7 [1,6,3,0,0,0,4,0,0,0,5,2] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step6989 : Forces 13 101 7 [1,0,3,6,0,0,4,0,0,0,5,2] [] Required := by
  refine priced 10005 [(116,p 0x65964c41caa241481ca3162882),(117,p 0x65964c41c9a241481ca3162882),(310,p 0x6594c941c89e394818a3122082),(504,p 0x6594c941c89e294814a3122082),(465,p 0x6554c941c89a294814a3122082),(116,p 0xca6890838f14a50e1882)] ?_
  decide +kernel

theorem step34076 : Forces 13 101 9 [1,0,3,0,6,0,4,0,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step132652 : Forces 13 101 11 [1,8,3,0,6,0,4,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step132653 : Forces 13 101 11 [1,8,3,10,6,0,4,0,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step132654 : Forces 13 101 11 [1,8,3,0,6,10,4,0,0,0,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x174d12107162106),(3334,p 0xaa64210)] ?_
  decide +kernel

theorem step376083 : Forces 13 101 14 [1,8,3,0,6,0,4,10,0,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step376084 : Forces 13 101 14 [1,8,3,13,6,0,4,10,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step376085 : Forces 13 101 14 [1,8,3,0,6,13,4,10,0,0,5,2] [] Required := by
  refine priced 2 [(1,p 0x172529122106),(1,p 0x4a52)] ?_
  decide +kernel

theorem step438092 : Forces 13 101 16 [1,8,3,0,6,0,4,10,13,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step438093 : Forces 13 101 16 [1,8,3,15,6,0,4,10,13,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step446389 : Forces 13 101 17 [1,8,3,0,6,15,4,10,13,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446390 : Forces 13 101 17 [1,8,3,16,6,15,4,10,13,0,5,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step446391 : Forces 13 101 17 [1,8,3,0,6,15,4,10,13,16,5,2] [] Required := by
  refine collision 7 9 9 12 23 ?_
  decide +kernel

theorem step438094 : Forces 13 101 16 [1,8,3,0,6,15,4,10,13,0,5,2] [] Required := by
  refine splitGap ?_ step446389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446390⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step446392 : Forces 13 101 17 [1,8,3,0,6,0,4,10,13,15,5,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step446393 : Forces 13 101 17 [1,8,3,16,6,0,4,10,13,15,5,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step446394 : Forces 13 101 17 [1,8,3,0,6,16,4,10,13,15,5,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step438095 : Forces 13 101 16 [1,8,3,0,6,0,4,10,13,15,5,2] [] Required := by
  refine splitGap ?_ step446392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446393⟩, True.intro⟩, step446394⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417437 : Forces 13 101 15 [1,8,3,0,6,0,4,10,13,0,5,2] [] Required := by
  refine splitGap ?_ step438092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438093⟩, True.intro⟩, step438094⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376086 : Forces 13 101 14 [1,8,3,0,6,0,4,10,13,0,5,2] [] Required := by
  refine advance 6 8 ?_ step417437
  decide +kernel

theorem step438096 : Forces 13 101 16 [1,8,3,0,6,0,4,10,0,13,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step438097 : Forces 13 101 16 [1,8,3,15,6,0,4,10,0,13,5,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step438098 : Forces 13 101 16 [1,8,3,0,6,15,4,10,0,13,5,2] [] Required := by
  refine priced 3 [(1,p 0x2529162106)] ?_
  decide +kernel

theorem step446395 : Forces 13 101 17 [1,8,3,0,6,0,4,10,15,13,5,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step446396 : Forces 13 101 17 [1,8,3,16,6,0,4,10,15,13,5,2] [] Required := by
  refine collision 1 5 8 11 33 ?_
  decide +kernel

theorem step446397 : Forces 13 101 17 [1,8,3,0,6,16,4,10,15,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step438099 : Forces 13 101 16 [1,8,3,0,6,0,4,10,15,13,5,2] [] Required := by
  refine splitGap ?_ step446395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446396⟩, True.intro⟩, step446397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417438 : Forces 13 101 15 [1,8,3,0,6,0,4,10,0,13,5,2] [] Required := by
  refine splitGap ?_ step438096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438097⟩, True.intro⟩, step438098⟩, True.intro⟩, True.intro⟩, step438099⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376087 : Forces 13 101 14 [1,8,3,0,6,0,4,10,0,13,5,2] [] Required := by
  refine advance 6 8 ?_ step417438
  decide +kernel

theorem step301438 : Forces 13 101 13 [1,8,3,0,6,0,4,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step376083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376084⟩, True.intro⟩, step376085⟩, True.intro⟩, True.intro⟩, step376086⟩, step376087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209090 : Forces 13 101 12 [1,8,3,0,6,0,4,10,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step301438
  decide +kernel

theorem step132655 : Forces 13 101 11 [1,8,3,0,6,0,4,10,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step209090
  decide +kernel

theorem step376088 : Forces 13 101 14 [1,8,3,0,6,0,4,0,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step376089 : Forces 13 101 14 [1,8,3,13,6,0,4,0,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step417439 : Forces 13 101 15 [1,8,3,0,6,13,4,0,10,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step417440 : Forces 13 101 15 [1,8,3,14,6,13,4,0,10,0,5,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step438100 : Forces 13 101 16 [1,8,3,0,6,13,4,14,10,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438101 : Forces 13 101 16 [1,8,3,15,6,13,4,14,10,0,5,2] [] Required := by
  refine collision 2 5 7 9 24 ?_
  decide +kernel

theorem step446398 : Forces 13 101 17 [1,8,3,0,6,13,4,14,10,15,5,2] [16] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step446399 : Forces 13 101 17 [1,8,3,16,6,13,4,14,10,15,5,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step438102 : Forces 13 101 16 [1,8,3,0,6,13,4,14,10,15,5,2] [] Required := by
  refine splitGap ?_ step446398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446399⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417441 : Forces 13 101 15 [1,8,3,0,6,13,4,14,10,0,5,2] [] Required := by
  refine splitGap ?_ step438100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438101⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417442 : Forces 13 101 15 [1,8,3,0,6,13,4,0,10,14,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step376090 : Forces 13 101 14 [1,8,3,0,6,13,4,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step417439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417440⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417441⟩, True.intro⟩, step417442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417443 : Forces 13 101 15 [1,8,3,0,6,0,4,13,10,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step417444 : Forces 13 101 15 [1,8,3,14,6,0,4,13,10,0,5,2] [] Required := by
  refine collision 2 5 7 9 23 ?_
  decide +kernel

theorem step438103 : Forces 13 101 16 [1,8,3,0,6,14,4,13,10,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438104 : Forces 13 101 16 [1,8,3,15,6,14,4,13,10,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step438105 : Forces 13 101 16 [1,8,3,0,6,14,4,13,10,15,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step417445 : Forces 13 101 15 [1,8,3,0,6,14,4,13,10,0,5,2] [] Required := by
  refine splitGap ?_ step438103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438104⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438106 : Forces 13 101 16 [1,8,3,0,6,0,4,13,10,14,5,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step438107 : Forces 13 101 16 [1,8,3,15,6,0,4,13,10,14,5,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step438108 : Forces 13 101 16 [1,8,3,0,6,15,4,13,10,14,5,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step417446 : Forces 13 101 15 [1,8,3,0,6,0,4,13,10,14,5,2] [] Required := by
  refine splitGap ?_ step438106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438107⟩, True.intro⟩, step438108⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376091 : Forces 13 101 14 [1,8,3,0,6,0,4,13,10,0,5,2] [] Required := by
  refine splitGap ?_ step417443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417444⟩, True.intro⟩, step417445⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417447 : Forces 13 101 15 [1,8,3,0,6,0,4,0,10,13,5,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step417448 : Forces 13 101 15 [1,8,3,14,6,0,4,0,10,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step417449 : Forces 13 101 15 [1,8,3,0,6,14,4,0,10,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step417450 : Forces 13 101 15 [1,8,3,0,6,0,4,14,10,13,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step376092 : Forces 13 101 14 [1,8,3,0,6,0,4,0,10,13,5,2] [] Required := by
  refine splitGap ?_ step417447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417448⟩, True.intro⟩, step417449⟩, True.intro⟩, step417450⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301439 : Forces 13 101 13 [1,8,3,0,6,0,4,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step376088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376089⟩, True.intro⟩, step376090⟩, True.intro⟩, step376091⟩, True.intro⟩, step376092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209091 : Forces 13 101 12 [1,8,3,0,6,0,4,0,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step301439
  decide +kernel

theorem step132656 : Forces 13 101 11 [1,8,3,0,6,0,4,0,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step209091
  decide +kernel

theorem step132657 : Forces 13 101 11 [1,8,3,0,6,0,4,0,0,10,5,2] [] Required := by
  refine priced 10002 [(1429,p 0xca64a0e44731458a41842082102),(1428,p 0x2689083873182108)] ?_
  decide +kernel

theorem step73136 : Forces 13 101 10 [1,8,3,0,6,0,4,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step132652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132653⟩, True.intro⟩, step132654⟩, True.intro⟩, step132655⟩, step132656⟩, step132657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34077 : Forces 13 101 9 [1,8,3,0,6,0,4,0,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step73136
  decide +kernel

theorem step34078 : Forces 13 101 9 [1,0,3,8,6,0,4,0,0,0,5,2] [] Required := by
  refine priced 10002 [(417,p 0x32cb2620e44831439881cc3162882),(833,p 0x19653250722398a1cc4162882)] ?_
  decide +kernel

theorem step73137 : Forces 13 101 10 [1,0,3,0,6,8,4,0,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step73138 : Forces 13 101 10 [1,9,3,0,6,8,4,0,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step73139 : Forces 13 101 10 [1,0,3,9,6,8,4,0,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 12 ?_
  decide +kernel

theorem step73140 : Forces 13 101 10 [1,0,3,0,6,8,4,9,0,0,5,2] [] Required := by
  refine priced 9998 [(185,p 0x1964c4a0624e292612929120831a3082),(926,p 0x655252812938b14830e1882),(556,p 0x655252812938b10830e1882),(185,p 0x653252812938b10830e1882),(370,p 0x32992940b10830e1882)] ?_
  decide +kernel

theorem step132658 : Forces 13 101 11 [1,0,3,0,6,8,4,0,9,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step132659 : Forces 13 101 11 [1,10,3,0,6,8,4,0,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step132660 : Forces 13 101 11 [1,0,3,10,6,8,4,0,9,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step132661 : Forces 13 101 11 [1,0,3,0,6,8,4,10,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step132662 : Forces 13 101 11 [1,0,3,0,6,8,4,0,9,10,5,2] [] Required := by
  refine priced 16 [(1,p 0x13250710830d18830e1882),(1,p 0x13250710830b14830e1882),(1,p 0x990838b14830e1882),(1,p 0x26420e14840e1882)] ?_
  decide +kernel

theorem step73141 : Forces 13 101 10 [1,0,3,0,6,8,4,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step132658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132659⟩, True.intro⟩, step132660⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132661⟩, True.intro⟩, step132662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73142 : Forces 13 101 10 [1,0,3,0,6,8,4,0,0,9,5,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step34079 : Forces 13 101 9 [1,0,3,0,6,8,4,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step73137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73138⟩, True.intro⟩, step73139⟩, True.intro⟩, True.intro⟩, True.intro⟩, step73140⟩, step73141⟩, step73142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73143 : Forces 13 101 10 [1,0,3,0,6,0,4,8,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step73144 : Forces 13 101 10 [1,9,3,0,6,0,4,8,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step73145 : Forces 13 101 10 [1,0,3,9,6,0,4,8,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 12 ?_
  decide +kernel

theorem step73146 : Forces 13 101 10 [1,0,3,0,6,9,4,8,0,0,5,2] [] Required := by
  refine priced 9998 [(185,p 0x1964c4a0624e292612929120831a3082),(926,p 0x655252812938b14830e1882),(556,p 0x655252812938b10830e1882),(185,p 0x653252812938b10830e1882),(370,p 0x32992940b10830e1882)] ?_
  decide +kernel

theorem step132663 : Forces 13 101 11 [1,0,3,0,6,0,4,8,9,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step438109 : Forces 13 101 16 [1,10,3,0,6,0,4,8,9,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step438110 : Forces 13 101 16 [1,10,3,15,6,0,4,8,9,0,5,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step438111 : Forces 13 101 16 [1,10,3,0,6,15,4,8,9,0,5,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step438112 : Forces 13 101 16 [1,10,3,0,6,0,4,8,9,15,5,2] [] Required := by
  refine priced 11 [(1,p 0x4c931478c41852082902)] ?_
  decide +kernel

theorem step417451 : Forces 13 101 15 [1,10,3,0,6,0,4,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step438109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438110⟩, True.intro⟩, step438111⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376093 : Forces 13 101 14 [1,10,3,0,6,0,4,8,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step417451
  decide +kernel

theorem step301440 : Forces 13 101 13 [1,10,3,0,6,0,4,8,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step376093
  decide +kernel

theorem step209092 : Forces 13 101 12 [1,10,3,0,6,0,4,8,9,0,5,2] [] Required := by
  refine advance 6 8 ?_ step301440
  decide +kernel

theorem step132664 : Forces 13 101 11 [1,10,3,0,6,0,4,8,9,0,5,2] [] Required := by
  refine advance 0 2 ?_ step209092
  decide +kernel

theorem step132665 : Forces 13 101 11 [1,0,3,10,6,0,4,8,9,0,5,2] [] Required := by
  refine priced 10000 [(476,p 0xc98a48c520628e4c8314418820c3162882),(536,p 0xc94a4911cc5122082),(178,p 0x3252921cc6122082),(298,p 0x62941cc60e1882),(179,p 0x629418c60e1882)] ?_
  decide +kernel

theorem step132666 : Forces 13 101 11 [1,0,3,0,6,10,4,8,9,0,5,2] [] Required := by
  refine priced 4 [(1,p 0xc94a48b14830e1882)] ?_
  decide +kernel

theorem step132667 : Forces 13 101 11 [1,0,3,0,6,0,4,8,9,10,5,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step73147 : Forces 13 101 10 [1,0,3,0,6,0,4,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step132663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132664⟩, True.intro⟩, step132665⟩, True.intro⟩, step132666⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132668 : Forces 13 101 11 [1,0,3,0,6,0,4,8,0,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step132669 : Forces 13 101 11 [1,10,3,0,6,0,4,8,0,9,5,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step132670 : Forces 13 101 11 [1,0,3,10,6,0,4,8,0,9,5,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step132671 : Forces 13 101 11 [1,0,3,0,6,10,4,8,0,9,5,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step132672 : Forces 13 101 11 [1,0,3,0,6,0,4,8,10,9,5,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step73148 : Forces 13 101 10 [1,0,3,0,6,0,4,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step132668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132669⟩, True.intro⟩, step132670⟩, True.intro⟩, step132671⟩, True.intro⟩, True.intro⟩, step132672⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34080 : Forces 13 101 9 [1,0,3,0,6,0,4,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step73143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73144⟩, True.intro⟩, step73145⟩, True.intro⟩, step73146⟩, True.intro⟩, True.intro⟩, step73147⟩, step73148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73149 : Forces 13 101 10 [1,0,3,0,6,0,4,0,8,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step209093 : Forces 13 101 12 [1,9,3,0,6,0,4,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step209094 : Forces 13 101 12 [1,9,3,11,6,0,4,0,8,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step417452 : Forces 13 101 15 [1,9,3,0,6,11,4,0,8,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step417453 : Forces 13 101 15 [1,9,3,14,6,11,4,0,8,0,5,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step446400 : Forces 13 101 17 [1,9,3,0,6,11,4,14,8,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446401 : Forces 13 101 17 [1,9,3,16,6,11,4,14,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step446402 : Forces 13 101 17 [1,9,3,0,6,11,4,14,8,16,5,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step438113 : Forces 13 101 16 [1,9,3,0,6,11,4,14,8,0,5,2] [] Required := by
  refine splitGap ?_ step446400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417454 : Forces 13 101 15 [1,9,3,0,6,11,4,14,8,0,5,2] [] Required := by
  refine advance 5 7 ?_ step438113
  decide +kernel

theorem step417455 : Forces 13 101 15 [1,9,3,0,6,11,4,0,8,14,5,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step376094 : Forces 13 101 14 [1,9,3,0,6,11,4,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step417452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417453⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417454⟩, True.intro⟩, step417455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301441 : Forces 13 101 13 [1,9,3,0,6,11,4,0,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step376094
  decide +kernel

theorem step209095 : Forces 13 101 12 [1,9,3,0,6,11,4,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step301441
  decide +kernel

theorem step417456 : Forces 13 101 15 [1,9,3,0,6,0,4,11,8,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step417457 : Forces 13 101 15 [1,9,3,14,6,0,4,11,8,0,5,2] [] Required := by
  refine collision 2 5 6 9 23 ?_
  decide +kernel

theorem step446403 : Forces 13 101 17 [1,9,3,0,6,14,4,11,8,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446404 : Forces 13 101 17 [1,9,3,16,6,14,4,11,8,0,5,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step446405 : Forces 13 101 17 [1,9,3,0,6,14,4,11,8,16,5,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step438114 : Forces 13 101 16 [1,9,3,0,6,14,4,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step446403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446404⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417458 : Forces 13 101 15 [1,9,3,0,6,14,4,11,8,0,5,2] [] Required := by
  refine advance 6 8 ?_ step438114
  decide +kernel

theorem step417459 : Forces 13 101 15 [1,9,3,0,6,0,4,11,8,14,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step376095 : Forces 13 101 14 [1,9,3,0,6,0,4,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step417456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417457⟩, True.intro⟩, step417458⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301442 : Forces 13 101 13 [1,9,3,0,6,0,4,11,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step376095
  decide +kernel

theorem step209096 : Forces 13 101 12 [1,9,3,0,6,0,4,11,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step301442
  decide +kernel

theorem step209097 : Forces 13 101 12 [1,9,3,0,6,0,4,0,8,11,5,2] [] Required := by
  refine priced 8 [(1,p 0x264a0e3c731458841842082102),(1,p 0x992838f1cc5162106)] ?_
  decide +kernel

theorem step132673 : Forces 13 101 11 [1,9,3,0,6,0,4,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step209093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step209094⟩, True.intro⟩, step209095⟩, True.intro⟩, step209096⟩, True.intro⟩, step209097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73150 : Forces 13 101 10 [1,9,3,0,6,0,4,0,8,0,5,2] [] Required := by
  refine advance 0 2 ?_ step132673
  decide +kernel

theorem step73151 : Forces 13 101 10 [1,0,3,9,6,0,4,0,8,0,5,2] [] Required := by
  refine priced 10000 [(383,p 0x19314932620e4c831439881cc3162882),(367,p 0x1931492a4a0e4c831439881cc3162882),(83,p 0xc98a493250722398a18c4162882),(334,p 0x64c524992838f18c5162882),(83,p 0x64a524992838f18c5162882)] ?_
  decide +kernel

theorem step132674 : Forces 13 101 11 [1,0,3,0,6,9,4,0,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step132675 : Forces 13 101 11 [1,10,3,0,6,9,4,0,8,0,5,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step132676 : Forces 13 101 11 [1,0,3,10,6,9,4,0,8,0,5,2] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step132677 : Forces 13 101 11 [1,0,3,0,6,9,4,10,8,0,5,2] [] Required := by
  refine priced 4 [(1,p 0xc94a48b14830e1882)] ?_
  decide +kernel

theorem step132678 : Forces 13 101 11 [1,0,3,0,6,9,4,0,8,10,5,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step73152 : Forces 13 101 10 [1,0,3,0,6,9,4,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step132674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132675⟩, True.intro⟩, step132676⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132677⟩, True.intro⟩, step132678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132679 : Forces 13 101 11 [1,0,3,0,6,0,4,9,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step132680 : Forces 13 101 11 [1,10,3,0,6,0,4,9,8,0,5,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step132681 : Forces 13 101 11 [1,0,3,10,6,0,4,9,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step132682 : Forces 13 101 11 [1,0,3,0,6,10,4,9,8,0,5,2] [] Required := by
  refine priced 4 [(1,p 0xc94a48b14830e1882)] ?_
  decide +kernel

theorem step132683 : Forces 13 101 11 [1,0,3,0,6,0,4,9,8,10,5,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step73153 : Forces 13 101 10 [1,0,3,0,6,0,4,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step132679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132680⟩, True.intro⟩, step132681⟩, True.intro⟩, step132682⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73154 : Forces 13 101 10 [1,0,3,0,6,0,4,0,8,9,5,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step34081 : Forces 13 101 9 [1,0,3,0,6,0,4,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step73149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73150⟩, True.intro⟩, step73151⟩, True.intro⟩, step73152⟩, True.intro⟩, step73153⟩, True.intro⟩, step73154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73155 : Forces 13 101 10 [1,0,3,0,6,0,4,0,0,8,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step73156 : Forces 13 101 10 [1,9,3,0,6,0,4,0,0,8,5,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step73157 : Forces 13 101 10 [1,0,3,9,6,0,4,0,0,8,5,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step73158 : Forces 13 101 10 [1,0,3,0,6,9,4,0,0,8,5,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step73159 : Forces 13 101 10 [1,0,3,0,6,0,4,9,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step73160 : Forces 13 101 10 [1,0,3,0,6,0,4,0,9,8,5,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step34082 : Forces 13 101 9 [1,0,3,0,6,0,4,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step73155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73156⟩, True.intro⟩, step73157⟩, True.intro⟩, step73158⟩, True.intro⟩, step73159⟩, step73160⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15141 : Forces 13 101 8 [1,0,3,0,6,0,4,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step34076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34077⟩, True.intro⟩, step34078⟩, True.intro⟩, step34079⟩, True.intro⟩, step34080⟩, step34081⟩, step34082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6990 : Forces 13 101 7 [1,0,3,0,6,0,4,0,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step15141
  decide +kernel

end Pure13L101
