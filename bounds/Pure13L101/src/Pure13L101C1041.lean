import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7012 : Forces 13 101 7 [1,0,3,0,0,0,5,4,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19659312812939344f1483162882),(1,p 0x1965925281293913cd1083122082),(1,p 0x32ca64a503cd14840e1882)] ?_
  decide +kernel

theorem step7013 : Forces 13 101 7 [1,6,3,0,0,0,5,4,0,0,0,2] [] Required := by
  refine collision 1 3 6 8 9 ?_
  decide +kernel

theorem step7014 : Forces 13 101 7 [1,0,3,6,0,0,5,4,0,0,0,2] [] Required := by
  refine collision 2 4 6 8 9 ?_
  decide +kernel

theorem step15205 : Forces 13 101 8 [1,0,3,0,6,0,5,4,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f1483162882),(1,p 0xcb2c92940949c88e628d1083122082),(1,p 0x1965325281e318a14840e1882)] ?_
  decide +kernel

theorem step15206 : Forces 13 101 8 [1,7,3,0,6,0,5,4,0,0,0,2] [] Required := by
  refine priced 10000 [(217,p 0x65954a4a04a4e44731458a41852082902),(1305,p 0x65954a4a04a4e44731458841842082102),(217,p 0x6595494a04a4e44731458841842082102),(652,p 0x32a9294873182108),(870,p 0xcaa4a52)] ?_
  decide +kernel

theorem step15207 : Forces 13 101 8 [1,0,3,7,6,0,5,4,0,0,0,2] [] Required := by
  refine priced 10000 [(411,p 0x65964c4a0524e4c8314318818c3162882),(222,p 0x65964c4a04a4e4c8314318818c3162882),(126,p 0x32cb25a50252722418a18c4162882),(159,p 0x19657292812939120c5162882),(601,p 0xcb2992941118c50e1882),(32,p 0x32ca64a5018c60e1882),(31,p 0xcaa4a5218c60e1882),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step15208 : Forces 13 101 8 [1,0,3,0,6,7,5,4,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x19659252812938b1483122082),(1,p 0x19655252812938b14830e1882)] ?_
  decide +kernel

theorem step15209 : Forces 13 101 8 [1,0,3,0,6,0,5,4,7,0,0,2] [] Required := by
  refine priced 9998 [(166,p 0x659314918a40c51c992628f1883162882),(622,p 0x659314918a40a51c992628f1883162882),(166,p 0x659314918a40a51c88e628b1483162882),(125,p 0xc94a50f1cc50e1882)] ?_
  decide +kernel

theorem step34199 : Forces 13 101 9 [1,0,3,0,6,0,5,4,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step34200 : Forces 13 101 9 [1,8,3,0,6,0,5,4,0,7,0,2] [] Required := by
  refine collision 0 2 6 8 9 ?_
  decide +kernel

theorem step34201 : Forces 13 101 9 [1,0,3,8,6,0,5,4,0,7,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step34202 : Forces 13 101 9 [1,0,3,0,6,8,5,4,0,7,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step34203 : Forces 13 101 9 [1,0,3,0,6,0,5,4,8,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step209137 : Forces 13 101 12 [1,0,3,0,6,0,5,4,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step209138 : Forces 13 101 12 [1,11,3,0,6,0,5,4,0,7,8,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step209139 : Forces 13 101 12 [1,0,3,11,6,0,5,4,0,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step209140 : Forces 13 101 12 [1,0,3,0,6,11,5,4,0,7,8,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step209141 : Forces 13 101 12 [1,0,3,0,6,0,5,4,11,7,8,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step132748 : Forces 13 101 11 [1,0,3,0,6,0,5,4,0,7,8,2] [] Required := by
  refine splitGap ?_ step209137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209138⟩, True.intro⟩, step209139⟩, True.intro⟩, step209140⟩, True.intro⟩, True.intro⟩, step209141⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73287 : Forces 13 101 10 [1,0,3,0,6,0,5,4,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step132748
  decide +kernel

theorem step34204 : Forces 13 101 9 [1,0,3,0,6,0,5,4,0,7,8,2] [] Required := by
  refine advance 6 8 ?_ step73287
  decide +kernel

theorem step15210 : Forces 13 101 8 [1,0,3,0,6,0,5,4,0,7,0,2] [] Required := by
  refine splitGap ?_ step34199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34200⟩, True.intro⟩, step34201⟩, True.intro⟩, step34202⟩, True.intro⟩, True.intro⟩, step34203⟩, True.intro⟩, step34204⟩, True.intro⟩
  decide +kernel

theorem step15211 : Forces 13 101 8 [1,0,3,0,6,0,5,4,0,0,7,2] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step7015 : Forces 13 101 7 [1,0,3,0,6,0,5,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step15205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15206⟩, True.intro⟩, step15207⟩, True.intro⟩, step15208⟩, True.intro⟩, True.intro⟩, step15209⟩, step15210⟩, step15211⟩, True.intro⟩
  decide +kernel

theorem step7016 : Forces 13 101 7 [1,0,3,0,0,6,5,4,0,0,0,2] [] Required := by
  refine priced 10000 [(497,p 0xcb2c98940c49c624c45120831a3082),(45,p 0xcb2c98940b49c524c44f1c83122082),(136,p 0x32ca64a5034b10830e1882),(135,p 0xcb2992940d14840e1882),(136,p 0x32c92948b10840e1882),(647,p 0x32a92948b10840e1882),(136,p 0xcaa4a5210840e1882)] ?_
  decide +kernel

theorem step7017 : Forces 13 101 7 [1,0,3,0,0,0,5,4,6,0,0,2] [] Required := by
  refine priced 10001 [(417,p 0xcb26292314818a3934cf1483162882),(139,p 0x659314918a41344f1483162882),(416,p 0x659314918a41344b1483162882),(556,p 0x18b5912c910830e1882)] ?_
  decide +kernel

theorem step15212 : Forces 13 101 8 [1,0,3,0,0,0,5,4,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f1483162882),(1,p 0xc98b51925281293913cd1083122082),(1,p 0x19316a264a503cd14840e1882)] ?_
  decide +kernel

theorem step15213 : Forces 13 101 8 [1,7,3,0,0,0,5,4,0,6,0,2] [] Required := by
  refine priced 10000 [(217,p 0x64c5a8a94940949c89e58a41852082902),(1305,p 0x64c5a8a94940949c89e58841842082102),(217,p 0x64c5a8a92940949c89e58841842082102),(652,p 0x18b5894a47962108),(870,p 0x18b5894a4294a)] ?_
  decide +kernel

theorem step15214 : Forces 13 101 8 [1,0,3,7,0,0,5,4,0,6,0,2] [] Required := by
  refine priced 10003 [(187,p 0x64c5a8c98940c49cca2414820a3162882),(74,p 0x64c5a8c98940c49c9a2394814a3162882),(75,p 0x64c5a8c98940c49c89e294814a3162882),(74,p 0x64c5a8c98940949c89e294814a3162882),(1120,p 0x64c5a8a92940949c89e294814a3122082),(597,p 0x62d6)] ?_
  decide +kernel

theorem step34205 : Forces 13 101 9 [1,0,3,0,7,0,5,4,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step34206 : Forces 13 101 9 [1,8,3,0,7,0,5,4,0,6,0,2] [] Required := by
  refine collision 0 2 6 8 9 ?_
  decide +kernel

theorem step34207 : Forces 13 101 9 [1,0,3,8,7,0,5,4,0,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step34208 : Forces 13 101 9 [1,0,3,0,7,8,5,4,0,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step34209 : Forces 13 101 9 [1,0,3,0,7,0,5,4,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step209142 : Forces 13 101 12 [1,0,3,0,7,0,5,4,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step209143 : Forces 13 101 12 [1,11,3,0,7,0,5,4,0,6,8,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step209144 : Forces 13 101 12 [1,0,3,11,7,0,5,4,0,6,8,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step209145 : Forces 13 101 12 [1,0,3,0,7,11,5,4,0,6,8,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step209146 : Forces 13 101 12 [1,0,3,0,7,0,5,4,11,6,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step132749 : Forces 13 101 11 [1,0,3,0,7,0,5,4,0,6,8,2] [] Required := by
  refine splitGap ?_ step209142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209143⟩, True.intro⟩, step209144⟩, True.intro⟩, step209145⟩, True.intro⟩, True.intro⟩, step209146⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73288 : Forces 13 101 10 [1,0,3,0,7,0,5,4,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step132749
  decide +kernel

theorem step34210 : Forces 13 101 9 [1,0,3,0,7,0,5,4,0,6,8,2] [] Required := by
  refine advance 6 8 ?_ step73288
  decide +kernel

theorem step15215 : Forces 13 101 8 [1,0,3,0,7,0,5,4,0,6,0,2] [] Required := by
  refine splitGap ?_ step34205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34206⟩, True.intro⟩, step34207⟩, True.intro⟩, step34208⟩, True.intro⟩, True.intro⟩, step34209⟩, True.intro⟩, step34210⟩, True.intro⟩
  decide +kernel

theorem step15216 : Forces 13 101 8 [1,0,3,0,0,7,5,4,0,6,0,2] [] Required := by
  refine priced 10000 [(326,p 0x64c5a8c98940c49c624c55120831e3882),(435,p 0x19316a2a4a5034b10830e1882),(652,p 0x19316a2a4a5034910830e1882),(435,p 0x64c5a8992940d10840e1882)] ?_
  decide +kernel

theorem step15217 : Forces 13 101 8 [1,0,3,0,0,0,5,4,7,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f1483162882),(1,p 0x19316a18b4913cd1083122082),(1,p 0x3262d43cd14840e1882)] ?_
  decide +kernel

theorem step15218 : Forces 13 101 8 [1,0,3,0,0,0,5,4,0,6,7,2] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step7018 : Forces 13 101 7 [1,0,3,0,0,0,5,4,0,6,0,2] [] Required := by
  refine splitGap ?_ step15212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15213⟩, True.intro⟩, step15214⟩, step15215⟩, step15216⟩, True.intro⟩, True.intro⟩, step15217⟩, True.intro⟩, step15218⟩, True.intro⟩
  decide +kernel

theorem step15219 : Forces 13 101 8 [1,0,3,0,0,0,5,4,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x659312812939344f1483162882),(1,p 0x65925281293913cd1083122082),(1,p 0xca64a503cd14840e1882)] ?_
  decide +kernel

theorem step15220 : Forces 13 101 8 [1,7,3,0,0,0,5,4,0,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step15221 : Forces 13 101 8 [1,0,3,7,0,0,5,4,0,0,6,2] [] Required := by
  refine priced 10007 [(455,p 0x32c98940c49caa2414820a31a3082),(909,p 0x32a92940949c896294814a3122082)] ?_
  decide +kernel

theorem step132750 : Forces 13 101 11 [1,0,3,0,7,0,5,4,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step301453 : Forces 13 101 13 [1,10,3,0,7,0,5,4,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step301454 : Forces 13 101 13 [1,10,3,12,7,0,5,4,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step301455 : Forces 13 101 13 [1,10,3,0,7,12,5,4,0,0,6,2] [] Required := by
  refine priced 10000 [(1667,p 0xca64a502527162906),(1666,p 0x194c94a02908),(1667,p 0x4a52)] ?_
  decide +kernel

theorem step301456 : Forces 13 101 13 [1,10,3,0,7,0,5,4,12,0,6,2] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520628e4c931488e41852082902),(277,p 0xc98a48c520628e4c931468c41852082902)] ?_
  decide +kernel

theorem step438134 : Forces 13 101 16 [1,10,3,0,7,0,5,4,0,12,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step438135 : Forces 13 101 16 [1,10,3,15,7,0,5,4,0,12,6,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step438136 : Forces 13 101 16 [1,10,3,0,7,15,5,4,0,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step446425 : Forces 13 101 17 [1,10,3,0,7,0,5,4,15,12,6,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step446426 : Forces 13 101 17 [1,10,3,16,7,0,5,4,15,12,6,2] [] Required := by
  refine collision 0 5 7 11 37 ?_
  decide +kernel

theorem step449813 : Forces 13 101 18 [1,10,3,0,7,16,5,4,15,12,6,2] [17] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step449814 : Forces 13 101 18 [1,10,3,17,7,16,5,4,15,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step446427 : Forces 13 101 17 [1,10,3,0,7,16,5,4,15,12,6,2] [] Required := by
  refine splitGap ?_ step449813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449814⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438137 : Forces 13 101 16 [1,10,3,0,7,0,5,4,15,12,6,2] [] Required := by
  refine splitGap ?_ step446425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446426⟩, True.intro⟩, step446427⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417475 : Forces 13 101 15 [1,10,3,0,7,0,5,4,0,12,6,2] [] Required := by
  refine splitGap ?_ step438134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438135⟩, True.intro⟩, step438136⟩, True.intro⟩, True.intro⟩, step438137⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376101 : Forces 13 101 14 [1,10,3,0,7,0,5,4,0,12,6,2] [] Required := by
  refine advance 0 3 ?_ step417475
  decide +kernel

theorem step301457 : Forces 13 101 13 [1,10,3,0,7,0,5,4,0,12,6,2] [] Required := by
  refine advance 1 3 ?_ step376101
  decide +kernel

theorem step209147 : Forces 13 101 12 [1,10,3,0,7,0,5,4,0,0,6,2] [] Required := by
  refine splitGap ?_ step301453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step301454⟩, True.intro⟩, step301455⟩, True.intro⟩, True.intro⟩, step301456⟩, step301457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132751 : Forces 13 101 11 [1,10,3,0,7,0,5,4,0,0,6,2] [] Required := by
  refine advance 0 2 ?_ step209147
  decide +kernel

theorem step132752 : Forces 13 101 11 [1,0,3,10,7,0,5,4,0,0,6,2] [] Required := by
  refine priced 10000 [(476,p 0x1964c4a0624e4c8314418820c3162882),(536,p 0x65525281293911cc5122082),(178,p 0x195494a04a4e1cc6122082),(298,p 0xca64a501cc60e1882),(179,p 0xca64a5018c60e1882)] ?_
  decide +kernel

theorem step132753 : Forces 13 101 11 [1,0,3,0,7,10,5,4,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x659252812938b1483122082),(1,p 0x655252812938b14830e1882)] ?_
  decide +kernel

theorem step132754 : Forces 13 101 11 [1,0,3,0,7,0,5,4,10,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x19314918a40c51c992628f1883162882),(1,p 0x64a52488e628b14830e1882)] ?_
  decide +kernel

theorem step209148 : Forces 13 101 12 [1,0,3,0,7,0,5,4,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step376102 : Forces 13 101 14 [1,11,3,0,7,0,5,4,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step376103 : Forces 13 101 14 [1,11,3,13,7,0,5,4,0,10,6,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step376104 : Forces 13 101 14 [1,11,3,0,7,13,5,4,0,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step376105 : Forces 13 101 14 [1,11,3,0,7,0,5,4,13,10,6,2] [] Required := by
  refine priced 10 [(1,p 0x44831468c41852082902),(2,p 0x318c)] ?_
  decide +kernel

theorem step301458 : Forces 13 101 13 [1,11,3,0,7,0,5,4,0,10,6,2] [] Required := by
  refine splitGap ?_ step376102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376103⟩, True.intro⟩, step376104⟩, True.intro⟩, True.intro⟩, step376105⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209149 : Forces 13 101 12 [1,11,3,0,7,0,5,4,0,10,6,2] [] Required := by
  refine advance 0 2 ?_ step301458
  decide +kernel

theorem step209150 : Forces 13 101 12 [1,0,3,11,7,0,5,4,0,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step209151 : Forces 13 101 12 [1,0,3,0,7,11,5,4,0,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step209152 : Forces 13 101 12 [1,0,3,0,7,0,5,4,11,10,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step132755 : Forces 13 101 11 [1,0,3,0,7,0,5,4,0,10,6,2] [] Required := by
  refine splitGap ?_ step209148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209149⟩, True.intro⟩, step209150⟩, True.intro⟩, step209151⟩, True.intro⟩, True.intro⟩, step209152⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73289 : Forces 13 101 10 [1,0,3,0,7,0,5,4,0,0,6,2] [] Required := by
  refine splitGap ?_ step132750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132751⟩, True.intro⟩, step132752⟩, True.intro⟩, step132753⟩, True.intro⟩, True.intro⟩, step132754⟩, step132755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34211 : Forces 13 101 9 [1,0,3,0,7,0,5,4,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step73289
  decide +kernel

theorem step15222 : Forces 13 101 8 [1,0,3,0,7,0,5,4,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step34211
  decide +kernel

theorem step15223 : Forces 13 101 8 [1,0,3,0,0,7,5,4,0,0,6,2] [] Required := by
  refine priced 10003 [(92,p 0x32c98940c49c624c4d120831e3882),(917,p 0x32c94940949c4a4c44d1483122082),(230,p 0xca64a503c91083122082),(206,p 0xca64a503c910830e1882),(229,p 0x324a5234910830e1882),(69,p 0x62942c910830e1882)] ?_
  decide +kernel

theorem step15224 : Forces 13 101 8 [1,0,3,0,0,0,5,4,7,0,6,2] [] Required := by
  refine priced 10000 [(667,p 0x326292314818a3934cf1483162882),(166,p 0x326292314818a3934cf1483122082),(334,p 0x112c910830e1882),(333,p 0x3cb10840e1882),(500,p 0xb10840a1082)] ?_
  decide +kernel

theorem step15225 : Forces 13 101 8 [1,0,3,0,0,0,5,4,0,7,6,2] [] Required := by
  refine priced 10000 [(435,p 0x19312818939344f1c83162882),(217,p 0x19312818939344f1883162882),(326,p 0x992941134910830e1882),(870,p 0x12948f2c910830e1882),(869,p 0x294a)] ?_
  decide +kernel

theorem step7019 : Forces 13 101 7 [1,0,3,0,0,0,5,4,0,0,6,2] [] Required := by
  refine splitGap ?_ step15219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15220⟩, True.intro⟩, step15221⟩, step15222⟩, step15223⟩, True.intro⟩, True.intro⟩, step15224⟩, step15225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2829 : Forces 13 101 6 [1,0,3,0,0,0,5,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step7012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7013⟩, True.intro⟩, step7014⟩, step7015⟩, step7016⟩, True.intro⟩, True.intro⟩, step7017⟩, step7018⟩, step7019⟩, True.intro⟩
  decide +kernel

theorem step2830 : Forces 13 101 6 [1,0,3,0,0,0,0,4,5,0,0,2] [] Required := by
  refine priced 10004 [(902,p 0x1964c524629055344d1883162882),(82,p 0x1964c52462904d344b1483122082),(82,p 0xcae52924d134910830e1882),(164,p 0x62d644f2c910830e1882),(163,p 0x62d63cd14a50e1882),(164,p 0x18b58f18c60e1882)] ?_
  decide +kernel

end Pure13L101
