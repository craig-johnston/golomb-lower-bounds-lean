import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6963 : Forces 13 101 7 [1,0,3,0,0,0,4,5,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19659312812939344f1483162882),(1,p 0x1965925281293913cd1083122082),(1,p 0x32ca64a503cd14840e1882)] ?_
  decide +kernel

theorem step6964 : Forces 13 101 7 [1,6,3,0,0,0,4,5,0,0,0,2] [] Required := by
  refine collision 1 3 6 8 9 ?_
  decide +kernel

theorem step6965 : Forces 13 101 7 [1,0,3,6,0,0,4,5,0,0,0,2] [] Required := by
  refine collision 2 4 6 8 9 ?_
  decide +kernel

theorem step15077 : Forces 13 101 8 [1,0,3,0,6,0,4,5,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f1483162882),(1,p 0xcb2c92940949c88e628d1083122082),(1,p 0x1965325281e318a14840e1882)] ?_
  decide +kernel

theorem step15078 : Forces 13 101 8 [1,7,3,0,6,0,4,5,0,0,0,2] [] Required := by
  refine priced 10000 [(217,p 0x65954a4a04a4e44731458a41852082902),(1305,p 0x65954a4a04a4e44731458841842082102),(217,p 0x6595494a04a4e44731458841842082102),(652,p 0x32a9294873182108),(870,p 0xcaa4a52)] ?_
  decide +kernel

theorem step15079 : Forces 13 101 8 [1,0,3,7,6,0,4,5,0,0,0,2] [] Required := by
  refine priced 10000 [(411,p 0x65964c4a0524e4c8314318818c3162882),(222,p 0x65964c4a04a4e4c8314318818c3162882),(126,p 0x32cb25a50252722418a18c4162882),(159,p 0x19657292812939120c5162882),(601,p 0xcb2992941118c50e1882),(32,p 0x32ca64a5018c60e1882),(31,p 0xcaa4a5218c60e1882),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step15080 : Forces 13 101 8 [1,0,3,0,6,7,4,5,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x19659252812938b1483122082),(1,p 0x19655252812938b14830e1882)] ?_
  decide +kernel

theorem step15081 : Forces 13 101 8 [1,0,3,0,6,0,4,5,7,0,0,2] [] Required := by
  refine priced 9998 [(166,p 0x659314918a40c51c992628f1883162882),(622,p 0x659314918a40a51c992628f1883162882),(166,p 0x659314918a40a51c88e628b1483162882),(125,p 0xc94a50f1cc50e1882)] ?_
  decide +kernel

theorem step34022 : Forces 13 101 9 [1,0,3,0,6,0,4,5,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step34023 : Forces 13 101 9 [1,8,3,0,6,0,4,5,0,7,0,2] [] Required := by
  refine collision 0 2 6 8 9 ?_
  decide +kernel

theorem step34024 : Forces 13 101 9 [1,0,3,8,6,0,4,5,0,7,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step34025 : Forces 13 101 9 [1,0,3,0,6,8,4,5,0,7,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step34026 : Forces 13 101 9 [1,0,3,0,6,0,4,5,8,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step209058 : Forces 13 101 12 [1,0,3,0,6,0,4,5,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step209059 : Forces 13 101 12 [1,11,3,0,6,0,4,5,0,7,8,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step209060 : Forces 13 101 12 [1,0,3,11,6,0,4,5,0,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step209061 : Forces 13 101 12 [1,0,3,0,6,11,4,5,0,7,8,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step209062 : Forces 13 101 12 [1,0,3,0,6,0,4,5,11,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step132626 : Forces 13 101 11 [1,0,3,0,6,0,4,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step209058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209059⟩, True.intro⟩, step209060⟩, True.intro⟩, step209061⟩, True.intro⟩, True.intro⟩, step209062⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73101 : Forces 13 101 10 [1,0,3,0,6,0,4,5,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step132626
  decide +kernel

theorem step34027 : Forces 13 101 9 [1,0,3,0,6,0,4,5,0,7,8,2] [] Required := by
  refine advance 6 8 ?_ step73101
  decide +kernel

theorem step15082 : Forces 13 101 8 [1,0,3,0,6,0,4,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step34022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34023⟩, True.intro⟩, step34024⟩, True.intro⟩, step34025⟩, True.intro⟩, True.intro⟩, step34026⟩, True.intro⟩, step34027⟩, True.intro⟩
  decide +kernel

theorem step15083 : Forces 13 101 8 [1,0,3,0,6,0,4,5,0,0,7,2] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step6966 : Forces 13 101 7 [1,0,3,0,6,0,4,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step15077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15078⟩, True.intro⟩, step15079⟩, True.intro⟩, step15080⟩, True.intro⟩, True.intro⟩, step15081⟩, step15082⟩, step15083⟩, True.intro⟩
  decide +kernel

theorem step6967 : Forces 13 101 7 [1,0,3,0,0,6,4,5,0,0,0,2] [] Required := by
  refine priced 10000 [(497,p 0xcb2c98940c49c624c45120831a3082),(45,p 0xcb2c98940b49c524c44f1c83122082),(136,p 0x32ca64a5034b10830e1882),(135,p 0xcb2992940d14840e1882),(136,p 0x32c92948b10840e1882),(647,p 0x32a92948b10840e1882),(136,p 0xcaa4a5210840e1882)] ?_
  decide +kernel

theorem step6968 : Forces 13 101 7 [1,0,3,0,0,0,4,5,6,0,0,2] [] Required := by
  refine priced 10001 [(417,p 0xcb26292314818a3934cf1483162882),(139,p 0x659314918a41344f1483162882),(416,p 0x659314918a41344b1483162882),(556,p 0x18b5912c910830e1882)] ?_
  decide +kernel

theorem step15084 : Forces 13 101 8 [1,0,3,0,0,0,4,5,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f1483162882),(1,p 0xc98b51925281293913cd1083122082),(1,p 0x19316a264a503cd14840e1882)] ?_
  decide +kernel

theorem step15085 : Forces 13 101 8 [1,7,3,0,0,0,4,5,0,6,0,2] [] Required := by
  refine priced 10000 [(217,p 0x64c5a8a94940949c89e58a41852082902),(1305,p 0x64c5a8a94940949c89e58841842082102),(217,p 0x64c5a8a92940949c89e58841842082102),(652,p 0x18b5894a47962108),(870,p 0x18b5894a4294a)] ?_
  decide +kernel

theorem step15086 : Forces 13 101 8 [1,0,3,7,0,0,4,5,0,6,0,2] [] Required := by
  refine priced 10003 [(187,p 0x64c5a8c98940c49cca2414820a3162882),(74,p 0x64c5a8c98940c49c9a2394814a3162882),(75,p 0x64c5a8c98940c49c89e294814a3162882),(74,p 0x64c5a8c98940949c89e294814a3162882),(1120,p 0x64c5a8a92940949c89e294814a3122082),(597,p 0x62d6)] ?_
  decide +kernel

theorem step34028 : Forces 13 101 9 [1,0,3,0,7,0,4,5,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step34029 : Forces 13 101 9 [1,8,3,0,7,0,4,5,0,6,0,2] [] Required := by
  refine collision 0 2 6 8 9 ?_
  decide +kernel

theorem step34030 : Forces 13 101 9 [1,0,3,8,7,0,4,5,0,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step34031 : Forces 13 101 9 [1,0,3,0,7,8,4,5,0,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step34032 : Forces 13 101 9 [1,0,3,0,7,0,4,5,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step209063 : Forces 13 101 12 [1,0,3,0,7,0,4,5,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step209064 : Forces 13 101 12 [1,11,3,0,7,0,4,5,0,6,8,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step209065 : Forces 13 101 12 [1,0,3,11,7,0,4,5,0,6,8,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step209066 : Forces 13 101 12 [1,0,3,0,7,11,4,5,0,6,8,2] [] Required := by
  refine priced 16 [(1,p 0x19292812938d18830e1882),(1,p 0xa92940b14830e1882),(2,p 0xa92940b10830e1882)] ?_
  decide +kernel

theorem step209067 : Forces 13 101 12 [1,0,3,0,7,0,4,5,11,6,8,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step132627 : Forces 13 101 11 [1,0,3,0,7,0,4,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step209063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209064⟩, True.intro⟩, step209065⟩, True.intro⟩, step209066⟩, True.intro⟩, True.intro⟩, step209067⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73102 : Forces 13 101 10 [1,0,3,0,7,0,4,5,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step132627
  decide +kernel

theorem step34033 : Forces 13 101 9 [1,0,3,0,7,0,4,5,0,6,8,2] [] Required := by
  refine advance 6 8 ?_ step73102
  decide +kernel

theorem step15087 : Forces 13 101 8 [1,0,3,0,7,0,4,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step34028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34029⟩, True.intro⟩, step34030⟩, True.intro⟩, step34031⟩, True.intro⟩, True.intro⟩, step34032⟩, True.intro⟩, step34033⟩, True.intro⟩
  decide +kernel

theorem step15088 : Forces 13 101 8 [1,0,3,0,0,7,4,5,0,6,0,2] [] Required := by
  refine priced 10000 [(326,p 0x64c5a8c98940c49c624c55120831e3882),(435,p 0x19316a2a4a5034b10830e1882),(652,p 0x19316a2a4a5034910830e1882),(435,p 0x64c5a8992940d10840e1882)] ?_
  decide +kernel

theorem step15089 : Forces 13 101 8 [1,0,3,0,0,0,4,5,7,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f1483162882),(1,p 0x19316a18b4913cd1083122082),(1,p 0x3262d43cd14840e1882)] ?_
  decide +kernel

theorem step15090 : Forces 13 101 8 [1,0,3,0,0,0,4,5,0,6,7,2] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step6969 : Forces 13 101 7 [1,0,3,0,0,0,4,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step15084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15085⟩, True.intro⟩, step15086⟩, step15087⟩, step15088⟩, True.intro⟩, True.intro⟩, step15089⟩, True.intro⟩, step15090⟩, True.intro⟩
  decide +kernel

theorem step15091 : Forces 13 101 8 [1,0,3,0,0,0,4,5,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x659312812939344f1483162882),(1,p 0x65925281293913cd1083122082),(1,p 0xca64a503cd14840e1882)] ?_
  decide +kernel

theorem step15092 : Forces 13 101 8 [1,7,3,0,0,0,4,5,0,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step15093 : Forces 13 101 8 [1,0,3,7,0,0,4,5,0,0,6,2] [] Required := by
  refine priced 10007 [(455,p 0x32c98940c49caa2414820a31a3082),(909,p 0x32a92940949c896294814a3122082)] ?_
  decide +kernel

theorem step132628 : Forces 13 101 11 [1,0,3,0,7,0,4,5,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step301420 : Forces 13 101 13 [1,10,3,0,7,0,4,5,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step301421 : Forces 13 101 13 [1,10,3,12,7,0,4,5,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step301422 : Forces 13 101 13 [1,10,3,0,7,12,4,5,0,0,6,2] [] Required := by
  refine priced 10000 [(1667,p 0xca64a502527162906),(1666,p 0x194c94a02908),(1667,p 0x4a52)] ?_
  decide +kernel

theorem step301423 : Forces 13 101 13 [1,10,3,0,7,0,4,5,12,0,6,2] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520628e4c931488e41852082902),(416,p 0xc98a48c520628e4c931478c41852082902)] ?_
  decide +kernel

theorem step438080 : Forces 13 101 16 [1,10,3,0,7,0,4,5,0,12,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step438081 : Forces 13 101 16 [1,10,3,15,7,0,4,5,0,12,6,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step446382 : Forces 13 101 17 [1,10,3,0,7,15,4,5,0,12,6,2] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step446383 : Forces 13 101 17 [1,10,3,16,7,15,4,5,0,12,6,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step449806 : Forces 13 101 18 [1,10,3,0,7,15,4,5,16,12,6,2] [17] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step449807 : Forces 13 101 18 [1,10,3,17,7,15,4,5,16,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step446384 : Forces 13 101 17 [1,10,3,0,7,15,4,5,16,12,6,2] [] Required := by
  refine splitGap ?_ step449806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449807⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438082 : Forces 13 101 16 [1,10,3,0,7,15,4,5,0,12,6,2] [] Required := by
  refine splitGap ?_ step446382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446383⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446384⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438083 : Forces 13 101 16 [1,10,3,0,7,0,4,5,15,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step417423 : Forces 13 101 15 [1,10,3,0,7,0,4,5,0,12,6,2] [] Required := by
  refine splitGap ?_ step438080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438081⟩, True.intro⟩, step438082⟩, True.intro⟩, True.intro⟩, step438083⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376071 : Forces 13 101 14 [1,10,3,0,7,0,4,5,0,12,6,2] [] Required := by
  refine advance 0 3 ?_ step417423
  decide +kernel

theorem step301424 : Forces 13 101 13 [1,10,3,0,7,0,4,5,0,12,6,2] [] Required := by
  refine advance 1 3 ?_ step376071
  decide +kernel

theorem step209068 : Forces 13 101 12 [1,10,3,0,7,0,4,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step301420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step301421⟩, True.intro⟩, step301422⟩, True.intro⟩, True.intro⟩, step301423⟩, step301424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132629 : Forces 13 101 11 [1,10,3,0,7,0,4,5,0,0,6,2] [] Required := by
  refine advance 0 2 ?_ step209068
  decide +kernel

theorem step132630 : Forces 13 101 11 [1,0,3,10,7,0,4,5,0,0,6,2] [] Required := by
  refine priced 10000 [(476,p 0x1964c4a0624e4c8314418820c3162882),(536,p 0x65525281293911cc5122082),(178,p 0x195494a04a4e1cc6122082),(298,p 0xca64a501cc60e1882),(179,p 0xca64a5018c60e1882)] ?_
  decide +kernel

theorem step132631 : Forces 13 101 11 [1,0,3,0,7,10,4,5,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x659252812938b1483122082),(1,p 0x655252812938b14830e1882)] ?_
  decide +kernel

theorem step132632 : Forces 13 101 11 [1,0,3,0,7,0,4,5,10,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x19314918a40c51c992628f1883162882),(1,p 0x64a52488e628b14830e1882)] ?_
  decide +kernel

theorem step209069 : Forces 13 101 12 [1,0,3,0,7,0,4,5,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step376072 : Forces 13 101 14 [1,11,3,0,7,0,4,5,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step376073 : Forces 13 101 14 [1,11,3,13,7,0,4,5,0,10,6,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step376074 : Forces 13 101 14 [1,11,3,0,7,13,4,5,0,10,6,2] [] Required := by
  refine priced 10000 [(833,p 0x4c94a058a41842082102),(2500,p 0x132528122106),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step376075 : Forces 13 101 14 [1,11,3,0,7,0,4,5,13,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step301425 : Forces 13 101 13 [1,11,3,0,7,0,4,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step376072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376073⟩, True.intro⟩, step376074⟩, True.intro⟩, True.intro⟩, step376075⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209070 : Forces 13 101 12 [1,11,3,0,7,0,4,5,0,10,6,2] [] Required := by
  refine advance 0 2 ?_ step301425
  decide +kernel

theorem step209071 : Forces 13 101 12 [1,0,3,11,7,0,4,5,0,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step209072 : Forces 13 101 12 [1,0,3,0,7,11,4,5,0,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step209073 : Forces 13 101 12 [1,0,3,0,7,0,4,5,11,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step132633 : Forces 13 101 11 [1,0,3,0,7,0,4,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step209069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209070⟩, True.intro⟩, step209071⟩, True.intro⟩, step209072⟩, True.intro⟩, True.intro⟩, step209073⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73103 : Forces 13 101 10 [1,0,3,0,7,0,4,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step132628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132629⟩, True.intro⟩, step132630⟩, True.intro⟩, step132631⟩, True.intro⟩, True.intro⟩, step132632⟩, step132633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34034 : Forces 13 101 9 [1,0,3,0,7,0,4,5,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step73103
  decide +kernel

theorem step15094 : Forces 13 101 8 [1,0,3,0,7,0,4,5,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step34034
  decide +kernel

theorem step15095 : Forces 13 101 8 [1,0,3,0,0,7,4,5,0,0,6,2] [] Required := by
  refine priced 10003 [(92,p 0x32c98940c49c624c4d120831e3882),(917,p 0x32c94940949c4a4c44d1483122082),(230,p 0xca64a503c91083122082),(206,p 0xca64a503c910830e1882),(229,p 0x324a5234910830e1882),(69,p 0x62942c910830e1882)] ?_
  decide +kernel

theorem step15096 : Forces 13 101 8 [1,0,3,0,0,0,4,5,7,0,6,2] [] Required := by
  refine priced 10000 [(667,p 0x326292314818a3934cf1483162882),(166,p 0x326292314818a3934cf1483122082),(334,p 0x112c910830e1882),(333,p 0x3cb10840e1882),(500,p 0xb10840a1082)] ?_
  decide +kernel

theorem step15097 : Forces 13 101 8 [1,0,3,0,0,0,4,5,0,7,6,2] [] Required := by
  refine priced 10000 [(435,p 0x19312818939344f1c83162882),(217,p 0x19312818939344f1883162882),(326,p 0x992941134910830e1882),(870,p 0x12948f2c910830e1882),(869,p 0x294a)] ?_
  decide +kernel

theorem step6970 : Forces 13 101 7 [1,0,3,0,0,0,4,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step15091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15092⟩, True.intro⟩, step15093⟩, step15094⟩, step15095⟩, True.intro⟩, True.intro⟩, step15096⟩, step15097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2820 : Forces 13 101 6 [1,0,3,0,0,0,4,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step6963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6964⟩, True.intro⟩, step6965⟩, step6966⟩, step6967⟩, True.intro⟩, True.intro⟩, step6968⟩, step6969⟩, step6970⟩, True.intro⟩
  decide +kernel

end Pure13L101
