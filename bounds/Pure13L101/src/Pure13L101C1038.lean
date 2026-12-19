import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step34083 : Forces 13 101 9 [1,0,3,0,0,6,4,0,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f1483162882),(1,p 0x6594c941c420c3cd1083122082),(1,p 0xca6990838d14840e1882)] ?_
  decide +kernel

theorem step34084 : Forces 13 101 9 [1,8,3,0,0,6,4,0,0,0,5,2] [] Required := by
  refine priced 10001 [(1667,p 0x65344841c7922106),(1666,p 0x55344841c5922106),(1667,p 0x154d12107162108),(1667,p 0x152529162108)] ?_
  decide +kernel

theorem step34085 : Forces 13 101 9 [1,0,3,8,0,6,4,0,0,0,5,2] [] Required := by
  refine priced 10001 [(278,p 0x32caa4a0e25062239481ca3122082),(555,p 0x32caa4a0e25061e314818a3122082),(445,p 0x32ca64a0e21061e314814a3122082),(166,p 0x6534c841c420c18a5122082),(334,p 0x65344841c420c14a50e1882)] ?_
  decide +kernel

theorem step73161 : Forces 13 101 10 [1,0,3,0,8,6,4,0,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step73162 : Forces 13 101 10 [1,9,3,0,8,6,4,0,0,0,5,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step73163 : Forces 13 101 10 [1,0,3,9,8,6,4,0,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step73164 : Forces 13 101 10 [1,0,3,0,8,6,4,9,0,0,5,2] [] Required := by
  refine priced 9998 [(185,p 0x1964c4a0624e292612929120831a3082),(926,p 0x655252812938b14830e1882),(556,p 0x655252812938b10830e1882),(185,p 0x653252812938b10830e1882),(370,p 0x32992940b10830e1882)] ?_
  decide +kernel

theorem step209098 : Forces 13 101 12 [1,0,3,0,8,6,4,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step209099 : Forces 13 101 12 [1,11,3,0,8,6,4,0,9,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step209100 : Forces 13 101 12 [1,0,3,11,8,6,4,0,9,0,5,2] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step209101 : Forces 13 101 12 [1,0,3,0,8,6,4,11,9,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520628e314618a29120831e3882)] ?_
  decide +kernel

theorem step209102 : Forces 13 101 12 [1,0,3,0,8,6,4,0,9,11,5,2] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step132684 : Forces 13 101 11 [1,0,3,0,8,6,4,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step209098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209099⟩, True.intro⟩, step209100⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209101⟩, True.intro⟩, step209102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73165 : Forces 13 101 10 [1,0,3,0,8,6,4,0,9,0,5,2] [] Required := by
  refine advance 5 7 ?_ step132684
  decide +kernel

theorem step73166 : Forces 13 101 10 [1,0,3,0,8,6,4,0,0,9,5,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step34086 : Forces 13 101 9 [1,0,3,0,8,6,4,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step73161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73162⟩, True.intro⟩, step73163⟩, True.intro⟩, True.intro⟩, True.intro⟩, step73164⟩, step73165⟩, step73166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34087 : Forces 13 101 9 [1,0,3,0,0,6,4,8,0,0,5,2] [] Required := by
  refine priced 9998 [(333,p 0x32c98940c49c624c4d120831a3082),(1000,p 0x194c94a04a4e34b10830e1882),(334,p 0xca64a5034b10830e1882),(333,p 0xca64a502c910830e1882)] ?_
  decide +kernel

theorem step73167 : Forces 13 101 10 [1,0,3,0,0,6,4,0,8,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step73168 : Forces 13 101 10 [1,9,3,0,0,6,4,0,8,0,5,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step73169 : Forces 13 101 10 [1,0,3,9,0,6,4,0,8,0,5,2] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e314818a3122082),(834,p 0xc98a493250710830f18a4122082)] ?_
  decide +kernel

theorem step209103 : Forces 13 101 12 [1,0,3,0,9,6,4,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step209104 : Forces 13 101 12 [1,11,3,0,9,6,4,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step209105 : Forces 13 101 12 [1,0,3,11,9,6,4,0,8,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step209106 : Forces 13 101 12 [1,0,3,0,9,6,4,11,8,0,5,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step209107 : Forces 13 101 12 [1,0,3,0,9,6,4,0,8,11,5,2] [] Required := by
  refine collision 4 7 8 10 19 ?_
  decide +kernel

theorem step132685 : Forces 13 101 11 [1,0,3,0,9,6,4,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step209103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209104⟩, True.intro⟩, step209105⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209106⟩, True.intro⟩, step209107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73170 : Forces 13 101 10 [1,0,3,0,9,6,4,0,8,0,5,2] [] Required := by
  refine advance 5 7 ?_ step132685
  decide +kernel

theorem step73171 : Forces 13 101 10 [1,0,3,0,0,6,4,9,8,0,5,2] [] Required := by
  refine priced 10000 [(714,p 0x64c524529044d1883122082),(476,p 0x3262923cd1083122082),(477,p 0x3252923c910830e1882),(238,p 0x529434910830e1882)] ?_
  decide +kernel

theorem step73172 : Forces 13 101 10 [1,0,3,0,0,6,4,0,8,9,5,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step34088 : Forces 13 101 9 [1,0,3,0,0,6,4,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step73167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73168⟩, True.intro⟩, step73169⟩, step73170⟩, True.intro⟩, True.intro⟩, step73171⟩, True.intro⟩, step73172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73173 : Forces 13 101 10 [1,0,3,0,0,6,4,0,0,8,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f1483162882),(1,p 0x194c941c420c3cd1083122082),(1,p 0x26990838d14840e1882)] ?_
  decide +kernel

theorem step73174 : Forces 13 101 10 [1,9,3,0,0,6,4,0,0,8,5,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step73175 : Forces 13 101 10 [1,0,3,9,0,6,4,0,0,8,5,2] [] Required := by
  refine priced 10002 [(57,p 0xcb2620e29062239481ca3122082),(460,p 0xcaa4a0e25062239481ca3122082),(690,p 0xcaa4a0e21061e314814a3122082),(690,p 0x9a2420e14a50e1882)] ?_
  decide +kernel

theorem step73176 : Forces 13 101 10 [1,0,3,0,9,6,4,0,0,8,5,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step73177 : Forces 13 101 10 [1,0,3,0,0,6,4,9,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step73178 : Forces 13 101 10 [1,0,3,0,0,6,4,0,9,8,5,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step34089 : Forces 13 101 9 [1,0,3,0,0,6,4,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step73173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73174⟩, True.intro⟩, step73175⟩, step73176⟩, True.intro⟩, True.intro⟩, step73177⟩, step73178⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15142 : Forces 13 101 8 [1,0,3,0,0,6,4,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step34083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34084⟩, True.intro⟩, step34085⟩, step34086⟩, True.intro⟩, True.intro⟩, step34087⟩, step34088⟩, step34089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6991 : Forces 13 101 7 [1,0,3,0,0,6,4,0,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step15142
  decide +kernel

theorem step34090 : Forces 13 101 9 [1,0,3,0,0,0,4,6,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x659312812939344f1483162882),(1,p 0x65925281293913cd1083122082),(1,p 0xca64a503cd14840e1882)] ?_
  decide +kernel

theorem step34091 : Forces 13 101 9 [1,8,3,0,0,0,4,6,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x32a92940949c89e58a41842082102),(1,p 0x65325281e5922106),(1,p 0x1725291e5922106),(1,p 0x1525291a294a),(2,p 0x94a4294a)] ?_
  decide +kernel

theorem step34092 : Forces 13 101 9 [1,0,3,8,0,0,4,6,0,0,5,2] [] Required := by
  refine priced 10003 [(385,p 0x32c98940c49caa2414820a3162882),(577,p 0x32a92940949c89e294814a3122082),(576,p 0x32a92940949c896294814a3122082)] ?_
  decide +kernel

theorem step73179 : Forces 13 101 10 [1,0,3,0,8,0,4,6,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step73180 : Forces 13 101 10 [1,9,3,0,8,0,4,6,0,0,5,2] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step73181 : Forces 13 101 10 [1,0,3,9,8,0,4,6,0,0,5,2] [] Required := by
  refine priced 10003 [(391,p 0x1964c4a0624e44831439881cc3162882),(625,p 0x1964a4a04a4e448314398818c3162882),(234,p 0xca64a5018c60e1882),(234,p 0xaa64a5018c60e1882)] ?_
  decide +kernel

theorem step73182 : Forces 13 101 10 [1,0,3,0,8,9,4,6,0,0,5,2] [] Required := by
  refine priced 9998 [(185,p 0x1964c4a0624e292612929120831a3082),(926,p 0x655252812938b14830e1882),(556,p 0x655252812938b10830e1882),(185,p 0x653252812938b10830e1882),(370,p 0x32992940b10830e1882)] ?_
  decide +kernel

theorem step73183 : Forces 13 101 10 [1,0,3,0,8,0,4,6,9,0,5,2] [] Required := by
  refine priced 10000 [(55,p 0x19314918a40c51ca9262932483224082),(769,p 0x19314918a40c51c992628f1883162882),(55,p 0xa52888e628b1483122082),(1374,p 0xa1082)] ?_
  decide +kernel

theorem step209108 : Forces 13 101 12 [1,0,3,0,8,0,4,6,0,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step209109 : Forces 13 101 12 [1,11,3,0,8,0,4,6,0,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step209110 : Forces 13 101 12 [1,0,3,11,8,0,4,6,0,9,5,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step209111 : Forces 13 101 12 [1,0,3,0,8,11,4,6,0,9,5,2] [] Required := by
  refine priced 4 [(1,p 0x15252812938b14830e1882)] ?_
  decide +kernel

theorem step209112 : Forces 13 101 12 [1,0,3,0,8,0,4,6,11,9,5,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step132686 : Forces 13 101 11 [1,0,3,0,8,0,4,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step209108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209109⟩, True.intro⟩, step209110⟩, True.intro⟩, step209111⟩, True.intro⟩, True.intro⟩, step209112⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73184 : Forces 13 101 10 [1,0,3,0,8,0,4,6,0,9,5,2] [] Required := by
  refine advance 6 8 ?_ step132686
  decide +kernel

theorem step34093 : Forces 13 101 9 [1,0,3,0,8,0,4,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step73179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73180⟩, True.intro⟩, step73181⟩, True.intro⟩, step73182⟩, True.intro⟩, True.intro⟩, step73183⟩, step73184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34094 : Forces 13 101 9 [1,0,3,0,0,8,4,6,0,0,5,2] [] Required := by
  refine priced 9998 [(333,p 0x32c98940c49c624c4d120831a3082),(1000,p 0x194c94a04a4e34b10830e1882),(334,p 0xca64a5034b10830e1882),(333,p 0xca64a502c910830e1882)] ?_
  decide +kernel

theorem step34095 : Forces 13 101 9 [1,0,3,0,0,0,4,6,8,0,5,2] [] Required := by
  refine priced 10002 [(658,p 0x326292314818a3934cf1883162882),(263,p 0x19314916a4133cb1483122082),(395,p 0xf2c910830e1882),(395,p 0x34b10840e1882)] ?_
  decide +kernel

theorem step73185 : Forces 13 101 10 [1,0,3,0,0,0,4,6,0,8,5,2] [9] Required := by
  refine priced 18 [(1,p 0x19312812939344f1483162882),(1,p 0x1925281293913cd1083122082),(1,p 0x264a503cd14840e1882)] ?_
  decide +kernel

theorem step73186 : Forces 13 101 10 [1,9,3,0,0,0,4,6,0,8,5,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step73187 : Forces 13 101 10 [1,0,3,9,0,0,4,6,0,8,5,2] [] Required := by
  refine priced 10000 [(490,p 0xc98940c49caa241481ca3162882),(294,p 0xc94940949c89e294814a3122082),(1079,p 0x12948f14a50e1882)] ?_
  decide +kernel

theorem step209113 : Forces 13 101 12 [1,0,3,0,9,0,4,6,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step209114 : Forces 13 101 12 [1,11,3,0,9,0,4,6,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step209115 : Forces 13 101 12 [1,0,3,11,9,0,4,6,0,8,5,2] [] Required := by
  refine priced 16 [(1,p 0x64c4a0624e4c8314418820c3162882),(1,p 0x992940f18c50e1882),(1,p 0x25290e1882)] ?_
  decide +kernel

theorem step209116 : Forces 13 101 12 [1,0,3,0,9,11,4,6,0,8,5,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step209117 : Forces 13 101 12 [1,0,3,0,9,0,4,6,11,8,5,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step132687 : Forces 13 101 11 [1,0,3,0,9,0,4,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step209113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209114⟩, True.intro⟩, step209115⟩, True.intro⟩, step209116⟩, True.intro⟩, True.intro⟩, step209117⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73188 : Forces 13 101 10 [1,0,3,0,9,0,4,6,0,8,5,2] [] Required := by
  refine advance 6 8 ?_ step132687
  decide +kernel

theorem step73189 : Forces 13 101 10 [1,0,3,0,0,9,4,6,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step73190 : Forces 13 101 10 [1,0,3,0,0,0,4,6,9,8,5,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step34096 : Forces 13 101 9 [1,0,3,0,0,0,4,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step73185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73186⟩, True.intro⟩, step73187⟩, step73188⟩, step73189⟩, True.intro⟩, True.intro⟩, step73190⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15143 : Forces 13 101 8 [1,0,3,0,0,0,4,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step34090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34091⟩, True.intro⟩, step34092⟩, step34093⟩, step34094⟩, True.intro⟩, True.intro⟩, step34095⟩, step34096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6992 : Forces 13 101 7 [1,0,3,0,0,0,4,6,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step15143
  decide +kernel

theorem step34097 : Forces 13 101 9 [1,0,3,0,0,0,4,0,6,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step34098 : Forces 13 101 9 [1,8,3,0,0,0,4,0,6,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c89e58a41842082102),(1666,p 0x21081a294a)] ?_
  decide +kernel

theorem step34099 : Forces 13 101 9 [1,0,3,8,0,0,4,0,6,0,5,2] [] Required := by
  refine priced 10000 [(263,p 0x32629264b41c9a239481ca3162882),(263,p 0x3262924c941c99e314814a3122082),(263,p 0x3262924c941c89e294814a3122082),(790,p 0x325a924c941c89e294814a3122082)] ?_
  decide +kernel

theorem step73191 : Forces 13 101 10 [1,0,3,0,8,0,4,0,6,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step209118 : Forces 13 101 12 [1,9,3,0,8,0,4,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step209119 : Forces 13 101 12 [1,9,3,11,8,0,4,0,6,0,5,2] [] Required := by
  refine priced 10003 [(1429,p 0x1931492a4a0e4473143188),(1428,p 0x8420318c)] ?_
  decide +kernel

theorem step417460 : Forces 13 101 15 [1,9,3,0,8,11,4,0,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step417461 : Forces 13 101 15 [1,9,3,14,8,11,4,0,6,0,5,2] [] Required := by
  refine priced 20 [(2,p 0x64c524a928389418420a),(1,p 0x3262924c841c420c)] ?_
  decide +kernel

theorem step446406 : Forces 13 101 17 [1,9,3,0,8,11,4,14,6,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446407 : Forces 13 101 17 [1,9,3,16,8,11,4,14,6,0,5,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step446408 : Forces 13 101 17 [1,9,3,0,8,11,4,14,6,16,5,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step438115 : Forces 13 101 16 [1,9,3,0,8,11,4,14,6,0,5,2] [] Required := by
  refine splitGap ?_ step446406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446407⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417462 : Forces 13 101 15 [1,9,3,0,8,11,4,14,6,0,5,2] [] Required := by
  refine advance 5 7 ?_ step438115
  decide +kernel

theorem step417463 : Forces 13 101 15 [1,9,3,0,8,11,4,0,6,14,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step376096 : Forces 13 101 14 [1,9,3,0,8,11,4,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step417460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417461⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417462⟩, True.intro⟩, step417463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301443 : Forces 13 101 13 [1,9,3,0,8,11,4,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step376096
  decide +kernel

theorem step209120 : Forces 13 101 12 [1,9,3,0,8,11,4,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step301443
  decide +kernel

theorem step417464 : Forces 13 101 15 [1,9,3,0,8,0,4,11,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step417465 : Forces 13 101 15 [1,9,3,14,8,0,4,11,6,0,5,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step446409 : Forces 13 101 17 [1,9,3,0,8,14,4,11,6,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446410 : Forces 13 101 17 [1,9,3,16,8,14,4,11,6,0,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step446411 : Forces 13 101 17 [1,9,3,0,8,14,4,11,6,16,5,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step438116 : Forces 13 101 16 [1,9,3,0,8,14,4,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step446409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446410⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417466 : Forces 13 101 15 [1,9,3,0,8,14,4,11,6,0,5,2] [] Required := by
  refine advance 6 8 ?_ step438116
  decide +kernel

theorem step417467 : Forces 13 101 15 [1,9,3,0,8,0,4,11,6,14,5,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step376097 : Forces 13 101 14 [1,9,3,0,8,0,4,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step417464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417465⟩, True.intro⟩, step417466⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301444 : Forces 13 101 13 [1,9,3,0,8,0,4,11,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step376097
  decide +kernel

theorem step209121 : Forces 13 101 12 [1,9,3,0,8,0,4,11,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step301444
  decide +kernel

theorem step209122 : Forces 13 101 12 [1,9,3,0,8,0,4,0,6,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e44731458a41842082102)] ?_
  decide +kernel

theorem step132688 : Forces 13 101 11 [1,9,3,0,8,0,4,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step209118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step209119⟩, True.intro⟩, step209120⟩, True.intro⟩, step209121⟩, True.intro⟩, step209122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73192 : Forces 13 101 10 [1,9,3,0,8,0,4,0,6,0,5,2] [] Required := by
  refine advance 0 2 ?_ step132688
  decide +kernel

theorem step73193 : Forces 13 101 10 [1,0,3,9,8,0,4,0,6,0,5,2] [] Required := by
  refine priced 10000 [(383,p 0x19314932620e4c831439881cc3162882),(367,p 0x1931492a4a0e4c831439881cc3162882),(83,p 0xc98a493250722398a18c4162882),(334,p 0x64c524992838f18c5162882),(83,p 0x64a524992838f18c5162882)] ?_
  decide +kernel

theorem step132689 : Forces 13 101 11 [1,0,3,0,8,9,4,0,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step132690 : Forces 13 101 11 [1,10,3,0,8,9,4,0,6,0,5,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step132691 : Forces 13 101 11 [1,0,3,10,8,9,4,0,6,0,5,2] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step132692 : Forces 13 101 11 [1,0,3,0,8,9,4,10,6,0,5,2] [] Required := by
  refine priced 4 [(1,p 0xc94a48b14830e1882)] ?_
  decide +kernel

theorem step132693 : Forces 13 101 11 [1,0,3,0,8,9,4,0,6,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step73194 : Forces 13 101 10 [1,0,3,0,8,9,4,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step132689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132690⟩, True.intro⟩, step132691⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132692⟩, True.intro⟩, step132693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73195 : Forces 13 101 10 [1,0,3,0,8,0,4,9,6,0,5,2] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992628f1c83162882)] ?_
  decide +kernel

theorem step73196 : Forces 13 101 10 [1,0,3,0,8,0,4,0,6,9,5,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step34100 : Forces 13 101 9 [1,0,3,0,8,0,4,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step73191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73192⟩, True.intro⟩, step73193⟩, True.intro⟩, step73194⟩, True.intro⟩, step73195⟩, True.intro⟩, step73196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73197 : Forces 13 101 10 [1,0,3,0,0,8,4,0,6,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step73198 : Forces 13 101 10 [1,9,3,0,0,8,4,0,6,0,5,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step73199 : Forces 13 101 10 [1,0,3,9,0,8,4,0,6,0,5,2] [] Required := by
  refine collision 2 4 5 7 12 ?_
  decide +kernel

theorem step132694 : Forces 13 101 11 [1,0,3,0,9,8,4,0,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step438117 : Forces 13 101 16 [1,10,3,0,9,8,4,0,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step438118 : Forces 13 101 16 [1,10,3,15,9,8,4,0,6,0,5,2] [] Required := by
  refine priced 10000 [(526,p 0x64c524a9283894184a0a),(1053,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step438119 : Forces 13 101 16 [1,10,3,0,9,8,4,15,6,0,5,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step438120 : Forces 13 101 16 [1,10,3,0,9,8,4,0,6,15,5,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step417468 : Forces 13 101 15 [1,10,3,0,9,8,4,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step438117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438118⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438119⟩, True.intro⟩, step438120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376098 : Forces 13 101 14 [1,10,3,0,9,8,4,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step417468
  decide +kernel

theorem step301445 : Forces 13 101 13 [1,10,3,0,9,8,4,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step376098
  decide +kernel

theorem step209123 : Forces 13 101 12 [1,10,3,0,9,8,4,0,6,0,5,2] [] Required := by
  refine advance 5 7 ?_ step301445
  decide +kernel

theorem step132695 : Forces 13 101 11 [1,10,3,0,9,8,4,0,6,0,5,2] [] Required := by
  refine advance 0 2 ?_ step209123
  decide +kernel

theorem step132696 : Forces 13 101 11 [1,0,3,10,9,8,4,0,6,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step132697 : Forces 13 101 11 [1,0,3,0,9,8,4,10,6,0,5,2] [] Required := by
  refine priced 4 [(1,p 0xc94a48b14830e1882)] ?_
  decide +kernel

theorem step132698 : Forces 13 101 11 [1,0,3,0,9,8,4,0,6,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step73200 : Forces 13 101 10 [1,0,3,0,9,8,4,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step132694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132695⟩, True.intro⟩, step132696⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132697⟩, True.intro⟩, step132698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73201 : Forces 13 101 10 [1,0,3,0,0,8,4,9,6,0,5,2] [] Required := by
  refine priced 10000 [(714,p 0x64c524529044d1883122082),(476,p 0x3262923cd1083122082),(477,p 0x3252923c910830e1882),(238,p 0x529434910830e1882)] ?_
  decide +kernel

theorem step73202 : Forces 13 101 10 [1,0,3,0,0,8,4,0,6,9,5,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step34101 : Forces 13 101 9 [1,0,3,0,0,8,4,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step73197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73198⟩, True.intro⟩, step73199⟩, step73200⟩, True.intro⟩, True.intro⟩, step73201⟩, True.intro⟩, step73202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34102 : Forces 13 101 9 [1,0,3,0,0,0,4,8,6,0,5,2] [] Required := by
  refine priced 10002 [(658,p 0x326292314818a3934cf1883162882),(263,p 0x19314916a4133cb1483122082),(395,p 0xf2c910830e1882),(395,p 0x34b10840e1882)] ?_
  decide +kernel

theorem step34103 : Forces 13 101 9 [1,0,3,0,0,0,4,0,6,8,5,2] [] Required := by
  refine priced 10 [(1,p 0x99283913cb1483122082),(1,p 0x99283913cb14830e1882)] ?_
  decide +kernel

theorem step15144 : Forces 13 101 8 [1,0,3,0,0,0,4,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34098⟩, True.intro⟩, step34099⟩, step34100⟩, step34101⟩, True.intro⟩, step34102⟩, True.intro⟩, step34103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6993 : Forces 13 101 7 [1,0,3,0,0,0,4,0,6,0,5,2] [] Required := by
  refine advance 10 12 ?_ step15144
  decide +kernel

theorem step34104 : Forces 13 101 9 [1,0,3,0,0,0,4,0,0,6,5,2] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f1483162882),(1,p 0x3299283913cd1083122082),(1,p 0x9a6420e3cd14840e1882)] ?_
  decide +kernel

theorem step34105 : Forces 13 101 9 [1,8,3,0,0,0,4,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step34106 : Forces 13 101 9 [1,0,3,8,0,0,4,0,0,6,5,2] [] Required := by
  refine collision 2 4 9 11 11 ?_
  decide +kernel

theorem step73203 : Forces 13 101 10 [1,0,3,0,8,0,4,0,0,6,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step73204 : Forces 13 101 10 [1,9,3,0,8,0,4,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 12 13 ?_
  decide +kernel

theorem step73205 : Forces 13 101 10 [1,0,3,9,8,0,4,0,0,6,5,2] [] Required := by
  refine priced 10000 [(48,p 0xcb25a0e549314418820c31a3082),(104,p 0xcb25a0e54931439881cc31a3082),(48,p 0xcb25a0e54831439881cc31a3082),(19,p 0xcb25a0e44831439881cc3162882),(200,p 0xcb25a0e448314318818c3162882),(200,p 0xcb2520e448314318818c3162882),(19,p 0xcae520e448314318818c3162882),(19,p 0x657210722398a18c4162882),(57,p 0x32b9083911cc5122082),(38,p 0x32a9083911cc5122082),(19,p 0x2aa90839118c5122082),(915,p 0x2a890838f18c50e1882)] ?_
  decide +kernel

theorem step73206 : Forces 13 101 10 [1,0,3,0,8,9,4,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step73207 : Forces 13 101 10 [1,0,3,0,8,0,4,9,0,6,5,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step73208 : Forces 13 101 10 [1,0,3,0,8,0,4,0,9,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step34107 : Forces 13 101 9 [1,0,3,0,8,0,4,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step73203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73204⟩, True.intro⟩, step73205⟩, True.intro⟩, step73206⟩, True.intro⟩, step73207⟩, step73208⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73209 : Forces 13 101 10 [1,0,3,0,0,8,4,0,0,6,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f1483162882),(1,p 0x194c941c420c3cd1083122082),(1,p 0x26990838d14840e1882)] ?_
  decide +kernel

theorem step73210 : Forces 13 101 10 [1,9,3,0,0,8,4,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 12 13 ?_
  decide +kernel

theorem step73211 : Forces 13 101 10 [1,0,3,9,0,8,4,0,0,6,5,2] [] Required := by
  refine collision 2 4 5 7 12 ?_
  decide +kernel

theorem step73212 : Forces 13 101 10 [1,0,3,0,9,8,4,0,0,6,5,2] [] Required := by
  refine priced 4 [(1,p 0x5d3210710830b14830e1882)] ?_
  decide +kernel

theorem step73213 : Forces 13 101 10 [1,0,3,0,0,8,4,9,0,6,5,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step73214 : Forces 13 101 10 [1,0,3,0,0,8,4,0,9,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step34108 : Forces 13 101 9 [1,0,3,0,0,8,4,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step73209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73210⟩, True.intro⟩, step73211⟩, step73212⟩, True.intro⟩, True.intro⟩, step73213⟩, step73214⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34109 : Forces 13 101 9 [1,0,3,0,0,0,4,8,0,6,5,2] [] Required := by
  refine priced 10000 [(577,p 0x19312818939344f1c83162882),(192,p 0x1929281293913cb14830e1882),(385,p 0x12948f34910830e1882),(769,p 0x12948f2c910830e1882)] ?_
  decide +kernel

theorem step34110 : Forces 13 101 9 [1,0,3,0,0,0,4,0,8,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x99283913cb1483122082),(1,p 0x99283913cb14830e1882)] ?_
  decide +kernel

theorem step15145 : Forces 13 101 8 [1,0,3,0,0,0,4,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step34104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34105⟩, True.intro⟩, step34106⟩, step34107⟩, step34108⟩, True.intro⟩, step34109⟩, step34110⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6994 : Forces 13 101 7 [1,0,3,0,0,0,4,0,0,6,5,2] [] Required := by
  refine advance 10 12 ?_ step15145
  decide +kernel

theorem step2824 : Forces 13 101 6 [1,0,3,0,0,0,0,4,0,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32cb262504d344f1483162882),(1,p 0x32cb24a504d13cd1083122082),(1,p 0xcb299294113cd14840e1882)] ?_
  decide +kernel

theorem step15146 : Forces 13 101 8 [1,5,3,0,0,0,0,4,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x196593128269a278a41852082902),(1,p 0x1965925282689e68841842082102),(1,p 0x1965325282279a2908)] ?_
  decide +kernel

theorem step15147 : Forces 13 101 8 [1,5,3,7,0,0,0,4,0,0,0,2] [] Required := by
  refine priced 10001 [(411,p 0xcb2c9894154d118a40c51852882942),(222,p 0xcb2c9894134d118a40c51852882942),(126,p 0xcb2c96941345118a40a51852882942),(159,p 0xcb2b94941345114a40a51852882942),(601,p 0x6594c94a08a2314a),(32,p 0x6594c94a089a294a),(31,p 0x195494a489a294a),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step15148 : Forces 13 101 8 [1,5,3,0,7,0,0,4,0,0,0,2] [] Required := by
  refine priced 10002 [(208,p 0xcb2c9894154c831468c41862083102),(417,p 0xcb2c94941544831468a41852082902),(417,p 0xcb2b94941344831468a41852082902),(1875,p 0x65525291e318c),(208,p 0x5294)] ?_
  decide +kernel

theorem step132699 : Forces 13 101 11 [1,5,3,0,0,7,0,4,0,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62278a41852082902),(1,p 0xcb2c92941320e61e68841842082102),(1,p 0xcb299294111ce61a2908)] ?_
  decide +kernel

theorem step132700 : Forces 13 101 11 [1,5,3,10,0,7,0,4,0,0,0,2] [] Required := by
  refine priced 10001 [(411,p 0x65964c4a0a92731118a40c51852882942),(222,p 0x65964c4a0992731118a40c51852882942),(126,p 0x65964b4a0990731118a40a51852882942),(159,p 0x6595ca4a0990731114a40a51852882942),(601,p 0x32ca64a50448398314a),(32,p 0xcb2992940839c294a),(31,p 0x32a92948839c294a),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step132701 : Forces 13 101 11 [1,5,3,0,10,7,0,4,0,0,0,2] [] Required := by
  refine priced 9999 [(714,p 0x65964c4a0a92730839468c41862083102),(715,p 0xcaa99294111ce6122106),(714,p 0x195494a439ce),(714,p 0x64a52839ce)] ?_
  decide +kernel

theorem step132702 : Forces 13 101 11 [1,5,3,0,0,7,10,4,0,0,0,2] [] Required := by
  refine priced 10000 [(312,p 0x65954a4a04a4e25262268c41852082902),(626,p 0x32caa525025271e48841842082102),(624,p 0x1965325281a48841842082102),(1875,p 0x1955325281a2108)] ?_
  decide +kernel

theorem step132703 : Forces 13 101 11 [1,5,3,0,0,7,0,4,10,0,0,2] [] Required := by
  refine priced 10002 [(577,p 0x659314918a41524e62268c41862083102),(385,p 0x659294914a41120e61a58841842082102),(576,p 0xc94a50839c5922106),(770,p 0xc94a50839c294a),(577,p 0xc94a50739c294a)] ?_
  decide +kernel

theorem step209124 : Forces 13 101 12 [1,5,3,0,0,7,0,4,0,10,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step209125 : Forces 13 101 12 [1,5,3,11,0,7,0,4,0,10,0,2] [] Required := by
  refine priced 8 [(1,p 0x64c5a8a94941320e61a2948),(1,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step301446 : Forces 13 101 13 [1,5,3,0,11,7,0,4,0,10,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step301447 : Forces 13 101 13 [1,5,3,12,11,7,0,4,0,10,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step301448 : Forces 13 101 13 [1,5,3,0,11,7,12,4,0,10,0,2] [] Required := by
  refine priced 2 [(1,p 0x18b5932528122106)] ?_
  decide +kernel

theorem step301449 : Forces 13 101 13 [1,5,3,0,11,7,0,4,12,10,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a18b48c5a0a92730839468c41852082902),(1,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step301450 : Forces 13 101 13 [1,5,3,0,11,7,0,4,0,10,12,2] [] Required := by
  refine priced 5 [(1,p 0x2a525044839858841842082102),(1,p 0x94a439ce)] ?_
  decide +kernel

theorem step209126 : Forces 13 101 12 [1,5,3,0,11,7,0,4,0,10,0,2] [] Required := by
  refine splitGap ?_ step301446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step301447⟩, True.intro⟩, True.intro⟩, step301448⟩, True.intro⟩, step301449⟩, True.intro⟩, step301450⟩, True.intro⟩
  decide +kernel

theorem step209127 : Forces 13 101 12 [1,5,3,0,0,7,11,4,0,10,0,2] [] Required := by
  refine priced 10001 [(1667,p 0xc98b51529281e58841842082102),(833,p 0x3262d45494a06922106),(833,p 0x94a4294a)] ?_
  decide +kernel

theorem step209128 : Forces 13 101 12 [1,5,3,0,0,7,0,4,11,10,0,2] [] Required := by
  refine priced 10004 [(556,p 0x3262d4316918b41524e62268c41862083102),(277,p 0xc98b51120e61a48841842082102),(1111,p 0x325ad44473986922106),(556,p 0x18b58739c294a)] ?_
  decide +kernel

theorem step209129 : Forces 13 101 12 [1,5,3,0,0,7,0,4,0,10,11,2] [] Required := by
  refine priced 4 [(1,p 0xa92941120e61a48841842082102),(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step132704 : Forces 13 101 11 [1,5,3,0,0,7,0,4,0,10,0,2] [] Required := by
  refine splitGap ?_ step209124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step209125⟩, step209126⟩, True.intro⟩, step209127⟩, True.intro⟩, step209128⟩, True.intro⟩, step209129⟩, True.intro⟩
  decide +kernel

theorem step132705 : Forces 13 101 11 [1,5,3,0,0,7,0,4,0,0,10,2] [] Required := by
  refine priced 10001 [(392,p 0x32c98941524e62268c41862083102),(981,p 0x32a92941120e61a58841842082102),(196,p 0xaa64a504473986922106),(1960,p 0xa92948739c294a)] ?_
  decide +kernel

theorem step73215 : Forces 13 101 10 [1,5,3,0,0,7,0,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step132699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132700⟩, step132701⟩, True.intro⟩, step132702⟩, True.intro⟩, step132703⟩, step132704⟩, step132705⟩, True.intro⟩
  decide +kernel

theorem step34111 : Forces 13 101 9 [1,5,3,0,0,7,0,4,0,0,0,2] [] Required := by
  refine advance 0 3 ?_ step73215
  decide +kernel

theorem step15149 : Forces 13 101 8 [1,5,3,0,0,7,0,4,0,0,0,2] [] Required := by
  refine advance 1 3 ?_ step34111
  decide +kernel

theorem step15150 : Forces 13 101 8 [1,5,3,0,0,0,7,4,0,0,0,2] [] Required := by
  refine priced 10000 [(217,p 0xcb2a94940949c89e58a41852082902),(1305,p 0xcb2a94940949c89e58841842082102),(217,p 0xcb2a92940949c89e58841842082102),(652,p 0x195494a47962108),(870,p 0x195494a4294a)] ?_
  decide +kernel

theorem step15151 : Forces 13 101 8 [1,5,3,0,0,0,0,4,7,0,0,2] [] Required := by
  refine priced 10004 [(870,p 0xcb2629231482a9a268c41852082902),(217,p 0x65529492679a48841842082102),(435,p 0x19294a1e6962108),(435,p 0x64a52879a294a),(434,p 0x316b1e318c)] ?_
  decide +kernel

theorem step15152 : Forces 13 101 8 [1,5,3,0,0,0,0,4,0,7,0,2] [] Required := by
  refine priced 10003 [(278,p 0xc98b51931282a9a268a41852082902),(139,p 0xc98b51529282289a58841842082102),(1250,p 0xc98b51529282279a58841842082102),(139,p 0xc98b51529282279a48841842082102),(833,p 0x18b5894a479a294a),(1944,p 0x79a294a),(278,p 0x1a294a)] ?_
  decide +kernel

theorem step15153 : Forces 13 101 8 [1,5,3,0,0,0,0,4,0,0,7,2] [] Required := by
  refine collision 0 3 10 12 9 ?_
  decide +kernel

theorem step6995 : Forces 13 101 7 [1,5,3,0,0,0,0,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step15146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15147⟩, step15148⟩, step15149⟩, step15150⟩, True.intro⟩, step15151⟩, step15152⟩, step15153⟩, True.intro⟩
  decide +kernel

theorem step2825 : Forces 13 101 6 [1,5,3,0,0,0,0,4,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step6995
  decide +kernel

theorem step2826 : Forces 13 101 6 [1,0,3,5,0,0,0,4,0,0,0,2] [] Required := by
  refine priced 10004 [(31,p 0x19659312832ca2414820a3162882),(62,p 0x196593128329a2394818a3162882),(308,p 0x1965931282689e314818a3122082),(772,p 0x1965529282689e314814a3122082),(308,p 0x1965529282689a314814a3122082),(62,p 0x1965525282689a294814a3122082),(31,p 0x1965525282289a294814a3122082),(62,p 0x19655252822896294814a3122082)] ?_
  decide +kernel

end Pure13L101
