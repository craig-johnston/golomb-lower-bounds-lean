import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step19293 : Forces 13 101 8 [1,0,0,0,0,0,4,0,0,6,3,2] [7] Required := by
  refine priced 18 [(1,p 0x65925072689e5962882),(1,p 0x65325072279a4922082),(1,p 0x4d321071e69638e1882)] ?_
  decide +kernel

theorem step19294 : Forces 13 101 8 [1,7,0,0,0,0,4,0,0,6,3,2] [] Required := by
  refine priced 10000 [(1111,p 0x32890838f34b24318818c2),(1111,p 0x2a890838f2cb1c318818c2),(2222,p 0x4d121071e59218c6),(1112,p 0x132108162108),(1111,p 0x162108)] ?_
  decide +kernel

theorem step43016 : Forces 13 101 9 [1,0,7,0,0,0,4,0,0,6,3,2] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f1483162882),(1,p 0x3299283913cd1083122082),(1,p 0x9a6420e3cd14840e1882)] ?_
  decide +kernel

theorem step43017 : Forces 13 101 9 [1,8,7,0,0,0,4,0,0,6,3,2] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step151960 : Forces 13 101 11 [1,0,7,8,0,0,4,0,0,6,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a2394814a3162882),(1,p 0xca64a0e44f18a4122082),(1,p 0x9a6420e3cd14a40e1882)] ?_
  decide +kernel

theorem step151961 : Forces 13 101 11 [1,10,7,8,0,0,4,0,0,6,3,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step151962 : Forces 13 101 11 [1,0,7,8,10,0,4,0,0,6,3,2] [] Required := by
  refine priced 10004 [(417,p 0xcb2620e44831439881cc3162882),(833,p 0x32890838f18c50e1882),(1667,p 0x9a2420e1cc60a1082)] ?_
  decide +kernel

theorem step151963 : Forces 13 101 11 [1,0,7,8,0,10,4,0,0,6,3,2] [] Required := by
  refine priced 10002 [(114,p 0xcb2620e29062239481ca3162882),(454,p 0xcaa4a0e21061e394814a3122082),(227,p 0xca64a0e21061e394814a3122082),(455,p 0xca64a0e21061e314814a3122082),(1136,p 0x9a2420e14a50a1082)] ?_
  decide +kernel

theorem step151964 : Forces 13 101 11 [1,0,7,8,0,0,4,10,0,6,3,2] [] Required := by
  refine priced 9999 [(139,p 0xc98940c49c9a241481ca3162882),(555,p 0xc98940a49c89e294814a3122082),(2639,p 0x4a523cb14a40a1082),(139,p 0xf14a50a1082)] ?_
  decide +kernel

theorem step151965 : Forces 13 101 11 [1,0,7,8,0,0,4,0,10,6,3,2] [] Required := by
  refine priced 10005 [(303,p 0x64c41c9a239481ca3162882),(152,p 0x64c41c8a2394818a3162882),(1060,p 0x22420e3cd14a40e1882),(1061,p 0x890838f14a50a1082)] ?_
  decide +kernel

theorem step89379 : Forces 13 101 10 [1,0,7,8,0,0,4,0,0,6,3,2] [] Required := by
  refine splitGap ?_ step151960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151961⟩, True.intro⟩, True.intro⟩, step151962⟩, step151963⟩, True.intro⟩, step151964⟩, step151965⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43018 : Forces 13 101 9 [1,0,7,8,0,0,4,0,0,6,3,2] [] Required := by
  refine advance 9 11 ?_ step89379
  decide +kernel

theorem step151966 : Forces 13 101 11 [1,0,7,0,8,0,4,0,0,6,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step151967 : Forces 13 101 11 [1,10,7,0,8,0,4,0,0,6,3,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step326917 : Forces 13 101 13 [1,0,7,10,8,0,4,0,0,6,3,2] [12] Required := by
  refine priced 18 [(1,p 0x659250726418a1cc4162882),(1,p 0x653250722398a18c4122082),(1,p 0x26990838f18c50e1882)] ?_
  decide +kernel

theorem step326918 : Forces 13 101 13 [1,12,7,10,8,0,4,0,0,6,3,2] [] Required := by
  refine priced 2 [(1,p 0x1544841c398c)] ?_
  decide +kernel

theorem step326919 : Forces 13 101 13 [1,0,7,10,8,12,4,0,0,6,3,2] [] Required := by
  refine priced 10004 [(417,p 0x32c988389418420a2104162882),(1250,p 0x5d121070e1882),(833,p 0x4d121070a1082)] ?_
  decide +kernel

theorem step393079 : Forces 13 101 14 [1,0,7,10,8,0,4,12,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252726418a1cc4162882),(1,p 0x324a50252722398a18c4122082),(1,p 0x992940f18c50e1882)] ?_
  decide +kernel

theorem step393080 : Forces 13 101 14 [1,13,7,10,8,0,4,12,0,6,3,2] [] Required := by
  refine priced 9998 [(714,p 0xc98940c49c89062873103986),(1429,p 0x94a4398c)] ?_
  decide +kernel

theorem step393081 : Forces 13 101 14 [1,0,7,10,8,13,4,12,0,6,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step393082 : Forces 13 101 14 [1,0,7,10,8,0,4,12,13,6,3,2] [] Required := by
  refine collision 2 5 7 9 25 ?_
  decide +kernel

theorem step326920 : Forces 13 101 13 [1,0,7,10,8,0,4,12,0,6,3,2] [] Required := by
  refine splitGap ?_ step393079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step393080⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393081⟩, True.intro⟩, True.intro⟩, step393082⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326921 : Forces 13 101 13 [1,0,7,10,8,0,4,0,12,6,3,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step232236 : Forces 13 101 12 [1,0,7,10,8,0,4,0,0,6,3,2] [] Required := by
  refine splitGap ?_ step326917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step326918⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326919⟩, True.intro⟩, step326920⟩, step326921⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151968 : Forces 13 101 11 [1,0,7,10,8,0,4,0,0,6,3,2] [] Required := by
  refine advance 9 12 ?_ step232236
  decide +kernel

theorem step151969 : Forces 13 101 11 [1,0,7,0,8,10,4,0,0,6,3,2] [] Required := by
  refine priced 10002 [(167,p 0xcb2620e25061082911c83162882),(1166,p 0x653210710830b14830e1882),(1000,p 0x551210710830b10830e1882)] ?_
  decide +kernel

theorem step326922 : Forces 13 101 13 [1,0,7,0,8,0,4,10,0,6,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step326923 : Forces 13 101 13 [1,12,7,0,8,0,4,10,0,6,3,2] [] Required := by
  refine priced 1 [(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step393083 : Forces 13 101 14 [1,0,7,12,8,0,4,10,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252726418a1cc4162882),(1,p 0x324a50252722398a18c4122082),(1,p 0x992940f18c50e1882)] ?_
  decide +kernel

theorem step393084 : Forces 13 101 14 [1,13,7,12,8,0,4,10,0,6,3,2] [] Required := by
  refine collision 0 2 6 8 14 ?_
  decide +kernel

theorem step393085 : Forces 13 101 14 [1,0,7,12,8,13,4,10,0,6,3,2] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step393086 : Forces 13 101 14 [1,0,7,12,8,0,4,10,13,6,3,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step326924 : Forces 13 101 13 [1,0,7,12,8,0,4,10,0,6,3,2] [] Required := by
  refine splitGap ?_ step393083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step393084⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393085⟩, True.intro⟩, True.intro⟩, step393086⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393087 : Forces 13 101 14 [1,0,7,0,8,12,4,10,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step393088 : Forces 13 101 14 [1,13,7,0,8,12,4,10,0,6,3,2] [] Required := by
  refine collision 0 2 6 8 14 ?_
  decide +kernel

theorem step393089 : Forces 13 101 14 [1,0,7,13,8,12,4,10,0,6,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step393090 : Forces 13 101 14 [1,0,7,0,8,12,4,10,13,6,3,2] [] Required := by
  refine collision 4 7 8 12 24 ?_
  decide +kernel

theorem step326925 : Forces 13 101 13 [1,0,7,0,8,12,4,10,0,6,3,2] [] Required := by
  refine splitGap ?_ step393087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step393088⟩, True.intro⟩, step393089⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393090⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326926 : Forces 13 101 13 [1,0,7,0,8,0,4,10,12,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step232237 : Forces 13 101 12 [1,0,7,0,8,0,4,10,0,6,3,2] [] Required := by
  refine splitGap ?_ step326922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step326923⟩, True.intro⟩, step326924⟩, True.intro⟩, step326925⟩, True.intro⟩, True.intro⟩, step326926⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151970 : Forces 13 101 11 [1,0,7,0,8,0,4,10,0,6,3,2] [] Required := by
  refine advance 9 12 ?_ step232237
  decide +kernel

theorem step151971 : Forces 13 101 11 [1,0,7,0,8,0,4,0,10,6,3,2] [] Required := by
  refine priced 10000 [(833,p 0x5c941c78e628d14830e1882),(278,p 0x4c841c78e628d14830e1882),(833,p 0x4c841c78c628b14830e1882),(556,p 0x1321071e318a14840e1882)] ?_
  decide +kernel

theorem step89380 : Forces 13 101 10 [1,0,7,0,8,0,4,0,0,6,3,2] [] Required := by
  refine splitGap ?_ step151966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151967⟩, True.intro⟩, step151968⟩, True.intro⟩, step151969⟩, True.intro⟩, step151970⟩, step151971⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43019 : Forces 13 101 9 [1,0,7,0,8,0,4,0,0,6,3,2] [] Required := by
  refine advance 9 11 ?_ step89380
  decide +kernel

theorem step43020 : Forces 13 101 9 [1,0,7,0,0,8,4,0,0,6,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x194c841c420c3cb10830e1882),(1666,p 0x9a2420e2c910830a1082),(1667,p 0x162108)] ?_
  decide +kernel

theorem step43021 : Forces 13 101 9 [1,0,7,0,0,0,4,8,0,6,3,2] [] Required := by
  refine priced 10000 [(577,p 0x19312818939344f1883162882),(192,p 0x19312818939344f1483122082),(385,p 0x3cb10840a1082),(1731,p 0x34b10840a1082)] ?_
  decide +kernel

theorem step43022 : Forces 13 101 9 [1,0,7,0,0,0,4,0,8,6,3,2] [] Required := by
  refine priced 10 [(1,p 0x99283913cb1483122082),(1,p 0x99283913cb14830e1882)] ?_
  decide +kernel

theorem step19295 : Forces 13 101 8 [1,0,7,0,0,0,4,0,0,6,3,2] [] Required := by
  refine splitGap ?_ step43016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43017⟩, True.intro⟩, step43018⟩, step43019⟩, step43020⟩, True.intro⟩, step43021⟩, step43022⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43023 : Forces 13 101 9 [1,0,0,7,0,0,4,0,0,6,3,2] [8] Required := by
  refine priced 18 [(1,p 0x32c9283934472905962882),(1,p 0x3299283913c62904922082),(1,p 0x26990838f34529038e1882)] ?_
  decide +kernel

theorem step43024 : Forces 13 101 9 [1,8,0,7,0,0,4,0,0,6,3,2] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step151972 : Forces 13 101 11 [1,0,8,7,0,0,4,0,0,6,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a2394814a3162882),(1,p 0xca64a0e44f18a4122082),(1,p 0x9a6420e3cd14a40e1882)] ?_
  decide +kernel

theorem step151973 : Forces 13 101 11 [1,10,8,7,0,0,4,0,0,6,3,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step151974 : Forces 13 101 11 [1,0,8,7,10,0,4,0,0,6,3,2] [] Required := by
  refine priced 10004 [(417,p 0xcb2620e44831439881cc3162882),(833,p 0x32890838f18c50e1882),(1667,p 0x9a2420e1cc60a1082)] ?_
  decide +kernel

theorem step151975 : Forces 13 101 11 [1,0,8,7,0,10,4,0,0,6,3,2] [] Required := by
  refine priced 10002 [(114,p 0xcb2620e29062239481ca3162882),(454,p 0xcaa4a0e21061e394814a3122082),(227,p 0xca64a0e21061e394814a3122082),(455,p 0xca64a0e21061e314814a3122082),(1136,p 0x9a2420e14a50a1082)] ?_
  decide +kernel

theorem step151976 : Forces 13 101 11 [1,0,8,7,0,0,4,10,0,6,3,2] [] Required := by
  refine priced 9999 [(139,p 0xc98940c49c9a241481ca3162882),(555,p 0xc98940a49c89e294814a3122082),(2639,p 0x4a523cb14a40a1082),(139,p 0xf14a50a1082)] ?_
  decide +kernel

theorem step151977 : Forces 13 101 11 [1,0,8,7,0,0,4,0,10,6,3,2] [] Required := by
  refine priced 10005 [(303,p 0x64c41c9a239481ca3162882),(152,p 0x64c41c8a2394818a3162882),(1060,p 0x22420e3cd14a40e1882),(1061,p 0x890838f14a50a1082)] ?_
  decide +kernel

theorem step89381 : Forces 13 101 10 [1,0,8,7,0,0,4,0,0,6,3,2] [] Required := by
  refine splitGap ?_ step151972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151973⟩, True.intro⟩, True.intro⟩, step151974⟩, step151975⟩, True.intro⟩, step151976⟩, step151977⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43025 : Forces 13 101 9 [1,0,8,7,0,0,4,0,0,6,3,2] [] Required := by
  refine advance 9 11 ?_ step89381
  decide +kernel

theorem step151978 : Forces 13 101 11 [1,0,0,7,8,0,4,0,0,6,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c99062873105962882),(1,p 0x194c941c88e62863104922082),(1,p 0x9a6420e3c631438e1882)] ?_
  decide +kernel

theorem step151979 : Forces 13 101 11 [1,10,0,7,8,0,4,0,0,6,3,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step151980 : Forces 13 101 11 [1,0,10,7,8,0,4,0,0,6,3,2] [] Required := by
  refine priced 10004 [(417,p 0xcb2620e44831439881cc3162882),(833,p 0x32890838f18c50e1882),(1667,p 0x9a2420e1cc60a1082)] ?_
  decide +kernel

theorem step151981 : Forces 13 101 11 [1,0,0,7,8,10,4,0,0,6,3,2] [] Required := by
  refine priced 10000 [(294,p 0xcb2620e29061082884107962882),(1765,p 0x1544841c48a1082),(1176,p 0x54842048a1082),(883,p 0x842038a1082)] ?_
  decide +kernel

theorem step151982 : Forces 13 101 11 [1,0,0,7,8,0,4,10,0,6,3,2] [] Required := by
  refine priced 10005 [(556,p 0xc98940c49c99062883106962882),(1111,p 0x4a5234631438a1082),(1666,p 0x12948631838a1082)] ?_
  decide +kernel

theorem step151983 : Forces 13 101 11 [1,0,0,7,8,0,4,0,10,6,3,2] [] Required := by
  refine priced 10001 [(889,p 0x64a41c88e62873105922082),(222,p 0x22420e3c731458e1882),(556,p 0x22420e3c731448a1082),(222,p 0x22420e3c631448a1082),(1111,p 0x38a1082)] ?_
  decide +kernel

theorem step89382 : Forces 13 101 10 [1,0,0,7,8,0,4,0,0,6,3,2] [] Required := by
  refine splitGap ?_ step151978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151979⟩, step151980⟩, True.intro⟩, True.intro⟩, step151981⟩, True.intro⟩, step151982⟩, step151983⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43026 : Forces 13 101 9 [1,0,0,7,8,0,4,0,0,6,3,2] [] Required := by
  refine advance 9 11 ?_ step89382
  decide +kernel

theorem step43027 : Forces 13 101 9 [1,0,0,7,0,8,4,0,0,6,3,2] [] Required := by
  refine priced 10003 [(385,p 0x1964c41c520c4482907962882),(384,p 0x194c941c420c3c72905922082),(769,p 0x990840529448a1082),(1539,p 0x990840529438a1082)] ?_
  decide +kernel

theorem step43028 : Forces 13 101 9 [1,0,0,7,0,0,4,8,0,6,3,2] [] Required := by
  refine priced 16 [(1,p 0x1931281693913c72905922082),(4,p 0x12948f2c529048a1082),(1,p 0x4a5234529438a1082)] ?_
  decide +kernel

theorem step43029 : Forces 13 101 9 [1,0,0,7,0,0,4,0,8,6,3,2] [] Required := by
  refine priced 10003 [(323,p 0xc9683913c72905922082),(967,p 0x990838f34529048e1882),(968,p 0x890838f34529048a1082),(968,p 0x890838f2c529048a1082)] ?_
  decide +kernel

theorem step19296 : Forces 13 101 8 [1,0,0,7,0,0,4,0,0,6,3,2] [] Required := by
  refine splitGap ?_ step43023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43024⟩, step43025⟩, True.intro⟩, step43026⟩, step43027⟩, True.intro⟩, step43028⟩, step43029⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43030 : Forces 13 101 9 [1,0,0,0,7,0,4,0,0,6,3,2] [8] Required := by
  refine priced 18 [(1,p 0x32c92839320c51e5962882),(1,p 0x3299283911cc51a4922082),(1,p 0x26990838f18c51638e1882)] ?_
  decide +kernel

theorem step43031 : Forces 13 101 9 [1,8,0,0,7,0,4,0,0,6,3,2] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step151984 : Forces 13 101 11 [1,0,8,0,7,0,4,0,0,6,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step151985 : Forces 13 101 11 [1,10,8,0,7,0,4,0,0,6,3,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step326927 : Forces 13 101 13 [1,0,8,10,7,0,4,0,0,6,3,2] [12] Required := by
  refine priced 18 [(1,p 0x659250726418a1cc4162882),(1,p 0x653250722398a18c4122082),(1,p 0x26990838f18c50e1882)] ?_
  decide +kernel

theorem step326928 : Forces 13 101 13 [1,12,8,10,7,0,4,0,0,6,3,2] [] Required := by
  refine priced 2 [(1,p 0x1544841c398c)] ?_
  decide +kernel

theorem step326929 : Forces 13 101 13 [1,0,8,10,7,12,4,0,0,6,3,2] [] Required := by
  refine priced 10004 [(417,p 0x32c988389418420a2104162882),(1250,p 0x5d121070e1882),(833,p 0x4d121070a1082)] ?_
  decide +kernel

theorem step393091 : Forces 13 101 14 [1,0,8,10,7,0,4,12,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252726418a1cc4162882),(1,p 0x324a50252722398a18c4122082),(1,p 0x992940f18c50e1882)] ?_
  decide +kernel

theorem step442700 : Forces 13 101 16 [1,13,8,10,7,0,4,12,0,6,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step442701 : Forces 13 101 16 [1,13,8,10,7,15,4,12,0,6,3,2] [] Required := by
  refine collision 1 4 5 8 31 ?_
  decide +kernel

theorem step442702 : Forces 13 101 16 [1,13,8,10,7,0,4,12,15,6,3,2] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step427537 : Forces 13 101 15 [1,13,8,10,7,0,4,12,0,6,3,2] [] Required := by
  refine splitGap ?_ step442700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442701⟩, True.intro⟩, True.intro⟩, step442702⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393092 : Forces 13 101 14 [1,13,8,10,7,0,4,12,0,6,3,2] [] Required := by
  refine advance 0 2 ?_ step427537
  decide +kernel

theorem step393093 : Forces 13 101 14 [1,0,8,10,7,13,4,12,0,6,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step393094 : Forces 13 101 14 [1,0,8,10,7,0,4,12,13,6,3,2] [] Required := by
  refine collision 2 5 7 9 25 ?_
  decide +kernel

theorem step326930 : Forces 13 101 13 [1,0,8,10,7,0,4,12,0,6,3,2] [] Required := by
  refine splitGap ?_ step393091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step393092⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393093⟩, True.intro⟩, True.intro⟩, step393094⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326931 : Forces 13 101 13 [1,0,8,10,7,0,4,0,12,6,3,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step232238 : Forces 13 101 12 [1,0,8,10,7,0,4,0,0,6,3,2] [] Required := by
  refine splitGap ?_ step326927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step326928⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326929⟩, True.intro⟩, step326930⟩, step326931⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151986 : Forces 13 101 11 [1,0,8,10,7,0,4,0,0,6,3,2] [] Required := by
  refine advance 9 12 ?_ step232238
  decide +kernel

theorem step151987 : Forces 13 101 11 [1,0,8,0,7,10,4,0,0,6,3,2] [] Required := by
  refine priced 10002 [(167,p 0xcb2620e25061082911c83162882),(1166,p 0x653210710830b14830e1882),(1000,p 0x551210710830b10830e1882)] ?_
  decide +kernel

theorem step326932 : Forces 13 101 13 [1,0,8,0,7,0,4,10,0,6,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step326933 : Forces 13 101 13 [1,12,8,0,7,0,4,10,0,6,3,2] [] Required := by
  refine priced 1 [(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step393095 : Forces 13 101 14 [1,0,8,12,7,0,4,10,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252726418a1cc4162882),(1,p 0x324a50252722398a18c4122082),(1,p 0x992940f18c50e1882)] ?_
  decide +kernel

theorem step393096 : Forces 13 101 14 [1,13,8,12,7,0,4,10,0,6,3,2] [] Required := by
  refine collision 0 2 6 8 14 ?_
  decide +kernel

theorem step393097 : Forces 13 101 14 [1,0,8,12,7,13,4,10,0,6,3,2] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step393098 : Forces 13 101 14 [1,0,8,12,7,0,4,10,13,6,3,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step326934 : Forces 13 101 13 [1,0,8,12,7,0,4,10,0,6,3,2] [] Required := by
  refine splitGap ?_ step393095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step393096⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393097⟩, True.intro⟩, True.intro⟩, step393098⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326935 : Forces 13 101 13 [1,0,8,0,7,12,4,10,0,6,3,2] [] Required := by
  refine priced 10005 [(556,p 0x32625031271293111c83162882),(2777,p 0x4a5210840a1082)] ?_
  decide +kernel

theorem step326936 : Forces 13 101 13 [1,0,8,0,7,0,4,10,12,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step232239 : Forces 13 101 12 [1,0,8,0,7,0,4,10,0,6,3,2] [] Required := by
  refine splitGap ?_ step326932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step326933⟩, True.intro⟩, step326934⟩, True.intro⟩, step326935⟩, True.intro⟩, True.intro⟩, step326936⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151988 : Forces 13 101 11 [1,0,8,0,7,0,4,10,0,6,3,2] [] Required := by
  refine advance 9 12 ?_ step232239
  decide +kernel

theorem step151989 : Forces 13 101 11 [1,0,8,0,7,0,4,0,10,6,3,2] [] Required := by
  refine priced 10000 [(833,p 0x5c941c78e628d14830e1882),(278,p 0x4c841c78e628d14830e1882),(833,p 0x4c841c78c628b14830e1882),(556,p 0x1321071e318a14840e1882)] ?_
  decide +kernel

theorem step89383 : Forces 13 101 10 [1,0,8,0,7,0,4,0,0,6,3,2] [] Required := by
  refine splitGap ?_ step151984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151985⟩, True.intro⟩, step151986⟩, True.intro⟩, step151987⟩, True.intro⟩, step151988⟩, step151989⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43032 : Forces 13 101 9 [1,0,8,0,7,0,4,0,0,6,3,2] [] Required := by
  refine advance 9 11 ?_ step89383
  decide +kernel

theorem step151990 : Forces 13 101 11 [1,0,0,8,7,0,4,0,0,6,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c99062873105962882),(1,p 0x194c941c88e62863104922082),(1,p 0x9a6420e3c631438e1882)] ?_
  decide +kernel

theorem step151991 : Forces 13 101 11 [1,10,0,8,7,0,4,0,0,6,3,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step326937 : Forces 13 101 13 [1,0,10,8,7,0,4,0,0,6,3,2] [12] Required := by
  refine priced 18 [(1,p 0x659250726418a1cc4162882),(1,p 0x653250722398a18c4122082),(1,p 0x26990838f18c50e1882)] ?_
  decide +kernel

theorem step326938 : Forces 13 101 13 [1,12,10,8,7,0,4,0,0,6,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x65121071e398a),(3333,p 0x1344841c318c)] ?_
  decide +kernel

theorem step326939 : Forces 13 101 13 [1,0,10,8,7,12,4,0,0,6,3,2] [] Required := by
  refine priced 10004 [(417,p 0x32c988389418420a2104162882),(1250,p 0x5d121070e1882),(833,p 0x4d121070a1082)] ?_
  decide +kernel

theorem step326940 : Forces 13 101 13 [1,0,10,8,7,0,4,12,0,6,3,2] [] Required := by
  refine priced 16 [(1,p 0x64c4a0624e44831439881cc3162882),(1,p 0x12948f18c50a1082),(3,p 0x4a5218c60a1082)] ?_
  decide +kernel

theorem step326941 : Forces 13 101 13 [1,0,10,8,7,0,4,0,12,6,3,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step232240 : Forces 13 101 12 [1,0,10,8,7,0,4,0,0,6,3,2] [] Required := by
  refine splitGap ?_ step326937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step326938⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326939⟩, True.intro⟩, step326940⟩, step326941⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151992 : Forces 13 101 11 [1,0,10,8,7,0,4,0,0,6,3,2] [] Required := by
  refine advance 9 12 ?_ step232240
  decide +kernel

theorem step151993 : Forces 13 101 11 [1,0,0,8,7,10,4,0,0,6,3,2] [] Required := by
  refine priced 10000 [(294,p 0xcb2620e29061082884107962882),(1765,p 0x1544841c48a1082),(1176,p 0x54842048a1082),(883,p 0x842038a1082)] ?_
  decide +kernel

theorem step151994 : Forces 13 101 11 [1,0,0,8,7,0,4,10,0,6,3,2] [] Required := by
  refine priced 10005 [(556,p 0xc98940c49c99062883106962882),(1111,p 0x4a5234631438a1082),(1666,p 0x12948631838a1082)] ?_
  decide +kernel

theorem step151995 : Forces 13 101 11 [1,0,0,8,7,0,4,0,10,6,3,2] [] Required := by
  refine priced 10001 [(889,p 0x64a41c88e62873105922082),(222,p 0x22420e3c731458e1882),(556,p 0x22420e3c731448a1082),(222,p 0x22420e3c631448a1082),(1111,p 0x38a1082)] ?_
  decide +kernel

theorem step89384 : Forces 13 101 10 [1,0,0,8,7,0,4,0,0,6,3,2] [] Required := by
  refine splitGap ?_ step151990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151991⟩, step151992⟩, True.intro⟩, True.intro⟩, step151993⟩, True.intro⟩, step151994⟩, step151995⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43033 : Forces 13 101 9 [1,0,0,8,7,0,4,0,0,6,3,2] [] Required := by
  refine advance 9 11 ?_ step89384
  decide +kernel

theorem step43034 : Forces 13 101 9 [1,0,0,0,7,8,4,0,0,6,3,2] [] Required := by
  refine priced 10001 [(833,p 0x194c841c420c21051a58e1882),(834,p 0x65321071a38e1882),(1666,p 0x4d121071638a1082)] ?_
  decide +kernel

theorem step43035 : Forces 13 101 9 [1,0,0,0,7,0,4,8,0,6,3,2] [] Required := by
  refine priced 9998 [(769,p 0x19312818939320c5226962882),(769,p 0x1cc61238a1082),(1154,p 0x38a1082)] ?_
  decide +kernel

theorem step43036 : Forces 13 101 9 [1,0,0,0,7,0,4,0,8,6,3,2] [] Required := by
  refine priced 10001 [(1429,p 0xa92838f1cc51a58e1882),(714,p 0x990838f18c51638e1882),(714,p 0x421018c61638a1082)] ?_
  decide +kernel

theorem step19297 : Forces 13 101 8 [1,0,0,0,7,0,4,0,0,6,3,2] [] Required := by
  refine splitGap ?_ step43030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43031⟩, step43032⟩, step43033⟩, True.intro⟩, step43034⟩, True.intro⟩, step43035⟩, step43036⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19298 : Forces 13 101 8 [1,0,0,0,0,7,4,0,0,6,3,2] [] Required := by
  refine collision 5 7 9 12 11 ?_
  decide +kernel

theorem step19299 : Forces 13 101 8 [1,0,0,0,0,0,4,7,0,6,3,2] [] Required := by
  refine collision 6 8 9 12 11 ?_
  decide +kernel

theorem step19300 : Forces 13 101 8 [1,0,0,0,0,0,4,0,7,6,3,2] [] Required := by
  refine priced 10002 [(455,p 0x1525072279e5922082),(454,p 0x1525072279a58e1882),(455,p 0x1325071e69648e1882),(909,p 0x1321071e69638e1882)] ?_
  decide +kernel

theorem step8794 : Forces 13 101 7 [1,0,0,0,0,0,4,0,0,6,3,2] [] Required := by
  refine splitGap ?_ step19293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step19294⟩, step19295⟩, step19296⟩, step19297⟩, step19298⟩, True.intro⟩, step19299⟩, step19300⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8795 : Forces 13 101 7 [1,0,0,0,0,0,0,4,0,0,3,2] [6] Required := by
  refine priced 18 [(1,p 0x1964c4a09a689e5962882),(1,p 0x196494a09a279a4922082),(1,p 0x194c94a089e69638e1882)] ?_
  decide +kernel

theorem step43037 : Forces 13 101 9 [1,6,0,0,0,0,0,4,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0xcb262504d344f2c518828c2),(1,p 0xcb24a504d13cd24418820c2),(1,p 0xca64a5044f34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
