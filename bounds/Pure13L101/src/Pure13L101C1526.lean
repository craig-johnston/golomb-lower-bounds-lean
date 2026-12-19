import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3299 : Forces 13 101 6 [1,0,0,0,0,0,0,0,0,3,4,2] [5] Required := by
  refine priced 18 [(1,p 0xcb29a689e5962882),(1,p 0xca69a279a4922082),(1,p 0x9a689e69638e1882)] ?_
  decide +kernel

theorem step3300 : Forces 13 101 6 [1,5,0,0,0,0,0,0,0,3,4,2] [] Required := by
  refine collision 0 2 10 12 6 ?_
  decide +kernel

theorem step3301 : Forces 13 101 6 [1,0,5,0,0,0,0,0,0,3,4,2] [] Required := by
  refine priced 10003 [(81,p 0x65955144d1483122082),(484,p 0x6594d13cd1483122082),(403,p 0x65544f3cb10830e1882),(1209,p 0x55144f34b10830e1882),(81,p 0x44f34b10840a1082),(1129,p 0x89e6962108),(81,p 0x21081a294a)] ?_
  decide +kernel

theorem step3302 : Forces 13 101 6 [1,0,0,5,0,0,0,0,0,3,4,2] [] Required := by
  refine priced 16 [(1,p 0x6595513c72905922082),(1,p 0x6554513c72905922082),(2,p 0x44f34529438a1082)] ?_
  decide +kernel

theorem step3303 : Forces 13 101 6 [1,0,0,0,5,0,0,0,0,3,4,2] [] Required := by
  refine priced 10003 [(227,p 0x65965120c51e6962882),(228,p 0x65955120c51e6962882),(454,p 0x6554511cc51a58e1882),(455,p 0x65344f1cc51648e1882),(1363,p 0x44f18c61238a1082)] ?_
  decide +kernel

theorem step3304 : Forces 13 101 6 [1,0,0,0,0,5,0,0,0,3,4,2] [] Required := by
  refine priced 10002 [(238,p 0x6594c839889a6922082),(714,p 0x65744839879a5922082),(477,p 0x65544839879a48e1882),(238,p 0x113c739869238a1082),(952,p 0x113c739859238a1082)] ?_
  decide +kernel

theorem step41807 : Forces 13 101 9 [1,0,0,0,0,0,5,0,0,3,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65925072689e5962882),(1,p 0x65325072279a4922082),(1,p 0x4d321071e69638e1882)] ?_
  decide +kernel

theorem step41808 : Forces 13 101 9 [1,8,0,0,0,0,5,0,0,3,4,2] [] Required := by
  refine collision 0 2 9 12 9 ?_
  decide +kernel

theorem step147588 : Forces 13 101 11 [1,0,8,0,0,0,5,0,0,3,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c92839344f1483162882),(1,p 0x3299283913cd1083122082),(1,p 0x9a6420e3cd14840e1882)] ?_
  decide +kernel

theorem step147589 : Forces 13 101 11 [1,10,8,0,0,0,5,0,0,3,4,2] [] Required := by
  refine priced 2 [(1,p 0x1544841c7962108)] ?_
  decide +kernel

theorem step147590 : Forces 13 101 11 [1,0,8,10,0,0,5,0,0,3,4,2] [] Required := by
  refine priced 10005 [(303,p 0x1964c41c9a239481ca3162882),(152,p 0x1964c41c8a2394818a3162882),(1060,p 0xba2420e3cd14a40e1882),(1061,p 0x26890838f14a50a1082)] ?_
  decide +kernel

theorem step225477 : Forces 13 101 12 [1,0,8,0,10,0,5,0,0,3,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step225478 : Forces 13 101 12 [1,11,8,0,10,0,5,0,0,3,4,2] [] Required := by
  refine priced 5 [(1,p 0x32990838f1cc5162906),(1,p 0x1084063182108),(1,p 0x4210)] ?_
  decide +kernel

theorem step225479 : Forces 13 101 12 [1,0,8,11,10,0,5,0,0,3,4,2] [] Required := by
  refine priced 4 [(1,p 0x32890838f18c50e1882),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step225480 : Forces 13 101 12 [1,0,8,0,10,11,5,0,0,3,4,2] [] Required := by
  refine priced 4 [(1,p 0x32890838b10830e1882)] ?_
  decide +kernel

theorem step318630 : Forces 13 101 13 [1,0,8,0,10,0,5,11,0,3,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step318631 : Forces 13 101 13 [1,12,8,0,10,0,5,11,0,3,4,2] [] Required := by
  refine priced 2 [(1,p 0x1494863182108),(1,p 0x63182108)] ?_
  decide +kernel

theorem step387577 : Forces 13 101 14 [1,0,8,12,10,0,5,11,0,3,4,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252726418a1cc4162882),(1,p 0x324a50252722398a18c4122082),(1,p 0x992940f18c50e1882)] ?_
  decide +kernel

theorem step387578 : Forces 13 101 14 [1,13,8,12,10,0,5,11,0,3,4,2] [] Required := by
  refine collision 0 3 3 5 22 ?_
  decide +kernel

theorem step424416 : Forces 13 101 15 [1,0,8,12,10,13,5,11,0,3,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e2526162882),(1,p 0x324a502527122082),(1,p 0x1325280e1882)] ?_
  decide +kernel

theorem step424417 : Forces 13 101 15 [1,14,8,12,10,13,5,11,0,3,4,2] [] Required := by
  refine collision 0 3 4 6 23 ?_
  decide +kernel

theorem step424418 : Forces 13 101 15 [1,0,8,12,10,13,5,11,14,3,4,2] [] Required := by
  refine collision 4 6 8 12 23 ?_
  decide +kernel

theorem step387579 : Forces 13 101 14 [1,0,8,12,10,13,5,11,0,3,4,2] [] Required := by
  refine splitGap ?_ step424416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step424417⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424418⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387580 : Forces 13 101 14 [1,0,8,12,10,0,5,11,13,3,4,2] [] Required := by
  refine collision 3 5 8 12 22 ?_
  decide +kernel

theorem step318632 : Forces 13 101 13 [1,0,8,12,10,0,5,11,0,3,4,2] [] Required := by
  refine splitGap ?_ step387577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387578⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387579⟩, True.intro⟩, True.intro⟩, step387580⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318633 : Forces 13 101 13 [1,0,8,0,10,12,5,11,0,3,4,2] [] Required := by
  refine priced 20 [(1,p 0x326250312712930f1483122082),(7,p 0x4a5210840a1082)] ?_
  decide +kernel

theorem step318634 : Forces 13 101 13 [1,0,8,0,10,0,5,11,12,3,4,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step225481 : Forces 13 101 12 [1,0,8,0,10,0,5,11,0,3,4,2] [] Required := by
  refine splitGap ?_ step318630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step318631⟩, True.intro⟩, step318632⟩, True.intro⟩, step318633⟩, True.intro⟩, True.intro⟩, step318634⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225482 : Forces 13 101 12 [1,0,8,0,10,0,5,0,11,3,4,2] [] Required := by
  refine priced 8 [(1,p 0x54841c78e628d14830e1882),(1,p 0x1321071e318a14840e1882)] ?_
  decide +kernel

theorem step147591 : Forces 13 101 11 [1,0,8,0,10,0,5,0,0,3,4,2] [] Required := by
  refine splitGap ?_ step225477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225478⟩, True.intro⟩, step225479⟩, True.intro⟩, step225480⟩, True.intro⟩, step225481⟩, step225482⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147592 : Forces 13 101 11 [1,0,8,0,0,10,5,0,0,3,4,2] [] Required := by
  refine priced 10001 [(1667,p 0x194c841c420c3cb10830e1882),(1666,p 0x26890838b10840a1082)] ?_
  decide +kernel

theorem step147593 : Forces 13 101 11 [1,0,8,0,0,0,5,10,0,3,4,2] [] Required := by
  refine priced 10000 [(909,p 0x19312816939144f1483122082),(455,p 0x3cb10840a1082),(1818,p 0x34b10840a1082)] ?_
  decide +kernel

theorem step147594 : Forces 13 101 11 [1,0,8,0,0,0,5,0,10,3,4,2] [] Required := by
  refine priced 10 [(1,p 0x99283913cb1483122082),(1,p 0x99283913cb14830e1882)] ?_
  decide +kernel

theorem step86275 : Forces 13 101 10 [1,0,8,0,0,0,5,0,0,3,4,2] [] Required := by
  refine splitGap ?_ step147588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147589⟩, True.intro⟩, step147590⟩, step147591⟩, step147592⟩, True.intro⟩, step147593⟩, step147594⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41809 : Forces 13 101 9 [1,0,8,0,0,0,5,0,0,3,4,2] [] Required := by
  refine advance 9 12 ?_ step86275
  decide +kernel

theorem step41810 : Forces 13 101 9 [1,0,0,8,0,0,5,0,0,3,4,2] [] Required := by
  refine priced 2 [(1,p 0x2a890838f2c529048a1082)] ?_
  decide +kernel

theorem step41811 : Forces 13 101 9 [1,0,0,0,8,0,5,0,0,3,4,2] [] Required := by
  refine priced 10000 [(377,p 0x32c98839120c51e6962882),(189,p 0x32c96839120c51e5922082),(755,p 0x32890838f1cc51648e1882),(188,p 0x2a890838f18c51648a1082),(1227,p 0x421018c61238a1082),(283,p 0x421018c61218c6)] ?_
  decide +kernel

theorem step41812 : Forces 13 101 9 [1,0,0,0,0,8,5,0,0,3,4,2] [] Required := by
  refine priced 16 [(2,p 0x32a90838841879a48e1882),(1,p 0x1544841c69248a1082),(1,p 0x1344841c69238a1082),(1,p 0x1344841c59238a1082),(1,p 0x59238a1082),(3,p 0x1218c6)] ?_
  decide +kernel

theorem step41813 : Forces 13 101 9 [1,0,0,0,0,0,5,8,0,3,4,2] [] Required := by
  refine priced 10003 [(455,p 0x32625031272e8a26962882),(227,p 0x32625031272a8a25922082),(795,p 0x1e59238a1082),(1705,p 0x59238a1082)] ?_
  decide +kernel

theorem step41814 : Forces 13 101 9 [1,0,0,0,0,0,5,0,8,3,4,2] [] Required := by
  refine priced 10000 [(333,p 0x192d072279e68e1882),(334,p 0x1321071e79648e1882),(1666,p 0x1321071e69638e1882),(334,p 0x1121071e69638a1082)] ?_
  decide +kernel

theorem step19016 : Forces 13 101 8 [1,0,0,0,0,0,5,0,0,3,4,2] [] Required := by
  refine splitGap ?_ step41807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41808⟩, step41809⟩, step41810⟩, step41811⟩, step41812⟩, True.intro⟩, step41813⟩, step41814⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8749 : Forces 13 101 7 [1,0,0,0,0,0,5,0,0,3,4,2] [] Required := by
  refine advance 9 11 ?_ step19016
  decide +kernel

theorem step3305 : Forces 13 101 6 [1,0,0,0,0,0,5,0,0,3,4,2] [] Required := by
  refine advance 10 12 ?_ step8749
  decide +kernel

theorem step3306 : Forces 13 101 6 [1,0,0,0,0,0,0,5,0,3,4,2] [] Required := by
  refine priced 10000 [(556,p 0x64c4a09a289a6922082),(555,p 0x64c4a09a289a5922082),(556,p 0x89a59238a1082),(1111,p 0x79a59238a1082)] ?_
  decide +kernel

theorem step3307 : Forces 13 101 6 [1,0,0,0,0,0,0,0,5,3,4,2] [] Required := by
  refine priced 10004 [(455,p 0x32aa679e7922082),(1818,p 0x2689e69638e1882)] ?_
  decide +kernel

theorem step988 : Forces 13 101 5 [1,0,0,0,0,0,0,0,0,3,4,2] [] Required := by
  refine splitGap ?_ step3299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step3300⟩, step3301⟩, step3302⟩, step3303⟩, step3304⟩, step3305⟩, step3306⟩, step3307⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step989 : Forces 13 101 5 [1,0,0,0,0,0,0,0,0,0,3,2] [4] Required := by
  refine priced 18 [(1,p 0x32cb29a689e5962882),(1,p 0x32ca69a279a4922082),(1,p 0x329a689e69638e1882)] ?_
  decide +kernel

theorem step990 : Forces 13 101 5 [1,4,0,0,0,0,0,0,0,0,3,2] [] Required := by
  refine collision 0 2 10 12 5 ?_
  decide +kernel

theorem step8750 : Forces 13 101 7 [1,0,4,0,0,0,0,0,0,0,3,2] [6] Required := by
  refine priced 18 [(1,p 0x196594d344f1483162882),(1,p 0x196534d13cd1083122082),(1,p 0x6534d13cd14840e1882)] ?_
  decide +kernel

theorem step8751 : Forces 13 101 7 [1,6,4,0,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 1 [(1,p 0xaa689e6962108)] ?_
  decide +kernel

end Pure13L101
