import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8813 : Forces 13 101 7 [1,0,0,0,0,0,0,0,0,4,3,2] [6] Required := by
  refine priced 18 [(1,p 0xcb29a689e5962882),(1,p 0xca69a279a4922082),(1,p 0x9a689e69638e1882)] ?_
  decide +kernel

theorem step8814 : Forces 13 101 7 [1,6,0,0,0,0,0,0,0,4,3,2] [] Required := by
  refine collision 0 2 9 11 7 ?_
  decide +kernel

theorem step8815 : Forces 13 101 7 [1,0,6,0,0,0,0,0,0,4,3,2] [] Required := by
  refine priced 10000 [(588,p 0x6594d13cd1483122082),(588,p 0x65344f3cb10830e1882),(589,p 0x5d144f34b10830e1882),(882,p 0x44f34b10840a1082),(1471,p 0x89e6962108)] ?_
  decide +kernel

theorem step8816 : Forces 13 101 7 [1,0,0,6,0,0,0,0,0,4,3,2] [] Required := by
  refine priced 40 [(1,p 0x6594d13c72906922082),(2,p 0x6594d13c72905922082),(1,p 0x6554513c62905922082),(1,p 0x5d144f34529048a1082),(2,p 0x55144f2c529048a1082),(5,p 0x44f34529438a1082)] ?_
  decide +kernel

theorem step8817 : Forces 13 101 7 [1,0,0,0,6,0,0,0,0,4,3,2] [] Required := by
  refine priced 10002 [(341,p 0x65965120c51e6962882),(341,p 0x6554511cc51a58e1882),(454,p 0x65544f1cc51a58e1882),(228,p 0x65344f1cc51648e1882),(1591,p 0x44f18c61238a1082),(113,p 0x113c631818c6),(114,p 0x39ce)] ?_
  decide +kernel

theorem step8818 : Forces 13 101 7 [1,0,0,0,0,6,0,0,0,4,3,2] [] Required := by
  refine priced 10001 [(714,p 0x65944839879a5922082),(715,p 0x65344839879a48e1882),(714,p 0x4d13c739859238a1082),(714,p 0x44739c59238a1082),(714,p 0x44739c59218c6)] ?_
  decide +kernel

theorem step43491 : Forces 13 101 9 [1,0,0,0,0,0,6,0,0,4,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65925072689e5962882),(1,p 0x65325072279a4922082),(1,p 0x4d321071e69638e1882)] ?_
  decide +kernel

theorem step43492 : Forces 13 101 9 [1,8,0,0,0,0,6,0,0,4,3,2] [] Required := by
  refine collision 0 2 9 12 9 ?_
  decide +kernel

theorem step43493 : Forces 13 101 9 [1,0,8,0,0,0,6,0,0,4,3,2] [] Required := by
  refine priced 10003 [(385,p 0x32c94839144d1483122082),(1153,p 0x32890838f34b10830e1882),(1539,p 0x26421034b10840a1082),(2308,p 0x84206962108)] ?_
  decide +kernel

theorem step43494 : Forces 13 101 9 [1,0,0,8,0,0,6,0,0,4,3,2] [] Required := by
  refine priced 2 [(1,p 0x2a890838f2c529048a1082)] ?_
  decide +kernel

theorem step153753 : Forces 13 101 11 [1,0,0,0,8,0,6,0,0,4,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c92839320c51e5962882),(1,p 0x3299283911cc51a4922082),(1,p 0x26990838f18c51638e1882)] ?_
  decide +kernel

theorem step153754 : Forces 13 101 11 [1,10,0,0,8,0,6,0,0,4,3,2] [] Required := by
  refine priced 9999 [(526,p 0x1964c41c990628f34518828c2),(790,p 0x1944841c78e628b24318818c2),(1579,p 0x421018c61218c6)] ?_
  decide +kernel

theorem step235329 : Forces 13 101 12 [1,0,10,0,8,0,6,0,0,4,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step235330 : Forces 13 101 12 [1,11,10,0,8,0,6,0,0,4,3,2] [] Required := by
  refine priced 2 [(1,p 0xa9084063182108),(1,p 0x1084063182108)] ?_
  decide +kernel

theorem step331061 : Forces 13 101 13 [1,0,10,11,8,0,6,0,0,4,3,2] [12] Required := by
  refine priced 18 [(1,p 0x659250726418a1cc4162882),(1,p 0x653250722398a18c4122082),(1,p 0x26990838f18c50e1882)] ?_
  decide +kernel

theorem step331062 : Forces 13 101 13 [1,12,10,11,8,0,6,0,0,4,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x65121071e398a),(3333,p 0x1344841c318c)] ?_
  decide +kernel

theorem step331063 : Forces 13 101 13 [1,0,10,11,8,12,6,0,0,4,3,2] [] Required := by
  refine priced 4 [(1,p 0x65121070e1882)] ?_
  decide +kernel

theorem step395347 : Forces 13 101 14 [1,0,10,11,8,0,6,12,0,4,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252726418a1cc4162882),(1,p 0x324a50252722398a18c4122082),(1,p 0x992940f18c50e1882)] ?_
  decide +kernel

theorem step395348 : Forces 13 101 14 [1,13,10,11,8,0,6,12,0,4,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step395349 : Forces 13 101 14 [1,0,10,11,8,13,6,12,0,4,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step395350 : Forces 13 101 14 [1,0,10,11,8,0,6,12,13,4,3,2] [] Required := by
  refine collision 2 5 7 10 29 ?_
  decide +kernel

theorem step331064 : Forces 13 101 13 [1,0,10,11,8,0,6,12,0,4,3,2] [] Required := by
  refine splitGap ?_ step395347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step395348⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395349⟩, True.intro⟩, True.intro⟩, step395350⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331065 : Forces 13 101 13 [1,0,10,11,8,0,6,0,12,4,3,2] [] Required := by
  refine collision 2 4 8 12 21 ?_
  decide +kernel

theorem step235331 : Forces 13 101 12 [1,0,10,11,8,0,6,0,0,4,3,2] [] Required := by
  refine splitGap ?_ step331061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step331062⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331063⟩, True.intro⟩, step331064⟩, step331065⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235332 : Forces 13 101 12 [1,0,10,0,8,11,6,0,0,4,3,2] [] Required := by
  refine priced 4 [(1,p 0x32890838b10830e1882)] ?_
  decide +kernel

theorem step235333 : Forces 13 101 12 [1,0,10,0,8,0,6,11,0,4,3,2] [] Required := by
  refine priced 9998 [(833,p 0xc98940c49c890628f1883122082),(2500,p 0x318c10840a1082)] ?_
  decide +kernel

theorem step235334 : Forces 13 101 12 [1,0,10,0,8,0,6,0,11,4,3,2] [] Required := by
  refine priced 10000 [(1667,p 0x4c841c78c628b10830e1882),(1666,p 0x1321071e318a14840a1082)] ?_
  decide +kernel

theorem step153755 : Forces 13 101 11 [1,0,10,0,8,0,6,0,0,4,3,2] [] Required := by
  refine splitGap ?_ step235329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step235330⟩, True.intro⟩, step235331⟩, True.intro⟩, step235332⟩, True.intro⟩, step235333⟩, step235334⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153756 : Forces 13 101 11 [1,0,0,10,8,0,6,0,0,4,3,2] [] Required := by
  refine priced 40 [(2,p 0x1964c41c89062873106962882),(1,p 0xca2420e3c731448e1882),(4,p 0xba2420e3c631448a1082),(6,p 0x10840631838a1082)] ?_
  decide +kernel

theorem step153757 : Forces 13 101 11 [1,0,0,0,8,10,6,0,0,4,3,2] [] Required := by
  refine priced 10001 [(1667,p 0xca6420e21061648e1882),(1666,p 0x4d121071238a1082)] ?_
  decide +kernel

theorem step153758 : Forces 13 101 11 [1,0,0,0,8,0,6,10,0,4,3,2] [] Required := by
  refine priced 9998 [(833,p 0x19312816939120c51e5922082),(834,p 0x4a521cc61238a1082),(1666,p 0x18c61238a1082)] ?_
  decide +kernel

theorem step153759 : Forces 13 101 11 [1,0,0,0,8,0,6,0,10,4,3,2] [] Required := by
  refine priced 10 [(1,p 0xa90838f1cc51648e1882),(1,p 0x990838f18c51638e1882),(1,p 0x990838f18c51638a1082)] ?_
  decide +kernel

theorem step90497 : Forces 13 101 10 [1,0,0,0,8,0,6,0,0,4,3,2] [] Required := by
  refine splitGap ?_ step153753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153754⟩, step153755⟩, step153756⟩, True.intro⟩, step153757⟩, True.intro⟩, step153758⟩, step153759⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43495 : Forces 13 101 9 [1,0,0,0,8,0,6,0,0,4,3,2] [] Required := by
  refine advance 9 12 ?_ step90497
  decide +kernel

theorem step43496 : Forces 13 101 9 [1,0,0,0,0,8,6,0,0,4,3,2] [] Required := by
  refine priced 16 [(2,p 0x32a90838841879a48e1882),(1,p 0x1544841c69248a1082),(1,p 0x1344841c69238a1082),(1,p 0x1344841c59238a1082),(1,p 0x59238a1082),(3,p 0x1218c6)] ?_
  decide +kernel

theorem step43497 : Forces 13 101 9 [1,0,0,0,0,0,6,8,0,4,3,2] [] Required := by
  refine priced 10004 [(517,p 0x32625031272e8a26962882),(173,p 0x32625031272689e5922082),(862,p 0x1e59238a1082),(1551,p 0x59238a1082)] ?_
  decide +kernel

theorem step43498 : Forces 13 101 9 [1,0,0,0,0,0,6,0,8,4,3,2] [] Required := by
  refine priced 10000 [(333,p 0x192d072279e68e1882),(334,p 0x1321071e79648e1882),(1666,p 0x1321071e69638e1882),(334,p 0x1121071e69638a1082)] ?_
  decide +kernel

theorem step19407 : Forces 13 101 8 [1,0,0,0,0,0,6,0,0,4,3,2] [] Required := by
  refine splitGap ?_ step43491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43492⟩, step43493⟩, step43494⟩, step43495⟩, step43496⟩, True.intro⟩, step43497⟩, step43498⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8819 : Forces 13 101 7 [1,0,0,0,0,0,6,0,0,4,3,2] [] Required := by
  refine advance 9 11 ?_ step19407
  decide +kernel

theorem step8820 : Forces 13 101 7 [1,0,0,0,0,0,0,6,0,4,3,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0aa289a6922082),(2,p 0x79a59238a1082)] ?_
  decide +kernel

theorem step8821 : Forces 13 101 7 [1,0,0,0,0,0,0,0,6,4,3,2] [] Required := by
  refine priced 10000 [(238,p 0x32ca689e7962882),(238,p 0x329a279e7922082),(1667,p 0x2689e69638e1882)] ?_
  decide +kernel

theorem step3315 : Forces 13 101 6 [1,0,0,0,0,0,0,0,0,4,3,2] [] Required := by
  refine splitGap ?_ step8813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8814⟩, step8815⟩, step8816⟩, step8817⟩, step8818⟩, step8819⟩, step8820⟩, step8821⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step998 : Forces 13 101 5 [1,0,0,0,0,0,0,0,0,4,3,2] [] Required := by
  refine advance 10 12 ?_ step3315
  decide +kernel

theorem step20 : Forces 13 101 3 [0,1,0,0,0,0,0,0,0,0,0,0] [2] Required := by
  refine priced 18 [(1,p 0x32cb2cb29a689e58a310b),(1,p 0x32cb2ca69a279a4883109),(1,p 0x32cb29a689e6963863107),(6,p 0x18c603)] ?_
  decide +kernel

theorem step999 : Forces 13 101 5 [2,1,0,0,0,0,0,0,0,0,0,0] [4] Required := by
  refine priced 18 [(1,p 0x196596594d344f2c518828c2),(1,p 0x196596534d13cd24418820c2),(1,p 0x196594d344f34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step1000 : Forces 13 101 5 [2,1,4,0,0,0,0,0,0,0,0,0] [] Required := by
  refine priced 9999 [(96,p 0xcb2cb2baa9a278c41862083102),(385,p 0xcb2cb2aa689e68a41852082902),(384,p 0xcb2cae9a689e58841842082102),(289,p 0xcb2caa9a289e58841842082102),(384,p 0xcb2caa9a279a58841842082102),(1026,p 0x32caa9a679a294a),(353,p 0x32baa9a279a294a),(96,p 0x6318294a2279a294a),(352,p 0x18c60a52879a294a)] ?_
  decide +kernel

end Pure13L101
