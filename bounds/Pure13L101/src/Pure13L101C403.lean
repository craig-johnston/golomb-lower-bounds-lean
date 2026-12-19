import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5699 : Forces 13 101 7 [1,0,0,5,0,0,2,0,0,0,4,3] [6] Required := by
  refine priced 18 [(1,p 0xcb2c9283934472905962882),(1,p 0xcb299283913c62904922082),(1,p 0xca6990838f34529038e1882)] ?_
  decide +kernel

theorem step5700 : Forces 13 101 7 [1,6,0,5,0,0,2,0,0,0,4,3] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step5701 : Forces 13 101 7 [1,0,6,5,0,0,2,0,0,0,4,3] [] Required := by
  refine priced 10002 [(80,p 0x65964c41cca6414820a31e3882),(6,p 0x65964c41c9a2414820a31e3882),(154,p 0x65964c41c9a241481ca3162882),(834,p 0x6594c941c89e314814a3122082),(349,p 0x6554c941c896294814a3122082),(160,p 0x329a2420e3cb14a40e1882)] ?_
  decide +kernel

theorem step5702 : Forces 13 101 7 [1,0,0,5,6,0,2,0,0,0,4,3] [] Required := by
  refine priced 10000 [(370,p 0x65964c41c99062883107962882),(371,p 0x65954a41c89062873105962882),(370,p 0x6594c941c88e62873105922082),(370,p 0x294a0a1082),(556,p 0xa1082)] ?_
  decide +kernel

theorem step5703 : Forces 13 101 7 [1,0,0,5,0,6,2,0,0,0,4,3] [] Required := by
  refine priced 10002 [(169,p 0x65964c41c620c4c829089e3882),(43,p 0x65964c41c620c4c829079a3082),(296,p 0x6594c941c4a0c3c72904922082),(721,p 0x6594c941c420c3c72904922082),(635,p 0x14a50842038a1082),(85,p 0x294a0a1082)] ?_
  decide +kernel

theorem step5704 : Forces 13 101 7 [1,0,0,5,0,0,2,6,0,0,4,3] [] Required := by
  refine priced 10002 [(526,p 0x65931281893934482907962882),(211,p 0x65931281893934482906962882),(52,p 0x65325281293912c52904922082),(264,p 0xc9294912c52904922082),(210,p 0x14a50731838a1082),(895,p 0xa1082)] ?_
  decide +kernel

theorem step27589 : Forces 13 101 9 [1,0,0,5,0,0,2,0,6,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524c9283934472905962882),(1,p 0x64c52499283913c62904922082),(1,p 0xc528990838f34529038e1882)] ?_
  decide +kernel

theorem step111938 : Forces 13 101 11 [1,8,0,5,0,0,2,0,6,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step179632 : Forces 13 101 12 [1,8,10,5,0,0,2,0,6,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step179633 : Forces 13 101 12 [1,8,10,5,11,0,2,0,6,0,4,3] [] Required := by
  refine priced 8 [(1,p 0x1931492a520e4c73143988)] ?_
  decide +kernel

theorem step179634 : Forces 13 101 12 [1,8,10,5,0,11,2,0,6,0,4,3] [] Required := by
  refine priced 11 [(1,p 0x3262924c941c4a0c3c72902946),(1,p 0x192d49264a0e21061e2948)] ?_
  decide +kernel

theorem step179635 : Forces 13 101 12 [1,8,10,5,0,0,2,11,6,0,4,3] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step179636 : Forces 13 101 12 [1,8,10,5,0,0,2,0,6,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step111939 : Forces 13 101 11 [1,8,10,5,0,0,2,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step179632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179633⟩, step179634⟩, True.intro⟩, step179635⟩, True.intro⟩, step179636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111940 : Forces 13 101 11 [1,8,0,5,10,0,2,0,6,0,4,3] [] Required := by
  refine priced 10003 [(556,p 0x19314932620e4c831439883c518828c2),(555,p 0x193149264a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step111941 : Forces 13 101 11 [1,8,0,5,0,10,2,0,6,0,4,3] [] Required := by
  refine priced 9997 [(370,p 0x1931492e520e25062239482c418820c2),(741,p 0x193149264a0e25061e39482c418820c2),(370,p 0x193149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step111942 : Forces 13 101 11 [1,8,0,5,0,0,2,10,6,0,4,3] [] Required := by
  refine priced 10000 [(523,p 0x19314918a40c51c9a641483c518828c2),(58,p 0x19314918a40c51c9a239482c518828c2),(233,p 0xc98a48a52099e31482c418820c2),(349,p 0x64a524896294824418820c2)] ?_
  decide +kernel

theorem step111943 : Forces 13 101 11 [1,8,0,5,0,0,2,0,6,10,4,3] [] Required := by
  refine priced 7 [(1,p 0x54a41c89e39482c418820c2)] ?_
  decide +kernel

theorem step59490 : Forces 13 101 10 [1,8,0,5,0,0,2,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step111938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111939⟩, True.intro⟩, step111940⟩, step111941⟩, True.intro⟩, step111942⟩, True.intro⟩, step111943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27590 : Forces 13 101 9 [1,8,0,5,0,0,2,0,6,0,4,3] [] Required := by
  refine advance 0 2 ?_ step59490
  decide +kernel

theorem step27591 : Forces 13 101 9 [1,0,8,5,0,0,2,0,6,0,4,3] [] Required := by
  refine priced 10004 [(97,p 0x32629264b41c9a639481ca3162882),(226,p 0x3262925ca41c9a239481ca3162882),(258,p 0x3262924c941c99e294814a3122082),(677,p 0x3262924c941c89e294814a3122082),(258,p 0x325a924c941c89e294814a3122082),(65,p 0x992838f14a50e1882)] ?_
  decide +kernel

theorem step27592 : Forces 13 101 9 [1,0,0,5,8,0,2,0,6,0,4,3] [] Required := by
  refine priced 102 [(3,p 0x32629264c41c99262883107962882),(2,p 0x32629264c41c88e62873105962882),(7,p 0x3262924c941c88e62873105922082)] ?_
  decide +kernel

theorem step27593 : Forces 13 101 9 [1,0,0,5,0,8,2,0,6,0,4,3] [] Required := by
  refine priced 9997 [(169,p 0x32629264c41c620c4c929089e3882),(170,p 0x32629254a41c4a0c4472905922082),(1017,p 0x3262924c941c420c3c62904922082)] ?_
  decide +kernel

theorem step27594 : Forces 13 101 9 [1,0,0,5,0,0,2,8,6,0,4,3] [] Required := by
  refine priced 9998 [(263,p 0x326292314818a3974c92907962882),(198,p 0x326292314818a3934c82907962882),(328,p 0x326292314818a3934472905962882),(132,p 0x731848a1082),(1711,p 0x38a1082)] ?_
  decide +kernel

theorem step27595 : Forces 13 101 9 [1,0,0,5,0,0,2,0,6,8,4,3] [] Required := by
  refine priced 10002 [(357,p 0xc9683913c72905922082),(476,p 0x99283913c62905922082),(477,p 0x992838f3c62904922082),(119,p 0x992838f3c629048e1882),(833,p 0x890838f2c529038a1082)] ?_
  decide +kernel

theorem step12630 : Forces 13 101 8 [1,0,0,5,0,0,2,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step27589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step27590⟩, step27591⟩, True.intro⟩, step27592⟩, step27593⟩, True.intro⟩, step27594⟩, True.intro⟩, step27595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5705 : Forces 13 101 7 [1,0,0,5,0,0,2,0,6,0,4,3] [] Required := by
  refine advance 10 12 ?_ step12630
  decide +kernel

theorem step5706 : Forces 13 101 7 [1,0,0,5,0,0,2,0,0,6,4,3] [] Required := by
  refine priced 2 [(1,p 0x2a890838f2c529048a1082)] ?_
  decide +kernel

theorem step2156 : Forces 13 101 6 [1,0,0,5,0,0,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step5699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5700⟩, step5701⟩, True.intro⟩, step5702⟩, step5703⟩, True.intro⟩, step5704⟩, step5705⟩, step5706⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
