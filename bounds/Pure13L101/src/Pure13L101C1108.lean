import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7272 : Forces 13 101 7 [1,0,0,3,0,0,0,0,0,4,5,2] [6] Required := by
  refine priced 18 [(1,p 0x6594d34472905962882),(1,p 0x6534d13c62904922082),(1,p 0x4d344f34529038e1882)] ?_
  decide +kernel

theorem step7273 : Forces 13 101 7 [1,6,0,3,0,0,0,0,0,4,5,2] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step7274 : Forces 13 101 7 [1,0,6,3,0,0,0,0,0,4,5,2] [] Required := by
  refine collision 2 4 9 11 9 ?_
  decide +kernel

theorem step7275 : Forces 13 101 7 [1,0,0,3,6,0,0,0,0,4,5,2] [] Required := by
  refine collision 3 5 9 11 9 ?_
  decide +kernel

theorem step35268 : Forces 13 101 9 [1,0,0,3,0,6,0,0,0,4,5,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc4472905962882),(1,p 0x329a641cc3c62904922082),(1,p 0x269a239cc34529038e1882)] ?_
  decide +kernel

theorem step35269 : Forces 13 101 9 [1,8,0,3,0,6,0,0,0,4,5,2] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step35270 : Forces 13 101 9 [1,0,8,3,0,6,0,0,0,4,5,2] [] Required := by
  refine collision 2 4 9 12 11 ?_
  decide +kernel

theorem step35271 : Forces 13 101 9 [1,0,0,3,8,6,0,0,0,4,5,2] [] Required := by
  refine collision 3 5 9 12 11 ?_
  decide +kernel

theorem step134974 : Forces 13 101 11 [1,0,0,3,0,6,8,0,0,4,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c4472905962882),(1,p 0x194c941c420c3c62904922082),(1,p 0x9a6420e34529038e1882)] ?_
  decide +kernel

theorem step134975 : Forces 13 101 11 [1,10,0,3,0,6,8,0,0,4,5,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step134976 : Forces 13 101 11 [1,0,10,3,0,6,8,0,0,4,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xcaa420e21061e314814a3122082),(1666,p 0x4210)] ?_
  decide +kernel

theorem step134977 : Forces 13 101 11 [1,0,0,3,10,6,8,0,0,4,5,2] [] Required := by
  refine priced 2 [(1,p 0x54842048a1082)] ?_
  decide +kernel

theorem step303796 : Forces 13 101 13 [1,0,0,3,0,6,8,10,0,4,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c4472905962882),(1,p 0x6494a04a4e3c62904922082),(1,p 0x264a5034529038e1882)] ?_
  decide +kernel

theorem step438569 : Forces 13 101 16 [1,12,0,3,0,6,8,10,0,4,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step438570 : Forces 13 101 16 [1,12,15,3,0,6,8,10,0,4,5,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step438571 : Forces 13 101 16 [1,12,0,3,15,6,8,10,0,4,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step438572 : Forces 13 101 16 [1,12,0,3,0,6,8,10,15,4,5,2] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step418359 : Forces 13 101 15 [1,12,0,3,0,6,8,10,0,4,5,2] [] Required := by
  refine splitGap ?_ step438569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438570⟩, True.intro⟩, step438571⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438572⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377276 : Forces 13 101 14 [1,12,0,3,0,6,8,10,0,4,5,2] [] Required := by
  refine advance 5 7 ?_ step418359
  decide +kernel

theorem step303797 : Forces 13 101 13 [1,12,0,3,0,6,8,10,0,4,5,2] [] Required := by
  refine advance 0 2 ?_ step377276
  decide +kernel

theorem step303798 : Forces 13 101 13 [1,0,12,3,0,6,8,10,0,4,5,2] [] Required := by
  refine priced 10002 [(385,p 0x64c4a0624e29262241481ca3162882),(384,p 0x1929281e394814a3122082),(2308,p 0x4a5214a50a1082)] ?_
  decide +kernel

theorem step303799 : Forces 13 101 13 [1,0,0,3,12,6,8,10,0,4,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step303800 : Forces 13 101 13 [1,0,0,3,0,6,8,10,12,4,5,2] [] Required := by
  refine priced 18 [(1,p 0x4472905962882),(1,p 0x3c62904922082),(1,p 0x34529038e1882)] ?_
  decide +kernel

theorem step211276 : Forces 13 101 12 [1,0,0,3,0,6,8,10,0,4,5,2] [] Required := by
  refine splitGap ?_ step303796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step303797⟩, step303798⟩, True.intro⟩, step303799⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303800⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134978 : Forces 13 101 11 [1,0,0,3,0,6,8,10,0,4,5,2] [] Required := by
  refine advance 9 12 ?_ step211276
  decide +kernel

theorem step134979 : Forces 13 101 11 [1,0,0,3,0,6,8,0,10,4,5,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step75143 : Forces 13 101 10 [1,0,0,3,0,6,8,0,0,4,5,2] [] Required := by
  refine splitGap ?_ step134974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step134975⟩, step134976⟩, True.intro⟩, step134977⟩, True.intro⟩, True.intro⟩, step134978⟩, step134979⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35272 : Forces 13 101 9 [1,0,0,3,0,6,8,0,0,4,5,2] [] Required := by
  refine advance 9 11 ?_ step75143
  decide +kernel

theorem step134980 : Forces 13 101 11 [1,0,0,3,0,6,0,8,0,4,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step134981 : Forces 13 101 11 [1,10,0,3,0,6,0,8,0,4,5,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step134982 : Forces 13 101 11 [1,0,10,3,0,6,0,8,0,4,5,2] [] Required := by
  refine priced 10002 [(1111,p 0xc94941120e61e314818a3122082),(556,p 0x64a4a0890730d18a4122082)] ?_
  decide +kernel

theorem step134983 : Forces 13 101 11 [1,0,0,3,10,6,0,8,0,4,5,2] [] Required := by
  refine priced 9998 [(161,p 0xc98941320e610728839079a3082),(645,p 0xc98941320e61072873906922082),(484,p 0x525244739848a1082),(1775,p 0x12948739c38a1082)] ?_
  decide +kernel

theorem step303801 : Forces 13 101 13 [1,0,0,3,0,6,10,8,0,4,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c4472905962882),(1,p 0x6494a04a4e3c62904922082),(1,p 0x264a5034529038e1882)] ?_
  decide +kernel

theorem step418360 : Forces 13 101 15 [1,12,0,3,0,6,10,8,0,4,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step438573 : Forces 13 101 16 [1,12,14,3,0,6,10,8,0,4,5,2] [15] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step438574 : Forces 13 101 16 [1,12,14,3,15,6,10,8,0,4,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step438575 : Forces 13 101 16 [1,12,14,3,0,6,10,8,15,4,5,2] [] Required := by
  refine collision 1 3 8 12 26 ?_
  decide +kernel

theorem step418361 : Forces 13 101 15 [1,12,14,3,0,6,10,8,0,4,5,2] [] Required := by
  refine splitGap ?_ step438573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438574⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438575⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418362 : Forces 13 101 15 [1,12,0,3,14,6,10,8,0,4,5,2] [] Required := by
  refine priced 9998 [(714,p 0xc98940a49c4a4c34418820c2),(2143,p 0x94a420c6)] ?_
  decide +kernel

theorem step418363 : Forces 13 101 15 [1,12,0,3,0,6,10,8,14,4,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step377277 : Forces 13 101 14 [1,12,0,3,0,6,10,8,0,4,5,2] [] Required := by
  refine splitGap ?_ step418360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418361⟩, True.intro⟩, step418362⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418363⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303802 : Forces 13 101 13 [1,12,0,3,0,6,10,8,0,4,5,2] [] Required := by
  refine advance 0 2 ?_ step377277
  decide +kernel

theorem step377278 : Forces 13 101 14 [1,0,12,3,0,6,10,8,0,4,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step449910 : Forces 13 101 18 [1,13,12,3,0,6,10,8,0,4,5,2] [17] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step449911 : Forces 13 101 18 [1,13,12,3,17,6,10,8,0,4,5,2] [] Required := by
  refine collision 0 3 3 6 26 ?_
  decide +kernel

theorem step449912 : Forces 13 101 18 [1,13,12,3,0,6,10,8,17,4,5,2] [] Required := by
  refine collision 1 4 8 12 28 ?_
  decide +kernel

theorem step446662 : Forces 13 101 17 [1,13,12,3,0,6,10,8,0,4,5,2] [] Required := by
  refine splitGap ?_ step449910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449911⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449912⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438576 : Forces 13 101 16 [1,13,12,3,0,6,10,8,0,4,5,2] [] Required := by
  refine advance 5 7 ?_ step446662
  decide +kernel

theorem step418364 : Forces 13 101 15 [1,13,12,3,0,6,10,8,0,4,5,2] [] Required := by
  refine advance 2 4 ?_ step438576
  decide +kernel

theorem step377279 : Forces 13 101 14 [1,13,12,3,0,6,10,8,0,4,5,2] [] Required := by
  refine advance 0 2 ?_ step418364
  decide +kernel

theorem step377280 : Forces 13 101 14 [1,0,12,3,13,6,10,8,0,4,5,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step377281 : Forces 13 101 14 [1,0,12,3,0,6,10,8,13,4,5,2] [] Required := by
  refine collision 5 8 8 12 24 ?_
  decide +kernel

theorem step303803 : Forces 13 101 13 [1,0,12,3,0,6,10,8,0,4,5,2] [] Required := by
  refine splitGap ?_ step377278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step377279⟩, True.intro⟩, True.intro⟩, step377280⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377281⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303804 : Forces 13 101 13 [1,0,0,3,12,6,10,8,0,4,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step303805 : Forces 13 101 13 [1,0,0,3,0,6,10,8,12,4,5,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step211277 : Forces 13 101 12 [1,0,0,3,0,6,10,8,0,4,5,2] [] Required := by
  refine splitGap ?_ step303801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step303802⟩, step303803⟩, True.intro⟩, step303804⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303805⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134984 : Forces 13 101 11 [1,0,0,3,0,6,10,8,0,4,5,2] [] Required := by
  refine advance 9 12 ?_ step211277
  decide +kernel

theorem step134985 : Forces 13 101 11 [1,0,0,3,0,6,0,8,10,4,5,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step75144 : Forces 13 101 10 [1,0,0,3,0,6,0,8,0,4,5,2] [] Required := by
  refine splitGap ?_ step134980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step134981⟩, step134982⟩, True.intro⟩, step134983⟩, True.intro⟩, step134984⟩, True.intro⟩, step134985⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35273 : Forces 13 101 9 [1,0,0,3,0,6,0,8,0,4,5,2] [] Required := by
  refine advance 9 11 ?_ step75144
  decide +kernel

theorem step35274 : Forces 13 101 9 [1,0,0,3,0,6,0,0,8,4,5,2] [] Required := by
  refine priced 10002 [(952,p 0xba649cc3c72905922082),(477,p 0xaa239cc3c62904922082),(238,p 0x99e39cc34629048a1082)] ?_
  decide +kernel

theorem step15790 : Forces 13 101 8 [1,0,0,3,0,6,0,0,0,4,5,2] [] Required := by
  refine splitGap ?_ step35268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35269⟩, step35270⟩, True.intro⟩, step35271⟩, True.intro⟩, step35272⟩, step35273⟩, step35274⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7276 : Forces 13 101 7 [1,0,0,3,0,6,0,0,0,4,5,2] [] Required := by
  refine advance 10 12 ?_ step15790
  decide +kernel

theorem step7277 : Forces 13 101 7 [1,0,0,3,0,0,6,0,0,4,5,2] [] Required := by
  refine priced 2 [(1,p 0x2a890838f2c529048a1082)] ?_
  decide +kernel

theorem step35275 : Forces 13 101 9 [1,0,0,3,0,0,0,6,0,4,5,2] [8] Required := by
  refine priced 18 [(1,p 0x3262504d34472905962882),(1,p 0x324a504d13c62904922082),(1,p 0x264a5044f34529038e1882)] ?_
  decide +kernel

theorem step35276 : Forces 13 101 9 [1,8,0,3,0,0,0,6,0,4,5,2] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step35277 : Forces 13 101 9 [1,0,8,3,0,0,0,6,0,4,5,2] [] Required := by
  refine collision 2 4 9 12 11 ?_
  decide +kernel

theorem step35278 : Forces 13 101 9 [1,0,0,3,8,0,0,6,0,4,5,2] [] Required := by
  refine collision 3 5 9 12 11 ?_
  decide +kernel

theorem step134986 : Forces 13 101 11 [1,0,0,3,0,8,0,6,0,4,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step134987 : Forces 13 101 11 [1,10,0,3,0,8,0,6,0,4,5,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step134988 : Forces 13 101 11 [1,0,10,3,0,8,0,6,0,4,5,2] [] Required := by
  refine priced 10000 [(833,p 0xc98941320e61e394818a3122082),(417,p 0xc94941120e61a314814a3122082),(1250,p 0x41ce14a50a1082)] ?_
  decide +kernel

theorem step134989 : Forces 13 101 11 [1,0,0,3,10,8,0,6,0,4,5,2] [] Required := by
  refine priced 9998 [(161,p 0xc98941320e610728839079a3082),(645,p 0xc98941320e61072873906922082),(484,p 0x525244739848a1082),(1775,p 0x12948739c38a1082)] ?_
  decide +kernel

theorem step134990 : Forces 13 101 11 [1,0,0,3,0,8,10,6,0,4,5,2] [] Required := by
  refine priced 16 [(1,p 0xc98940c49c524c4482906962882),(2,p 0x4a522c529048a1082),(2,p 0x38a1082)] ?_
  decide +kernel

theorem step134991 : Forces 13 101 11 [1,0,0,3,0,8,0,6,10,4,5,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step75145 : Forces 13 101 10 [1,0,0,3,0,8,0,6,0,4,5,2] [] Required := by
  refine splitGap ?_ step134986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step134987⟩, step134988⟩, True.intro⟩, step134989⟩, True.intro⟩, step134990⟩, True.intro⟩, step134991⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35279 : Forces 13 101 9 [1,0,0,3,0,8,0,6,0,4,5,2] [] Required := by
  refine advance 9 11 ?_ step75145
  decide +kernel

theorem step35280 : Forces 13 101 9 [1,0,0,3,0,0,8,6,0,4,5,2] [] Required := by
  refine priced 9998 [(769,p 0x1931281893934482906962882),(769,p 0x34529448a1082),(770,p 0x631838a1082),(384,p 0xa1082)] ?_
  decide +kernel

theorem step35281 : Forces 13 101 9 [1,0,0,3,0,0,0,6,8,4,5,2] [] Required := by
  refine priced 18 [(1,p 0x4d34472905962882),(1,p 0x4d13c62904922082),(1,p 0x44f34529038e1882)] ?_
  decide +kernel

theorem step15791 : Forces 13 101 8 [1,0,0,3,0,0,0,6,0,4,5,2] [] Required := by
  refine splitGap ?_ step35275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35276⟩, step35277⟩, True.intro⟩, step35278⟩, step35279⟩, step35280⟩, True.intro⟩, step35281⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7278 : Forces 13 101 7 [1,0,0,3,0,0,0,6,0,4,5,2] [] Required := by
  refine advance 10 12 ?_ step15791
  decide +kernel

theorem step7279 : Forces 13 101 7 [1,0,0,3,0,0,0,0,6,4,5,2] [] Required := by
  refine priced 20 [(1,p 0x195513c72906922082),(1,p 0x134d13c62904922082),(2,p 0x1344f34529038e1882)] ?_
  decide +kernel

theorem step2905 : Forces 13 101 6 [1,0,0,3,0,0,0,0,0,4,5,2] [] Required := by
  refine splitGap ?_ step7272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7273⟩, step7274⟩, True.intro⟩, step7275⟩, step7276⟩, step7277⟩, step7278⟩, step7279⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2906 : Forces 13 101 6 [1,0,0,3,0,0,0,0,0,0,4,2] [5] Required := by
  refine priced 18 [(1,p 0x196594d34472905962882),(1,p 0x196534d13c62904922082),(1,p 0x194d344f34529038e1882)] ?_
  decide +kernel

theorem step2907 : Forces 13 101 6 [1,5,0,3,0,0,0,0,0,0,4,2] [] Required := by
  refine collision 0 2 10 12 6 ?_
  decide +kernel

theorem step2908 : Forces 13 101 6 [1,0,5,3,0,0,0,0,0,0,4,2] [] Required := by
  refine priced 10002 [(333,p 0xcb2caa9a239481ca3162882),(223,p 0xcb2aa689e314818a3122082),(222,p 0xcb29a689a314818a3122082),(444,p 0xcb29a689a294814a3122082),(111,p 0xcaa9a289a294814a3122082),(223,p 0xca69a289a294814a3122082),(333,p 0x89e318c)] ?_
  decide +kernel

theorem step2909 : Forces 13 101 6 [1,0,0,3,5,0,0,0,0,0,4,2] [] Required := by
  refine priced 10001 [(325,p 0xcb2caa89062883106962882),(389,p 0xcb2ca689062883106962882),(65,p 0xcb2ca689062873106962882),(195,p 0xcb2aa688e62873105962882),(65,p 0xcb29a688e62873105922082),(455,p 0x5d344f18c60a1082),(454,p 0x4a521ce70a1082)] ?_
  decide +kernel

theorem step15792 : Forces 13 101 8 [1,0,0,3,0,5,0,0,0,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc4472905962882),(1,p 0xcb29a641cc3c62904922082),(1,p 0xca69a239cc34529038e1882)] ?_
  decide +kernel

end Pure13L101
