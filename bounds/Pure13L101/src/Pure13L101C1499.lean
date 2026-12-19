import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8561 : Forces 13 101 7 [1,0,0,4,0,0,0,0,0,3,5,2] [6] Required := by
  refine priced 18 [(1,p 0x6594d34472905962882),(1,p 0x6534d13c62904922082),(1,p 0x4d344f34529038e1882)] ?_
  decide +kernel

theorem step8562 : Forces 13 101 7 [1,6,0,4,0,0,0,0,0,3,5,2] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step8563 : Forces 13 101 7 [1,0,6,4,0,0,0,0,0,3,5,2] [] Required := by
  refine collision 2 4 9 12 10 ?_
  decide +kernel

theorem step8564 : Forces 13 101 7 [1,0,0,4,6,0,0,0,0,3,5,2] [] Required := by
  refine collision 3 5 9 12 10 ?_
  decide +kernel

theorem step85367 : Forces 13 101 10 [1,0,0,4,0,6,0,0,0,3,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32ca649cc4472905962882),(1,p 0x329a641cc3c62904922082),(1,p 0x269a239cc34529038e1882)] ?_
  decide +kernel

theorem step85368 : Forces 13 101 10 [1,9,0,4,0,6,0,0,0,3,5,2] [] Required := by
  refine collision 0 2 9 12 10 ?_
  decide +kernel

theorem step85369 : Forces 13 101 10 [1,0,9,4,0,6,0,0,0,3,5,2] [] Required := by
  refine priced 50 [(1,p 0x1965320e61e394818a3162882),(3,p 0x1965320e61e394818a3122082),(1,p 0x1955120e61e394818a3122082),(8,p 0x2689e39cc14a50a1082)] ?_
  decide +kernel

theorem step85370 : Forces 13 101 10 [1,0,0,4,9,6,0,0,0,3,5,2] [] Required := by
  refine priced 8 [(1,p 0x1965120e60e72873905922082),(1,p 0x113c739838a1082)] ?_
  decide +kernel

theorem step225054 : Forces 13 101 12 [1,0,0,4,0,6,9,0,0,3,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c4472905962882),(1,p 0x194c941c420c3c62904922082),(1,p 0x9a6420e34529038e1882)] ?_
  decide +kernel

theorem step225055 : Forces 13 101 12 [1,11,0,4,0,6,9,0,0,3,5,2] [] Required := by
  refine priced 1 [(1,p 0x990840529418c6)] ?_
  decide +kernel

theorem step225056 : Forces 13 101 12 [1,0,11,4,0,6,9,0,0,3,5,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step225057 : Forces 13 101 12 [1,0,0,4,11,6,9,0,0,3,5,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step318353 : Forces 13 101 13 [1,0,0,4,0,6,9,11,0,3,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c4472905962882),(1,p 0x6494a04a4e3c62904922082),(1,p 0x264a5034529038e1882)] ?_
  decide +kernel

theorem step424115 : Forces 13 101 15 [1,12,0,4,0,6,9,11,0,3,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step424116 : Forces 13 101 15 [1,12,14,4,0,6,9,11,0,3,5,2] [] Required := by
  refine collision 1 3 5 8 26 ?_
  decide +kernel

theorem step424117 : Forces 13 101 15 [1,12,0,4,14,6,9,11,0,3,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step424118 : Forces 13 101 15 [1,12,0,4,0,6,9,11,14,3,5,2] [] Required := by
  refine priced 8 [(1,p 0x2239482c418820c2)] ?_
  decide +kernel

theorem step387395 : Forces 13 101 14 [1,12,0,4,0,6,9,11,0,3,5,2] [] Required := by
  refine splitGap ?_ step424115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424116⟩, True.intro⟩, step424117⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318354 : Forces 13 101 13 [1,12,0,4,0,6,9,11,0,3,5,2] [] Required := by
  refine advance 0 2 ?_ step387395
  decide +kernel

theorem step318355 : Forces 13 101 13 [1,0,12,4,0,6,9,11,0,3,5,2] [] Required := by
  refine priced 6 [(1,p 0x1929281e314814a3122082)] ?_
  decide +kernel

theorem step318356 : Forces 13 101 13 [1,0,0,4,12,6,9,11,0,3,5,2] [] Required := by
  refine priced 2 [(1,p 0xa4a448a1082)] ?_
  decide +kernel

theorem step318357 : Forces 13 101 13 [1,0,0,4,0,6,9,11,12,3,5,2] [] Required := by
  refine collision 6 8 8 11 20 ?_
  decide +kernel

theorem step225058 : Forces 13 101 12 [1,0,0,4,0,6,9,11,0,3,5,2] [] Required := by
  refine splitGap ?_ step318353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step318354⟩, step318355⟩, True.intro⟩, step318356⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318357⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225059 : Forces 13 101 12 [1,0,0,4,0,6,9,0,11,3,5,2] [] Required := by
  refine priced 10002 [(286,p 0x64a41c420c3c72905922082),(1143,p 0x4c941c420c3c62904922082),(571,p 0x26420e34629048a1082)] ?_
  decide +kernel

theorem step146671 : Forces 13 101 11 [1,0,0,4,0,6,9,0,0,3,5,2] [] Required := by
  refine splitGap ?_ step225054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225055⟩, step225056⟩, True.intro⟩, step225057⟩, True.intro⟩, True.intro⟩, step225058⟩, step225059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85371 : Forces 13 101 10 [1,0,0,4,0,6,9,0,0,3,5,2] [] Required := by
  refine advance 9 12 ?_ step146671
  decide +kernel

theorem step225060 : Forces 13 101 12 [1,0,0,4,0,6,0,9,0,3,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step225061 : Forces 13 101 12 [1,11,0,4,0,6,0,9,0,3,5,2] [] Required := by
  refine priced 8 [(1,p 0xc98941120e61e31482c418820c2),(1,p 0xe738529418c6),(1,p 0x739c294a),(1,p 0x39ce)] ?_
  decide +kernel

theorem step225062 : Forces 13 101 12 [1,0,11,4,0,6,0,9,0,3,5,2] [] Required := by
  refine priced 10003 [(556,p 0xc94941120e61e394818a3122082),(1111,p 0xc94941120e61a314814a3122082)] ?_
  decide +kernel

theorem step225063 : Forces 13 101 12 [1,0,0,4,11,6,0,9,0,3,5,2] [] Required := by
  refine priced 9999 [(294,p 0xc98941120e60e72873906922082),(294,p 0xc98941120e60e72873905922082),(294,p 0xc94941120e60e72873905922082),(1177,p 0x525244739848a1082),(1176,p 0x12948739c38a1082)] ?_
  decide +kernel

theorem step318358 : Forces 13 101 13 [1,0,0,4,0,6,11,9,0,3,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c4472905962882),(1,p 0x6494a04a4e3c62904922082),(1,p 0x264a5034529038e1882)] ?_
  decide +kernel

theorem step424119 : Forces 13 101 15 [1,12,0,4,0,6,11,9,0,3,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step424120 : Forces 13 101 15 [1,12,14,4,0,6,11,9,0,3,5,2] [] Required := by
  refine collision 1 3 5 8 26 ?_
  decide +kernel

theorem step424121 : Forces 13 101 15 [1,12,0,4,14,6,11,9,0,3,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step424122 : Forces 13 101 15 [1,12,0,4,0,6,11,9,14,3,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step387396 : Forces 13 101 14 [1,12,0,4,0,6,11,9,0,3,5,2] [] Required := by
  refine splitGap ?_ step424119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424120⟩, True.intro⟩, step424121⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424122⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318359 : Forces 13 101 13 [1,12,0,4,0,6,11,9,0,3,5,2] [] Required := by
  refine advance 0 2 ?_ step387396
  decide +kernel

theorem step318360 : Forces 13 101 13 [1,0,12,4,0,6,11,9,0,3,5,2] [] Required := by
  refine priced 6 [(1,p 0x1929281e314814a3122082)] ?_
  decide +kernel

theorem step318361 : Forces 13 101 13 [1,0,0,4,12,6,11,9,0,3,5,2] [] Required := by
  refine priced 2 [(1,p 0xa4a448a1082)] ?_
  decide +kernel

theorem step318362 : Forces 13 101 13 [1,0,0,4,0,6,11,9,12,3,5,2] [] Required := by
  refine collision 6 8 8 11 20 ?_
  decide +kernel

theorem step225064 : Forces 13 101 12 [1,0,0,4,0,6,11,9,0,3,5,2] [] Required := by
  refine splitGap ?_ step318358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step318359⟩, step318360⟩, True.intro⟩, step318361⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318362⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225065 : Forces 13 101 12 [1,0,0,4,0,6,0,9,11,3,5,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step146672 : Forces 13 101 11 [1,0,0,4,0,6,0,9,0,3,5,2] [] Required := by
  refine splitGap ?_ step225060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225061⟩, step225062⟩, True.intro⟩, step225063⟩, True.intro⟩, step225064⟩, True.intro⟩, step225065⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85372 : Forces 13 101 10 [1,0,0,4,0,6,0,9,0,3,5,2] [] Required := by
  refine advance 9 12 ?_ step146672
  decide +kernel

theorem step85373 : Forces 13 101 10 [1,0,0,4,0,6,0,0,9,3,5,2] [] Required := by
  refine priced 10000 [(789,p 0xcaa41cc3c72906922082),(527,p 0x9a641cc3c62904922082),(263,p 0x89e39cc34629048a1082)] ?_
  decide +kernel

theorem step41150 : Forces 13 101 9 [1,0,0,4,0,6,0,0,0,3,5,2] [] Required := by
  refine splitGap ?_ step85367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step85368⟩, step85369⟩, True.intro⟩, step85370⟩, True.intro⟩, step85371⟩, step85372⟩, step85373⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18580 : Forces 13 101 8 [1,0,0,4,0,6,0,0,0,3,5,2] [] Required := by
  refine advance 9 11 ?_ step41150
  decide +kernel

theorem step8565 : Forces 13 101 7 [1,0,0,4,0,6,0,0,0,3,5,2] [] Required := by
  refine advance 10 12 ?_ step18580
  decide +kernel

theorem step8566 : Forces 13 101 7 [1,0,0,4,0,0,6,0,0,3,5,2] [] Required := by
  refine priced 2 [(1,p 0x2a890838f2c529048a1082)] ?_
  decide +kernel

theorem step8567 : Forces 13 101 7 [1,0,0,4,0,0,0,6,0,3,5,2] [] Required := by
  refine priced 10003 [(156,p 0x3262506554482906962882),(104,p 0x3262505514472906962882),(209,p 0x3262505513c72906922082),(312,p 0x3262504d13c72906922082),(209,p 0x3262504d13c62905922082),(1562,p 0xf34529438a1082),(208,p 0x3c631838a1082)] ?_
  decide +kernel

theorem step8568 : Forces 13 101 7 [1,0,0,4,0,0,0,0,6,3,5,2] [] Required := by
  refine priced 20 [(1,p 0x195513c72906922082),(1,p 0x134d13c62904922082),(2,p 0x1344f34529038e1882)] ?_
  decide +kernel

theorem step3262 : Forces 13 101 6 [1,0,0,4,0,0,0,0,0,3,5,2] [] Required := by
  refine splitGap ?_ step8561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8562⟩, step8563⟩, True.intro⟩, step8564⟩, step8565⟩, step8566⟩, step8567⟩, step8568⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3263 : Forces 13 101 6 [1,0,0,0,4,0,0,0,0,3,0,2] [5] Required := by
  refine priced 18 [(1,p 0x3262d46594d320c51e5962882),(1,p 0x3262d46534d11cc51a4922082),(1,p 0x3262d44d344f18c51638e1882)] ?_
  decide +kernel

theorem step18581 : Forces 13 101 8 [1,5,0,0,4,0,0,0,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca6990628f2c518828c2),(1,p 0x19316a329a688e628d24418820c2),(1,p 0x19316a269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step41151 : Forces 13 101 9 [1,5,7,0,4,0,0,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5196534c831478a41852082902),(1,p 0xc98b5194d344731468841842082102),(1,p 0xc98b5134d13c63142908)] ?_
  decide +kernel

theorem step41152 : Forces 13 101 9 [1,5,7,8,4,0,0,0,0,3,0,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step41153 : Forces 13 101 9 [1,5,7,0,4,8,0,0,0,3,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step85374 : Forces 13 101 10 [1,5,7,0,4,0,8,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step85375 : Forces 13 101 10 [1,5,7,9,4,0,8,0,0,3,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step85376 : Forces 13 101 10 [1,5,7,0,4,9,8,0,0,3,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step146673 : Forces 13 101 11 [1,5,7,0,4,0,8,9,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step146674 : Forces 13 101 11 [1,5,7,10,4,0,8,9,0,3,0,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step225066 : Forces 13 101 12 [1,5,7,0,4,10,8,9,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step225067 : Forces 13 101 12 [1,5,7,11,4,10,8,9,0,3,0,2] [] Required := by
  refine collision 1 5 5 8 27 ?_
  decide +kernel

theorem step225068 : Forces 13 101 12 [1,5,7,0,4,10,8,9,11,3,0,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step225069 : Forces 13 101 12 [1,5,7,0,4,10,8,9,0,3,11,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step146675 : Forces 13 101 11 [1,5,7,0,4,10,8,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step225066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225068⟩, True.intro⟩, step225069⟩, True.intro⟩
  decide +kernel

theorem step146676 : Forces 13 101 11 [1,5,7,0,4,0,8,9,10,3,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step146677 : Forces 13 101 11 [1,5,7,0,4,0,8,9,0,3,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step85377 : Forces 13 101 10 [1,5,7,0,4,0,8,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step146673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146674⟩, True.intro⟩, step146675⟩, True.intro⟩, True.intro⟩, step146676⟩, True.intro⟩, step146677⟩, True.intro⟩
  decide +kernel

theorem step85378 : Forces 13 101 10 [1,5,7,0,4,0,8,0,9,3,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step85379 : Forces 13 101 10 [1,5,7,0,4,0,8,0,0,3,9,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step41154 : Forces 13 101 9 [1,5,7,0,4,0,8,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step85374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85375⟩, True.intro⟩, step85376⟩, True.intro⟩, step85377⟩, step85378⟩, True.intro⟩, step85379⟩, True.intro⟩
  decide +kernel

theorem step85380 : Forces 13 101 10 [1,5,7,0,4,0,0,8,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step85381 : Forces 13 101 10 [1,5,7,9,4,0,0,8,0,3,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step85382 : Forces 13 101 10 [1,5,7,0,4,9,0,8,0,3,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step146678 : Forces 13 101 11 [1,5,7,0,4,0,9,8,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step146679 : Forces 13 101 11 [1,5,7,10,4,0,9,8,0,3,0,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step225070 : Forces 13 101 12 [1,5,7,0,4,10,9,8,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step225071 : Forces 13 101 12 [1,5,7,11,4,10,9,8,0,3,0,2] [] Required := by
  refine collision 1 5 5 8 27 ?_
  decide +kernel

theorem step225072 : Forces 13 101 12 [1,5,7,0,4,10,9,8,11,3,0,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step225073 : Forces 13 101 12 [1,5,7,0,4,10,9,8,0,3,11,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step146680 : Forces 13 101 11 [1,5,7,0,4,10,9,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step225070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225072⟩, True.intro⟩, step225073⟩, True.intro⟩
  decide +kernel

theorem step146681 : Forces 13 101 11 [1,5,7,0,4,0,9,8,10,3,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step146682 : Forces 13 101 11 [1,5,7,0,4,0,9,8,0,3,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step85383 : Forces 13 101 10 [1,5,7,0,4,0,9,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step146678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146679⟩, True.intro⟩, step146680⟩, True.intro⟩, True.intro⟩, step146681⟩, True.intro⟩, step146682⟩, True.intro⟩
  decide +kernel

theorem step85384 : Forces 13 101 10 [1,5,7,0,4,0,0,8,9,3,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step85385 : Forces 13 101 10 [1,5,7,0,4,0,0,8,0,3,9,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step41155 : Forces 13 101 9 [1,5,7,0,4,0,0,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step85380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85381⟩, True.intro⟩, step85382⟩, step85383⟩, True.intro⟩, step85384⟩, True.intro⟩, step85385⟩, True.intro⟩
  decide +kernel

theorem step41156 : Forces 13 101 9 [1,5,7,0,4,0,0,0,8,3,0,2] [] Required := by
  refine priced 10003 [(174,p 0x64c5a862d265554931478c41862083102),(69,p 0x64c5a862d255544831468c41852082902),(451,p 0x64c5a862d255544831468a41852082902),(70,p 0x64c5a862d255544731468a41852082902),(729,p 0x19316a18b49544f1cc5162106),(174,p 0x3262d444f3c63142108)] ?_
  decide +kernel

theorem step41157 : Forces 13 101 9 [1,5,7,0,4,0,0,0,0,3,8,2] [] Required := by
  refine collision 0 3 9 12 13 ?_
  decide +kernel

theorem step18582 : Forces 13 101 8 [1,5,7,0,4,0,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step41151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41152⟩, True.intro⟩, step41153⟩, step41154⟩, step41155⟩, step41156⟩, True.intro⟩, step41157⟩, True.intro⟩
  decide +kernel

theorem step18583 : Forces 13 101 8 [1,5,0,7,4,0,0,0,0,3,0,2] [] Required := by
  refine priced 10000 [(270,p 0xc98b519655448314398834518828c2),(541,p 0xc98b5195d544831439882c518828c2),(203,p 0xc98b51955344831439882c518828c2),(67,p 0xc98b51955344731439882c518828c2),(541,p 0x64c5a89a279a318a),(67,p 0x64c5a889e318c)] ?_
  decide +kernel

theorem step41158 : Forces 13 101 9 [1,5,0,0,4,7,0,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step85386 : Forces 13 101 10 [1,5,8,0,4,7,0,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839478a41852082902),(1,p 0x64c5a8ca6990730739468841842082102),(1,p 0x3262d44d34473982908)] ?_
  decide +kernel

theorem step85387 : Forces 13 101 10 [1,5,8,9,4,7,0,0,0,3,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step85388 : Forces 13 101 10 [1,5,8,0,4,7,9,0,0,3,0,2] [] Required := by
  refine priced 50 [(1,p 0x3262d4659290714830a41478e41862083102),(3,p 0x3262d4655290710830841468c41852082902),(6,p 0xc98b51544841c2108)] ?_
  decide +kernel

theorem step146683 : Forces 13 101 11 [1,5,8,0,4,7,0,9,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step146684 : Forces 13 101 11 [1,5,8,10,4,7,0,9,0,3,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step146685 : Forces 13 101 11 [1,5,8,0,4,7,10,9,0,3,0,2] [] Required := by
  refine priced 9999 [(283,p 0x19316a326250312714930a49488e41872083902),(94,p 0xc98b5152928162106),(1604,p 0xc98b5152528162106),(94,p 0x3262d45494a02108)] ?_
  decide +kernel

theorem step146686 : Forces 13 101 11 [1,5,8,0,4,7,0,9,10,3,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step146687 : Forces 13 101 11 [1,5,8,0,4,7,0,9,0,3,10,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step85389 : Forces 13 101 10 [1,5,8,0,4,7,0,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step146683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146684⟩, True.intro⟩, True.intro⟩, step146685⟩, True.intro⟩, step146686⟩, True.intro⟩, step146687⟩, True.intro⟩
  decide +kernel

theorem step85390 : Forces 13 101 10 [1,5,8,0,4,7,0,0,9,3,0,2] [] Required := by
  refine priced 10000 [(567,p 0x3262d4316932a94730939478c41862083102),(178,p 0x3262d431692a88e730739468a41842082102),(283,p 0x19316a2678e73073942908),(532,p 0xc98b5133c73982108),(284,p 0xc98b5113c73982108)] ?_
  decide +kernel

theorem step85391 : Forces 13 101 10 [1,5,8,0,4,7,0,0,0,3,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step41159 : Forces 13 101 9 [1,5,8,0,4,7,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step85386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85387⟩, True.intro⟩, True.intro⟩, step85388⟩, step85389⟩, step85390⟩, True.intro⟩, step85391⟩, True.intro⟩
  decide +kernel

theorem step41160 : Forces 13 101 9 [1,5,0,8,4,7,0,0,0,3,0,2] [] Required := by
  refine priced 10000 [(833,p 0x64c5a8cb2a90730839441c834618830c2),(834,p 0x19316a2a89e39cc)] ?_
  decide +kernel

theorem step41161 : Forces 13 101 9 [1,5,0,0,4,7,8,0,0,3,0,2] [] Required := by
  refine priced 10005 [(104,p 0x64c5a8cb2620e29061482913c718838c2),(313,p 0x64c5a8cb2620e29061482913c618830c2),(625,p 0x19316a2a890838d1c318818c2),(833,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step85392 : Forces 13 101 10 [1,5,0,0,4,7,0,8,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step146688 : Forces 13 101 11 [1,5,9,0,4,7,0,8,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step146689 : Forces 13 101 11 [1,5,9,10,4,7,0,8,0,3,0,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step146690 : Forces 13 101 11 [1,5,9,0,4,7,10,8,0,3,0,2] [] Required := by
  refine priced 9999 [(283,p 0x19316a326250312714930a49488e41872083902),(94,p 0xc98b5152928162106),(1604,p 0xc98b5152528162106),(94,p 0x3262d45494a02108)] ?_
  decide +kernel

theorem step146691 : Forces 13 101 11 [1,5,9,0,4,7,0,8,10,3,0,2] [] Required := by
  refine priced 40 [(3,p 0x19316a18b48c5a0a92730839468c41862083102),(4,p 0x3262d44473982108),(1,p 0x39ce)] ?_
  decide +kernel

theorem step146692 : Forces 13 101 11 [1,5,9,0,4,7,0,8,0,3,10,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step85393 : Forces 13 101 10 [1,5,9,0,4,7,0,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step146688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146689⟩, True.intro⟩, True.intro⟩, step146690⟩, True.intro⟩, step146691⟩, True.intro⟩, step146692⟩, True.intro⟩
  decide +kernel

theorem step85394 : Forces 13 101 10 [1,5,0,9,4,7,0,8,0,3,0,2] [] Required := by
  refine priced 10000 [(833,p 0x3262d464c4a0a92730839441c834618830c2),(278,p 0x3262d45494a039ce),(556,p 0x64c5a839ce)] ?_
  decide +kernel

theorem step85395 : Forces 13 101 10 [1,5,0,0,4,7,9,8,0,3,0,2] [] Required := by
  refine priced 10006 [(455,p 0x3262d464c4a0624e29261492913c618830c2),(454,p 0x19316a14948d1c318818c2),(909,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step85396 : Forces 13 101 10 [1,5,0,0,4,7,0,8,9,3,0,2] [] Required := by
  refine priced 10000 [(714,p 0x3262d4316918b41528e610728f34518828c2),(238,p 0xc98b50c5a488e730d1c318818c2),(358,p 0x64c5a888e730b1c318818c2),(357,p 0x19316a0e738b1c318818c2)] ?_
  decide +kernel

theorem step85397 : Forces 13 101 10 [1,5,0,0,4,7,0,8,0,3,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step41162 : Forces 13 101 9 [1,5,0,0,4,7,0,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step85392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85393⟩, step85394⟩, True.intro⟩, True.intro⟩, step85395⟩, True.intro⟩, step85396⟩, True.intro⟩, step85397⟩, True.intro⟩
  decide +kernel

theorem step41163 : Forces 13 101 9 [1,5,0,0,4,7,0,0,8,3,0,2] [] Required := by
  refine collision 4 6 8 10 11 ?_
  decide +kernel

theorem step41164 : Forces 13 101 9 [1,5,0,0,4,7,0,0,0,3,8,2] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step18584 : Forces 13 101 8 [1,5,0,0,4,7,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step41158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41159⟩, step41160⟩, True.intro⟩, True.intro⟩, step41161⟩, step41162⟩, step41163⟩, True.intro⟩, step41164⟩, True.intro⟩
  decide +kernel

theorem step41165 : Forces 13 101 9 [1,5,0,0,4,0,7,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step85398 : Forces 13 101 10 [1,5,8,0,4,0,7,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step85399 : Forces 13 101 10 [1,5,8,9,4,0,7,0,0,3,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step85400 : Forces 13 101 10 [1,5,8,0,4,9,7,0,0,3,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step146693 : Forces 13 101 11 [1,5,8,0,4,0,7,9,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step146694 : Forces 13 101 11 [1,5,8,10,4,0,7,9,0,3,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step146695 : Forces 13 101 11 [1,5,8,0,4,10,7,9,0,3,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step146696 : Forces 13 101 11 [1,5,8,0,4,0,7,9,10,3,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step146697 : Forces 13 101 11 [1,5,8,0,4,0,7,9,0,3,10,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step85401 : Forces 13 101 10 [1,5,8,0,4,0,7,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step146693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146694⟩, True.intro⟩, step146695⟩, True.intro⟩, True.intro⟩, step146696⟩, True.intro⟩, step146697⟩, True.intro⟩
  decide +kernel

theorem step146698 : Forces 13 101 11 [1,5,8,0,4,0,7,0,9,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step146699 : Forces 13 101 11 [1,5,8,10,4,0,7,0,9,3,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step146700 : Forces 13 101 11 [1,5,8,0,4,10,7,0,9,3,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step146701 : Forces 13 101 11 [1,5,8,0,4,0,7,10,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step146702 : Forces 13 101 11 [1,5,8,0,4,0,7,0,9,3,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step85402 : Forces 13 101 10 [1,5,8,0,4,0,7,0,9,3,0,2] [] Required := by
  refine splitGap ?_ step146698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146699⟩, True.intro⟩, step146700⟩, True.intro⟩, step146701⟩, True.intro⟩, True.intro⟩, step146702⟩, True.intro⟩
  decide +kernel

theorem step85403 : Forces 13 101 10 [1,5,8,0,4,0,7,0,0,3,9,2] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step41166 : Forces 13 101 9 [1,5,8,0,4,0,7,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step85398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85399⟩, True.intro⟩, step85400⟩, True.intro⟩, step85401⟩, step85402⟩, True.intro⟩, step85403⟩, True.intro⟩
  decide +kernel

theorem step85404 : Forces 13 101 10 [1,5,0,8,4,0,7,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step85405 : Forces 13 101 10 [1,5,9,8,4,0,7,0,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step85406 : Forces 13 101 10 [1,5,0,8,4,9,7,0,0,3,0,2] [] Required := by
  refine priced 10003 [(455,p 0x3262d4659290714830841442083c618830c2),(454,p 0xc98b51954841c420c2c418820c2),(909,p 0xc98b51544841c18c6)] ?_
  decide +kernel

theorem step85407 : Forces 13 101 10 [1,5,0,8,4,0,7,9,0,3,0,2] [] Required := by
  refine priced 28 [(1,p 0x3262d464c4a0524e448314418834518828c2),(1,p 0x3262d464c4a0524e44831441882c518828c2),(1,p 0x3262d464a4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step85408 : Forces 13 101 10 [1,5,0,8,4,0,7,0,9,3,0,2] [] Required := by
  refine collision 3 5 8 10 12 ?_
  decide +kernel

theorem step85409 : Forces 13 101 10 [1,5,0,8,4,0,7,0,0,3,9,2] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step41167 : Forces 13 101 9 [1,5,0,8,4,0,7,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step85404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85405⟩, True.intro⟩, True.intro⟩, step85406⟩, True.intro⟩, step85407⟩, step85408⟩, True.intro⟩, step85409⟩, True.intro⟩
  decide +kernel

theorem step41168 : Forces 13 101 9 [1,5,0,0,4,8,7,0,0,3,0,2] [] Required := by
  refine priced 10005 [(104,p 0x64c5a8cb2620e29061482913c718838c2),(313,p 0x64c5a8cb2620e29061482913c618830c2),(625,p 0x19316a2a890838d1c318818c2),(833,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step85410 : Forces 13 101 10 [1,5,0,0,4,0,7,8,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step85411 : Forces 13 101 10 [1,5,9,0,4,0,7,8,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step85412 : Forces 13 101 10 [1,5,0,9,4,0,7,8,0,3,0,2] [] Required := by
  refine priced 28 [(1,p 0x3262d464c4a0524e448314418834518828c2),(1,p 0x3262d464c4a0524e44831441882c518828c2),(1,p 0x3262d464a4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step85413 : Forces 13 101 10 [1,5,0,0,4,9,7,8,0,3,0,2] [] Required := by
  refine priced 10006 [(455,p 0x3262d464c4a0624e29261492913c618830c2),(454,p 0x19316a14948d1c318818c2),(909,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step85414 : Forces 13 101 10 [1,5,0,0,4,0,7,8,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step146703 : Forces 13 101 11 [1,5,0,0,4,0,7,8,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step146704 : Forces 13 101 11 [1,5,10,0,4,0,7,8,0,3,9,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step146705 : Forces 13 101 11 [1,5,0,10,4,0,7,8,0,3,9,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step146706 : Forces 13 101 11 [1,5,0,0,4,10,7,8,0,3,9,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step146707 : Forces 13 101 11 [1,5,0,0,4,0,7,8,10,3,9,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step85415 : Forces 13 101 10 [1,5,0,0,4,0,7,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step146703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146704⟩, step146705⟩, True.intro⟩, step146706⟩, True.intro⟩, True.intro⟩, step146707⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41169 : Forces 13 101 9 [1,5,0,0,4,0,7,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step85410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85411⟩, step85412⟩, True.intro⟩, step85413⟩, True.intro⟩, True.intro⟩, step85414⟩, True.intro⟩, step85415⟩, True.intro⟩
  decide +kernel

theorem step85416 : Forces 13 101 10 [1,5,0,0,4,0,7,0,8,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step146708 : Forces 13 101 11 [1,5,9,0,4,0,7,0,8,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step146709 : Forces 13 101 11 [1,5,9,10,4,0,7,0,8,3,0,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step146710 : Forces 13 101 11 [1,5,9,0,4,10,7,0,8,3,0,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step146711 : Forces 13 101 11 [1,5,9,0,4,0,7,10,8,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step146712 : Forces 13 101 11 [1,5,9,0,4,0,7,0,8,3,10,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step85417 : Forces 13 101 10 [1,5,9,0,4,0,7,0,8,3,0,2] [] Required := by
  refine splitGap ?_ step146708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146709⟩, True.intro⟩, step146710⟩, True.intro⟩, step146711⟩, True.intro⟩, True.intro⟩, step146712⟩, True.intro⟩
  decide +kernel

theorem step85418 : Forces 13 101 10 [1,5,0,9,4,0,7,0,8,3,0,2] [] Required := by
  refine priced 9998 [(172,p 0x3262d4316932520e44731439882c518828c2),(1207,p 0x3262d431692a520e44731439882c418820c2),(345,p 0x64c5a8318c)] ?_
  decide +kernel

theorem step146713 : Forces 13 101 11 [1,5,0,0,4,9,7,0,8,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step146714 : Forces 13 101 11 [1,5,10,0,4,9,7,0,8,3,0,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step146715 : Forces 13 101 11 [1,5,0,10,4,9,7,0,8,3,0,2] [] Required := by
  refine priced 20 [(1,p 0xc98b50c5a4c94838a418420a34618830c2),(2,p 0x3262d431692a420e24318818c2)] ?_
  decide +kernel

theorem step146716 : Forces 13 101 11 [1,5,0,0,4,9,7,10,8,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step146717 : Forces 13 101 11 [1,5,0,0,4,9,7,0,8,3,10,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step85419 : Forces 13 101 10 [1,5,0,0,4,9,7,0,8,3,0,2] [] Required := by
  refine splitGap ?_ step146713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146714⟩, step146715⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146716⟩, True.intro⟩, True.intro⟩, step146717⟩, True.intro⟩
  decide +kernel

theorem step85420 : Forces 13 101 10 [1,5,0,0,4,0,7,9,8,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step85421 : Forces 13 101 10 [1,5,0,0,4,0,7,0,8,3,9,2] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step41170 : Forces 13 101 9 [1,5,0,0,4,0,7,0,8,3,0,2] [] Required := by
  refine splitGap ?_ step85416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85417⟩, step85418⟩, True.intro⟩, step85419⟩, True.intro⟩, step85420⟩, True.intro⟩, True.intro⟩, step85421⟩, True.intro⟩
  decide +kernel

theorem step85422 : Forces 13 101 10 [1,5,0,0,4,0,7,0,0,3,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step85423 : Forces 13 101 10 [1,5,9,0,4,0,7,0,0,3,8,2] [] Required := by
  refine priced 9999 [(833,p 0xcaa420e44731468a41852082902),(2500,p 0xaa2420e3463142108),(834,p 0x4210)] ?_
  decide +kernel

theorem step85424 : Forces 13 101 10 [1,5,0,9,4,0,7,0,0,3,8,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step85425 : Forces 13 101 10 [1,5,0,0,4,9,7,0,0,3,8,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step318363 : Forces 13 101 13 [1,5,0,0,4,0,7,9,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step318364 : Forces 13 101 13 [1,5,12,0,4,0,7,9,0,3,8,2] [] Required := by
  refine priced 4 [(1,p 0x52523c63142908),(1,p 0x1494863182908)] ?_
  decide +kernel

theorem step318365 : Forces 13 101 13 [1,5,0,12,4,0,7,9,0,3,8,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step318366 : Forces 13 101 13 [1,5,0,0,4,12,7,9,0,3,8,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step318367 : Forces 13 101 13 [1,5,0,0,4,0,7,9,12,3,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step225074 : Forces 13 101 12 [1,5,0,0,4,0,7,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step318363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318364⟩, step318365⟩, True.intro⟩, step318366⟩, True.intro⟩, True.intro⟩, step318367⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146718 : Forces 13 101 11 [1,5,0,0,4,0,7,9,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step225074
  decide +kernel

theorem step85426 : Forces 13 101 10 [1,5,0,0,4,0,7,9,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step146718
  decide +kernel

theorem step85427 : Forces 13 101 10 [1,5,0,0,4,0,7,0,9,3,8,2] [] Required := by
  refine priced 10001 [(351,p 0x64a41c88e628f2c518828c2),(175,p 0x54941c78e628d2c418820c2),(351,p 0x54941c78e628d24318818c2),(702,p 0x4c941c78e628d24318818c2),(351,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step41171 : Forces 13 101 9 [1,5,0,0,4,0,7,0,0,3,8,2] [] Required := by
  refine splitGap ?_ step85422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85423⟩, step85424⟩, True.intro⟩, step85425⟩, True.intro⟩, step85426⟩, step85427⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18585 : Forces 13 101 8 [1,5,0,0,4,0,7,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step41165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41166⟩, step41167⟩, True.intro⟩, step41168⟩, True.intro⟩, step41169⟩, step41170⟩, True.intro⟩, step41171⟩, True.intro⟩
  decide +kernel

end Pure13L101
