import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42058 : Forces 13 101 9 [1,0,4,0,0,0,0,7,0,6,3,2] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f1483162882),(1,p 0x324a504d13cd1083122082),(1,p 0x99294113cd14840e1882)] ?_
  decide +kernel

theorem step42059 : Forces 13 101 9 [1,8,4,0,0,0,0,7,0,6,3,2] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step42060 : Forces 13 101 9 [1,0,4,8,0,0,0,7,0,6,3,2] [] Required := by
  refine priced 10003 [(667,p 0x1931282689e314818a3122082),(1000,p 0x1725282289a294814a3122082),(1333,p 0x79a294a)] ?_
  decide +kernel

theorem step148604 : Forces 13 101 11 [1,0,4,0,8,0,0,7,0,6,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step148605 : Forces 13 101 11 [1,10,4,0,8,0,0,7,0,6,3,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step148606 : Forces 13 101 11 [1,0,4,10,8,0,0,7,0,6,3,2] [] Required := by
  refine priced 9998 [(769,p 0xc989415448314398818c3162882),(769,p 0x2a4a5044f18c50e1882),(385,p 0x44d18c50a1082)] ?_
  decide +kernel

theorem step319125 : Forces 13 101 13 [1,0,4,0,8,10,0,7,0,6,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step319126 : Forces 13 101 13 [1,12,4,0,8,10,0,7,0,6,3,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step319127 : Forces 13 101 13 [1,0,4,12,8,10,0,7,0,6,3,2] [] Required := by
  refine priced 10000 [(1071,p 0x1931282641cc20e5162882),(358,p 0x1294911ce60e1882)] ?_
  decide +kernel

theorem step387907 : Forces 13 101 14 [1,0,4,0,8,10,12,7,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step387908 : Forces 13 101 14 [1,13,4,0,8,10,12,7,0,6,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step424734 : Forces 13 101 15 [1,0,4,13,8,10,12,7,0,6,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e2526162882),(1,p 0x324a502527122082),(1,p 0x1325280e1882)] ?_
  decide +kernel

theorem step424735 : Forces 13 101 15 [1,14,4,13,8,10,12,7,0,6,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step424736 : Forces 13 101 15 [1,0,4,13,8,10,12,7,14,6,3,2] [] Required := by
  refine collision 2 5 8 12 25 ?_
  decide +kernel

theorem step387909 : Forces 13 101 14 [1,0,4,13,8,10,12,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step424734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step424735⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424736⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387910 : Forces 13 101 14 [1,0,4,0,8,10,12,7,13,6,3,2] [] Required := by
  refine collision 5 7 8 11 22 ?_
  decide +kernel

theorem step319128 : Forces 13 101 13 [1,0,4,0,8,10,12,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step387907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387908⟩, True.intro⟩, step387909⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387910⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319129 : Forces 13 101 13 [1,0,4,0,8,10,0,7,12,6,3,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step226278 : Forces 13 101 12 [1,0,4,0,8,10,0,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step319125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step319126⟩, True.intro⟩, step319127⟩, True.intro⟩, True.intro⟩, step319128⟩, True.intro⟩, step319129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148607 : Forces 13 101 11 [1,0,4,0,8,10,0,7,0,6,3,2] [] Required := by
  refine advance 9 12 ?_ step226278
  decide +kernel

theorem step319130 : Forces 13 101 13 [1,0,4,0,8,0,10,7,0,6,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step319131 : Forces 13 101 13 [1,12,4,0,8,0,10,7,0,6,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step387911 : Forces 13 101 14 [1,0,4,12,8,0,10,7,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252726418a1cc4162882),(1,p 0x324a50252722398a18c4122082),(1,p 0x992940f18c50e1882)] ?_
  decide +kernel

theorem step387912 : Forces 13 101 14 [1,13,4,12,8,0,10,7,0,6,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step424737 : Forces 13 101 15 [1,0,4,12,8,13,10,7,0,6,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e2526162882),(1,p 0x324a502527122082),(1,p 0x1325280e1882)] ?_
  decide +kernel

theorem step424738 : Forces 13 101 15 [1,14,4,12,8,13,10,7,0,6,3,2] [] Required := by
  refine collision 1 4 5 8 30 ?_
  decide +kernel

theorem step424739 : Forces 13 101 15 [1,0,4,12,8,13,10,7,14,6,3,2] [] Required := by
  refine collision 5 7 8 11 23 ?_
  decide +kernel

theorem step387913 : Forces 13 101 14 [1,0,4,12,8,13,10,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step424737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step424738⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387914 : Forces 13 101 14 [1,0,4,12,8,0,10,7,13,6,3,2] [] Required := by
  refine collision 2 5 8 12 24 ?_
  decide +kernel

theorem step319132 : Forces 13 101 13 [1,0,4,12,8,0,10,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step387911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387912⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387913⟩, True.intro⟩, True.intro⟩, step387914⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387915 : Forces 13 101 14 [1,0,4,0,8,12,10,7,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step387916 : Forces 13 101 14 [1,13,4,0,8,12,10,7,0,6,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step387917 : Forces 13 101 14 [1,0,4,13,8,12,10,7,0,6,3,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step387918 : Forces 13 101 14 [1,0,4,0,8,12,10,7,13,6,3,2] [] Required := by
  refine collision 5 7 8 11 22 ?_
  decide +kernel

theorem step319133 : Forces 13 101 13 [1,0,4,0,8,12,10,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step387915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387916⟩, True.intro⟩, step387917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387918⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319134 : Forces 13 101 13 [1,0,4,0,8,0,10,7,12,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step226279 : Forces 13 101 12 [1,0,4,0,8,0,10,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step319130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step319131⟩, True.intro⟩, step319132⟩, True.intro⟩, step319133⟩, True.intro⟩, True.intro⟩, step319134⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148608 : Forces 13 101 11 [1,0,4,0,8,0,10,7,0,6,3,2] [] Required := by
  refine advance 9 12 ?_ step226279
  decide +kernel

theorem step148609 : Forces 13 101 11 [1,0,4,0,8,0,0,7,10,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step86962 : Forces 13 101 10 [1,0,4,0,8,0,0,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step148604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148605⟩, True.intro⟩, step148606⟩, True.intro⟩, step148607⟩, step148608⟩, True.intro⟩, step148609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42061 : Forces 13 101 9 [1,0,4,0,8,0,0,7,0,6,3,2] [] Required := by
  refine advance 9 11 ?_ step86962
  decide +kernel

theorem step148610 : Forces 13 101 11 [1,0,4,0,0,8,0,7,0,6,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step148611 : Forces 13 101 11 [1,10,4,0,0,8,0,7,0,6,3,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step148612 : Forces 13 101 11 [1,0,4,10,0,8,0,7,0,6,3,2] [] Required := by
  refine priced 40 [(3,p 0xc96941120e61e314818a3122082),(3,p 0xc94941120e61e314814a3122082),(1,p 0x25292239cc14a50e1882),(7,p 0x39ce)] ?_
  decide +kernel

theorem step319135 : Forces 13 101 13 [1,0,4,0,10,8,0,7,0,6,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step319136 : Forces 13 101 13 [1,12,4,0,10,8,0,7,0,6,3,2] [] Required := by
  refine priced 10 [(2,p 0xb9294111ce6162106),(1,p 0x1294911ce6122106),(1,p 0x4a521ce7122106)] ?_
  decide +kernel

theorem step319137 : Forces 13 101 13 [1,0,4,12,10,8,0,7,0,6,3,2] [] Required := by
  refine priced 5001 [(682,p 0x192d282241cc1ce5122082),(227,p 0x1294911ce60e1882)] ?_
  decide +kernel

theorem step387919 : Forces 13 101 14 [1,0,4,0,10,8,12,7,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step387920 : Forces 13 101 14 [1,13,4,0,10,8,12,7,0,6,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step387921 : Forces 13 101 14 [1,0,4,13,10,8,12,7,0,6,3,2] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step387922 : Forces 13 101 14 [1,0,4,0,10,8,12,7,13,6,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step319138 : Forces 13 101 13 [1,0,4,0,10,8,12,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step387919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387920⟩, True.intro⟩, step387921⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387922⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319139 : Forces 13 101 13 [1,0,4,0,10,8,0,7,12,6,3,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step226280 : Forces 13 101 12 [1,0,4,0,10,8,0,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step319135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step319136⟩, True.intro⟩, step319137⟩, True.intro⟩, True.intro⟩, step319138⟩, True.intro⟩, step319139⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148613 : Forces 13 101 11 [1,0,4,0,10,8,0,7,0,6,3,2] [] Required := by
  refine advance 9 12 ?_ step226280
  decide +kernel

theorem step319140 : Forces 13 101 13 [1,0,4,0,0,8,10,7,0,6,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f1483162882),(1,p 0x6494a04a4e3cd1083122082),(1,p 0x992940d14840e1882)] ?_
  decide +kernel

theorem step319141 : Forces 13 101 13 [1,12,4,0,0,8,10,7,0,6,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step387923 : Forces 13 101 14 [1,0,4,12,0,8,10,7,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step387924 : Forces 13 101 14 [1,13,4,12,0,8,10,7,0,6,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step387925 : Forces 13 101 14 [1,0,4,12,13,8,10,7,0,6,3,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step387926 : Forces 13 101 14 [1,0,4,12,0,8,10,7,13,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x22394814a3162882),(1,p 0xf18a4122082),(1,p 0xd14a40e1882)] ?_
  decide +kernel

theorem step319142 : Forces 13 101 13 [1,0,4,12,0,8,10,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step387923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387924⟩, True.intro⟩, True.intro⟩, step387925⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387926⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387927 : Forces 13 101 14 [1,0,4,0,12,8,10,7,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step387928 : Forces 13 101 14 [1,13,4,0,12,8,10,7,0,6,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step387929 : Forces 13 101 14 [1,0,4,13,12,8,10,7,0,6,3,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step387930 : Forces 13 101 14 [1,0,4,0,12,8,10,7,13,6,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step319143 : Forces 13 101 13 [1,0,4,0,12,8,10,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step387927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387928⟩, True.intro⟩, step387929⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387930⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319144 : Forces 13 101 13 [1,0,4,0,0,8,10,7,12,6,3,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step226281 : Forces 13 101 12 [1,0,4,0,0,8,10,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step319140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step319141⟩, True.intro⟩, step319142⟩, step319143⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319144⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148614 : Forces 13 101 11 [1,0,4,0,0,8,10,7,0,6,3,2] [] Required := by
  refine advance 9 12 ?_ step226281
  decide +kernel

theorem step148615 : Forces 13 101 11 [1,0,4,0,0,8,0,7,10,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step86963 : Forces 13 101 10 [1,0,4,0,0,8,0,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step148610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148611⟩, True.intro⟩, step148612⟩, step148613⟩, True.intro⟩, step148614⟩, True.intro⟩, step148615⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42062 : Forces 13 101 9 [1,0,4,0,0,8,0,7,0,6,3,2] [] Required := by
  refine advance 9 11 ?_ step86963
  decide +kernel

theorem step148616 : Forces 13 101 11 [1,0,4,0,0,0,8,7,0,6,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19312812939344f1483162882),(1,p 0x1925281293913cd1083122082),(1,p 0x264a503cd14840e1882)] ?_
  decide +kernel

theorem step148617 : Forces 13 101 11 [1,10,4,0,0,0,8,7,0,6,3,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step148618 : Forces 13 101 11 [1,0,4,10,0,0,8,7,0,6,3,2] [] Required := by
  refine priced 9998 [(833,p 0xc98940949c89e314814a3122082),(2500,p 0x12948d14a50a1082),(2500,p 0x1a294a)] ?_
  decide +kernel

theorem step319145 : Forces 13 101 13 [1,0,4,0,10,0,8,7,0,6,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step319146 : Forces 13 101 13 [1,12,4,0,10,0,8,7,0,6,3,2] [] Required := by
  refine priced 2 [(1,p 0x1494863182108),(1,p 0x63182108)] ?_
  decide +kernel

theorem step387931 : Forces 13 101 14 [1,0,4,12,10,0,8,7,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252726418a1cc4162882),(1,p 0x324a50252722398a18c4122082),(1,p 0x992940f18c50e1882)] ?_
  decide +kernel

theorem step387932 : Forces 13 101 14 [1,13,4,12,10,0,8,7,0,6,3,2] [] Required := by
  refine priced 4 [(1,p 0x1525281e318a),(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step424740 : Forces 13 101 15 [1,0,4,12,10,13,8,7,0,6,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e2526162882),(1,p 0x324a502527122082),(1,p 0x1325280e1882)] ?_
  decide +kernel

theorem step424741 : Forces 13 101 15 [1,14,4,12,10,13,8,7,0,6,3,2] [] Required := by
  refine collision 0 2 6 8 15 ?_
  decide +kernel

theorem step424742 : Forces 13 101 15 [1,0,4,12,10,13,8,7,14,6,3,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step387933 : Forces 13 101 14 [1,0,4,12,10,13,8,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step424740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step424741⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424742⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387934 : Forces 13 101 14 [1,0,4,12,10,0,8,7,13,6,3,2] [] Required := by
  refine collision 3 5 8 11 22 ?_
  decide +kernel

theorem step319147 : Forces 13 101 13 [1,0,4,12,10,0,8,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step387931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387932⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387933⟩, True.intro⟩, True.intro⟩, step387934⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387935 : Forces 13 101 14 [1,0,4,0,10,12,8,7,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step387936 : Forces 13 101 14 [1,13,4,0,10,12,8,7,0,6,3,2] [] Required := by
  refine priced 2 [(1,p 0x2929122106)] ?_
  decide +kernel

theorem step387937 : Forces 13 101 14 [1,0,4,13,10,12,8,7,0,6,3,2] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step387938 : Forces 13 101 14 [1,0,4,0,10,12,8,7,13,6,3,2] [] Required := by
  refine collision 4 6 8 11 22 ?_
  decide +kernel

theorem step319148 : Forces 13 101 13 [1,0,4,0,10,12,8,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step387935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387936⟩, True.intro⟩, step387937⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387938⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319149 : Forces 13 101 13 [1,0,4,0,10,0,8,7,12,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step226282 : Forces 13 101 12 [1,0,4,0,10,0,8,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step319145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step319146⟩, True.intro⟩, step319147⟩, True.intro⟩, step319148⟩, True.intro⟩, True.intro⟩, step319149⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148619 : Forces 13 101 11 [1,0,4,0,10,0,8,7,0,6,3,2] [] Required := by
  refine advance 9 12 ?_ step226282
  decide +kernel

theorem step319150 : Forces 13 101 13 [1,0,4,0,0,10,8,7,0,6,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f1483162882),(1,p 0x6494a04a4e3cd1083122082),(1,p 0x992940d14840e1882)] ?_
  decide +kernel

theorem step319151 : Forces 13 101 13 [1,12,4,0,0,10,8,7,0,6,3,2] [] Required := by
  refine priced 2 [(1,p 0xa4a46922106)] ?_
  decide +kernel

theorem step387939 : Forces 13 101 14 [1,0,4,12,0,10,8,7,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step387940 : Forces 13 101 14 [1,13,4,12,0,10,8,7,0,6,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step387941 : Forces 13 101 14 [1,0,4,12,13,10,8,7,0,6,3,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step387942 : Forces 13 101 14 [1,0,4,12,0,10,8,7,13,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x22394814a3162882),(1,p 0xf18a4122082),(1,p 0xd14a40e1882)] ?_
  decide +kernel

theorem step319152 : Forces 13 101 13 [1,0,4,12,0,10,8,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step387939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387940⟩, True.intro⟩, True.intro⟩, step387941⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387942⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387943 : Forces 13 101 14 [1,0,4,0,12,10,8,7,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step387944 : Forces 13 101 14 [1,13,4,0,12,10,8,7,0,6,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step387945 : Forces 13 101 14 [1,0,4,13,12,10,8,7,0,6,3,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step387946 : Forces 13 101 14 [1,0,4,0,12,10,8,7,13,6,3,2] [] Required := by
  refine collision 4 6 8 11 22 ?_
  decide +kernel

theorem step319153 : Forces 13 101 13 [1,0,4,0,12,10,8,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step387943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387944⟩, True.intro⟩, step387945⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387946⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319154 : Forces 13 101 13 [1,0,4,0,0,10,8,7,12,6,3,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step226283 : Forces 13 101 12 [1,0,4,0,0,10,8,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step319150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step319151⟩, True.intro⟩, step319152⟩, step319153⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319154⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148620 : Forces 13 101 11 [1,0,4,0,0,10,8,7,0,6,3,2] [] Required := by
  refine advance 9 12 ?_ step226283
  decide +kernel

theorem step148621 : Forces 13 101 11 [1,0,4,0,0,0,8,7,10,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x1344f1483162882),(1,p 0x113cd1083122082),(1,p 0x3cd14840e1882)] ?_
  decide +kernel

theorem step86964 : Forces 13 101 10 [1,0,4,0,0,0,8,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step148616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148617⟩, True.intro⟩, step148618⟩, step148619⟩, step148620⟩, True.intro⟩, True.intro⟩, step148621⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42063 : Forces 13 101 9 [1,0,4,0,0,0,8,7,0,6,3,2] [] Required := by
  refine advance 9 11 ?_ step86964
  decide +kernel

theorem step42064 : Forces 13 101 9 [1,0,4,0,0,0,0,7,8,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x4d344f1483162882),(1,p 0x4d13cd1083122082),(1,p 0x113cd14840e1882)] ?_
  decide +kernel

theorem step19071 : Forces 13 101 8 [1,0,4,0,0,0,0,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step42058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42059⟩, True.intro⟩, step42060⟩, step42061⟩, step42062⟩, step42063⟩, True.intro⟩, step42064⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19072 : Forces 13 101 8 [1,0,4,0,0,0,0,0,7,6,3,2] [] Required := by
  refine priced 10000 [(48,p 0x195d54d120831a3082),(104,p 0x195d54cf1c831a3082),(48,p 0x195d544f1c831a3082),(19,p 0x195d144f1c83162882),(200,p 0x195d144d1883162882),(200,p 0x1955144d1883162882),(19,p 0x1755144d1883162882),(19,p 0x174513cd1483162882),(57,p 0x174513cb1483122082),(38,p 0x154513cb1483122082),(19,p 0x1545134b1483122082),(915,p 0x1144f34910830e1882)] ?_
  decide +kernel

theorem step8759 : Forces 13 101 7 [1,0,0,4,0,0,0,0,0,0,3,2] [6] Required := by
  refine priced 18 [(1,p 0x196594d34472905962882),(1,p 0x196534d13c62904922082),(1,p 0x194d344f34529038e1882)] ?_
  decide +kernel

theorem step42065 : Forces 13 101 9 [1,6,0,4,0,0,0,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2ca69a239482c518828c2),(1,p 0xcb29a689e314824418820c2),(1,p 0xca69a279a29481c318818c2)] ?_
  decide +kernel

theorem step42066 : Forces 13 101 9 [1,6,8,4,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0xca69a279a2948)] ?_
  decide +kernel

end Pure13L101
