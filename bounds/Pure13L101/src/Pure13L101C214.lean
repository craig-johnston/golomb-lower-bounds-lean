import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4421 : Forces 13 101 7 [1,0,2,0,0,0,0,5,0,0,3,4] [6] Required := by
  refine priced 18 [(1,p 0xcb262504d344f1483162882),(1,p 0xcb24a504d13cd1083122082),(1,p 0x3299294113cd14840e1882)] ?_
  decide +kernel

theorem step4422 : Forces 13 101 7 [1,6,2,0,0,0,0,5,0,0,3,4] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step4423 : Forces 13 101 7 [1,0,2,6,0,0,0,5,0,0,3,4] [] Required := by
  refine priced 10004 [(198,p 0x659312832ba2414820a31a3082),(39,p 0x65931282e99e39481ca3162882),(237,p 0x6592d282a89e314818a3162882),(40,p 0x6592d282689e314818a3122082),(277,p 0x65925282689e314814a3122082),(39,p 0x65925282689a314814a3122082),(296,p 0x65525282289a294814a3122082),(317,p 0x32a92941144d14a4122082)] ?_
  decide +kernel

theorem step24804 : Forces 13 101 9 [1,0,2,0,6,0,0,5,0,0,3,4] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step24805 : Forces 13 101 9 [1,8,2,0,6,0,0,5,0,0,3,4] [] Required := by
  refine priced 20 [(2,p 0x32c98941344831468c41852082902),(1,p 0x17252922318c),(1,p 0x252922318c),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step24806 : Forces 13 101 9 [1,0,2,8,6,0,0,5,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a09a6418a1cc4162882),(1,p 0x196494a09a2398a18c4122082),(1,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step24807 : Forces 13 101 9 [1,0,2,0,6,8,0,5,0,0,3,4] [] Required := by
  refine priced 10000 [(833,p 0x32c98941324e610728d1883162882),(417,p 0x32992941120e60e728b10830e1882),(417,p 0x65325282239cc10840e1882)] ?_
  decide +kernel

theorem step55184 : Forces 13 101 10 [1,0,2,0,6,0,8,5,0,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step405778 : Forces 13 101 15 [1,9,2,0,6,0,8,5,0,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step405779 : Forces 13 101 15 [1,9,2,14,6,0,8,5,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step405780 : Forces 13 101 15 [1,9,2,0,6,14,8,5,0,0,3,4] [] Required := by
  refine priced 3 [(1,p 0x6532528162106)] ?_
  decide +kernel

theorem step432856 : Forces 13 101 16 [1,9,2,0,6,0,8,5,14,0,3,4] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step432857 : Forces 13 101 16 [1,9,2,15,6,0,8,5,14,0,3,4] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step444684 : Forces 13 101 17 [1,9,2,0,6,15,8,5,14,0,3,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444685 : Forces 13 101 17 [1,9,2,16,6,15,8,5,14,0,3,4] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step444686 : Forces 13 101 17 [1,9,2,0,6,15,8,5,14,16,3,4] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step432858 : Forces 13 101 16 [1,9,2,0,6,15,8,5,14,0,3,4] [] Required := by
  refine splitGap ?_ step444684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444685⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432859 : Forces 13 101 16 [1,9,2,0,6,0,8,5,14,15,3,4] [] Required := by
  refine priced 2 [(1,p 0x18c6122106)] ?_
  decide +kernel

theorem step405781 : Forces 13 101 15 [1,9,2,0,6,0,8,5,14,0,3,4] [] Required := by
  refine splitGap ?_ step432856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432857⟩, True.intro⟩, step432858⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405782 : Forces 13 101 15 [1,9,2,0,6,0,8,5,0,14,3,4] [] Required := by
  refine priced 1 [(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step352912 : Forces 13 101 14 [1,9,2,0,6,0,8,5,0,0,3,4] [] Required := by
  refine splitGap ?_ step405778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step405779⟩, True.intro⟩, step405780⟩, True.intro⟩, True.intro⟩, step405781⟩, step405782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261919 : Forces 13 101 13 [1,9,2,0,6,0,8,5,0,0,3,4] [] Required := by
  refine advance 6 8 ?_ step352912
  decide +kernel

theorem step173651 : Forces 13 101 12 [1,9,2,0,6,0,8,5,0,0,3,4] [] Required := by
  refine advance 0 3 ?_ step261919
  decide +kernel

theorem step107098 : Forces 13 101 11 [1,9,2,0,6,0,8,5,0,0,3,4] [] Required := by
  refine advance 1 3 ?_ step173651
  decide +kernel

theorem step55185 : Forces 13 101 10 [1,9,2,0,6,0,8,5,0,0,3,4] [] Required := by
  refine advance 0 2 ?_ step107098
  decide +kernel

theorem step55186 : Forces 13 101 10 [1,0,2,9,6,0,8,5,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step55187 : Forces 13 101 10 [1,0,2,0,6,9,8,5,0,0,3,4] [] Required := by
  refine priced 20 [(1,p 0x1964c4a05a4e252612928f1c83162882),(1,p 0x653252812938b14830e1882),(2,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step55188 : Forces 13 101 10 [1,0,2,0,6,0,8,5,9,0,3,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992628f1c83162882)] ?_
  decide +kernel

theorem step55189 : Forces 13 101 10 [1,0,2,0,6,0,8,5,0,9,3,4] [] Required := by
  refine priced 16 [(1,p 0xc98940b49c890628d1883162882),(1,p 0x5c94a088e628b14830e1882),(1,p 0x94a478c628910830e1882)] ?_
  decide +kernel

theorem step24808 : Forces 13 101 9 [1,0,2,0,6,0,8,5,0,0,3,4] [] Required := by
  refine splitGap ?_ step55184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55185⟩, True.intro⟩, step55186⟩, True.intro⟩, step55187⟩, True.intro⟩, True.intro⟩, step55188⟩, step55189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24809 : Forces 13 101 9 [1,0,2,0,6,0,0,5,8,0,3,4] [] Required := by
  refine priced 20 [(2,p 0x32629231482a990628d1883162882),(1,p 0x44d18c50e1882)] ?_
  decide +kernel

theorem step24810 : Forces 13 101 9 [1,0,2,0,6,0,0,5,0,8,3,4] [] Required := by
  refine priced 10000 [(278,p 0x1931282a990628d1883162882),(555,p 0x1931282a890628d1883162882),(278,p 0x1525282288e628b14830e1882),(556,p 0x94a489e318a10840e1882)] ?_
  decide +kernel

theorem step11116 : Forces 13 101 8 [1,0,2,0,6,0,0,5,0,0,3,4] [] Required := by
  refine splitGap ?_ step24804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step24805⟩, True.intro⟩, step24806⟩, True.intro⟩, step24807⟩, step24808⟩, True.intro⟩, step24809⟩, step24810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4424 : Forces 13 101 7 [1,0,2,0,6,0,0,5,0,0,3,4] [] Required := by
  refine advance 10 12 ?_ step11116
  decide +kernel

theorem step4425 : Forces 13 101 7 [1,0,2,0,0,6,0,5,0,0,3,4] [] Required := by
  refine priced 10000 [(833,p 0x65931282649cc44d1883162882),(834,p 0x65325282241cc34910830e1882)] ?_
  decide +kernel

theorem step24811 : Forces 13 101 9 [1,0,2,0,0,0,6,5,0,0,3,4] [8] Required := by
  refine priced 18 [(1,p 0x659312812939344f1483162882),(1,p 0x65925281293913cd1083122082),(1,p 0xca64a503cd14840e1882)] ?_
  decide +kernel

theorem step24812 : Forces 13 101 9 [1,8,2,0,0,0,6,5,0,0,3,4] [] Required := by
  refine collision 0 3 6 8 11 ?_
  decide +kernel

theorem step24813 : Forces 13 101 9 [1,0,2,8,0,0,6,5,0,0,3,4] [] Required := by
  refine priced 10002 [(312,p 0x32c98940c49caa2414820a3162882),(782,p 0x32b92940949c89e294814a3122082),(156,p 0x32b92940949c89a294814a3122082),(156,p 0x195494a089a294814a3122082),(157,p 0x195494a0896294814a3122082)] ?_
  decide +kernel

theorem step55190 : Forces 13 101 10 [1,0,2,0,8,0,6,5,0,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step55191 : Forces 13 101 10 [1,9,2,0,8,0,6,5,0,0,3,4] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step55192 : Forces 13 101 10 [1,0,2,9,8,0,6,5,0,0,3,4] [] Required := by
  refine collision 2 4 6 8 11 ?_
  decide +kernel

theorem step55193 : Forces 13 101 10 [1,0,2,0,8,9,6,5,0,0,3,4] [] Required := by
  refine priced 20 [(1,p 0x1964c4a05a4e252612928f1c83162882),(1,p 0x653252812938b14830e1882),(2,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step55194 : Forces 13 101 10 [1,0,2,0,8,0,6,5,9,0,3,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992628f1c83162882)] ?_
  decide +kernel

theorem step55195 : Forces 13 101 10 [1,0,2,0,8,0,6,5,0,9,3,4] [] Required := by
  refine priced 16 [(1,p 0xc98940b49c890628d1883162882),(1,p 0x5c94a088e628b14830e1882),(1,p 0x94a478c628910830e1882)] ?_
  decide +kernel

theorem step24814 : Forces 13 101 9 [1,0,2,0,8,0,6,5,0,0,3,4] [] Required := by
  refine splitGap ?_ step55190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55191⟩, True.intro⟩, step55192⟩, True.intro⟩, step55193⟩, True.intro⟩, True.intro⟩, step55194⟩, step55195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24815 : Forces 13 101 9 [1,0,2,0,0,8,6,5,0,0,3,4] [] Required := by
  refine priced 9999 [(476,p 0x32c98940c49c624c4d120831a3082),(953,p 0xca64a5034910830e1882)] ?_
  decide +kernel

theorem step24816 : Forces 13 101 9 [1,0,2,0,0,0,6,5,8,0,3,4] [] Required := by
  refine priced 10000 [(263,p 0x326292314818a3954cf1883162882),(526,p 0x326292314816a39344d1883162882),(395,p 0x16a51134910830e1882),(527,p 0xd2c910830e1882)] ?_
  decide +kernel

theorem step24817 : Forces 13 101 9 [1,0,2,0,0,0,6,5,0,8,3,4] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step11117 : Forces 13 101 8 [1,0,2,0,0,0,6,5,0,0,3,4] [] Required := by
  refine splitGap ?_ step24811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step24812⟩, True.intro⟩, step24813⟩, step24814⟩, step24815⟩, True.intro⟩, True.intro⟩, step24816⟩, step24817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4426 : Forces 13 101 7 [1,0,2,0,0,0,6,5,0,0,3,4] [] Required := by
  refine advance 10 12 ?_ step11117
  decide +kernel

theorem step4427 : Forces 13 101 7 [1,0,2,0,0,0,0,5,6,0,3,4] [] Required := by
  refine priced 10004 [(125,p 0x64c52462905534cd1883162882),(722,p 0x64c52462904d344d1883162882),(125,p 0x64c52462904d344b1483122082),(7,p 0x64c52462904d34491083122082),(103,p 0x64c52462904d13491083122082),(8,p 0x64c5245a904d13491083122082),(77,p 0x52944d12c91083122082),(326,p 0x44f14a50e1882)] ?_
  decide +kernel

theorem step4428 : Forces 13 101 7 [1,0,2,0,0,0,0,5,0,6,3,4] [] Required := by
  refine priced 10000 [(1000,p 0x3262504d144d1883122082),(333,p 0x2a4a5045134910830e1882),(667,p 0x44d2c910830e1882),(333,p 0x739c294a)] ?_
  decide +kernel

theorem step1554 : Forces 13 101 6 [1,0,2,0,0,0,0,5,0,0,3,4] [] Required := by
  refine splitGap ?_ step4421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4422⟩, True.intro⟩, step4423⟩, step4424⟩, step4425⟩, step4426⟩, True.intro⟩, step4427⟩, step4428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4429 : Forces 13 101 7 [1,0,2,0,0,0,0,0,5,0,3,4] [6] Required := by
  refine priced 18 [(1,p 0xc98a4994d344f1483162882),(1,p 0xc98a4934d13cd1083122082),(1,p 0x62944d13cd14840e1882)] ?_
  decide +kernel

theorem step4430 : Forces 13 101 7 [1,6,2,0,0,0,0,0,5,0,3,4] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step4431 : Forces 13 101 7 [1,0,2,6,0,0,0,0,5,0,3,4] [] Required := by
  refine priced 10004 [(198,p 0x64c524cb2ba2414820a31a3082),(39,p 0x64c524cae99e39481ca3162882),(237,p 0x64c524baa89e314818a3162882),(40,p 0x64c524ba689e314818a3122082),(277,p 0x64c5249a689e314814a3122082),(39,p 0x64c5249a689a314814a3122082),(296,p 0x64a5249a289a294814a3122082),(317,p 0x3252924d144d14a4122082)] ?_
  decide +kernel

theorem step24818 : Forces 13 101 9 [1,0,2,0,6,0,0,0,5,0,3,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step24819 : Forces 13 101 9 [1,8,2,0,6,0,0,0,5,0,3,4] [] Required := by
  refine priced 9 [(1,p 0x32629265344731468a41852082902),(1,p 0x89e318c),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step24820 : Forces 13 101 9 [1,0,2,8,6,0,0,0,5,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x193149329a6418a1cc4162882),(1,p 0x193149269a2398a18c4122082),(1,p 0x18a51344f18c50e1882)] ?_
  decide +kernel

theorem step55196 : Forces 13 101 10 [1,0,2,0,6,8,0,0,5,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step55197 : Forces 13 101 10 [1,9,2,0,6,8,0,0,5,0,3,4] [] Required := by
  refine priced 10 [(1,p 0x1931492e990730739468c41852082902),(1,p 0x2d4a2239ce),(2,p 0x2239ce),(1,p 0x39ce)] ?_
  decide +kernel

theorem step55198 : Forces 13 101 10 [1,0,2,9,6,8,0,0,5,0,3,4] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step107099 : Forces 13 101 11 [1,0,2,0,6,8,9,0,5,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step432860 : Forces 13 101 16 [1,10,2,0,6,8,9,0,5,0,3,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step432861 : Forces 13 101 16 [1,10,2,15,6,8,9,0,5,0,3,4] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step444687 : Forces 13 101 17 [1,10,2,0,6,8,9,15,5,0,3,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444688 : Forces 13 101 17 [1,10,2,16,6,8,9,15,5,0,3,4] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step444689 : Forces 13 101 17 [1,10,2,0,6,8,9,15,5,16,3,4] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step432862 : Forces 13 101 16 [1,10,2,0,6,8,9,15,5,0,3,4] [] Required := by
  refine splitGap ?_ step444687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444688⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432863 : Forces 13 101 16 [1,10,2,0,6,8,9,0,5,15,3,4] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step405783 : Forces 13 101 15 [1,10,2,0,6,8,9,0,5,0,3,4] [] Required := by
  refine splitGap ?_ step432860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432861⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432862⟩, True.intro⟩, step432863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352913 : Forces 13 101 14 [1,10,2,0,6,8,9,0,5,0,3,4] [] Required := by
  refine advance 4 6 ?_ step405783
  decide +kernel

theorem step261920 : Forces 13 101 13 [1,10,2,0,6,8,9,0,5,0,3,4] [] Required := by
  refine advance 0 3 ?_ step352913
  decide +kernel

theorem step173652 : Forces 13 101 12 [1,10,2,0,6,8,9,0,5,0,3,4] [] Required := by
  refine advance 1 3 ?_ step261920
  decide +kernel

theorem step107100 : Forces 13 101 11 [1,10,2,0,6,8,9,0,5,0,3,4] [] Required := by
  refine advance 0 2 ?_ step173652
  decide +kernel

theorem step107101 : Forces 13 101 11 [1,0,2,10,6,8,9,0,5,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step107102 : Forces 13 101 11 [1,0,2,0,6,8,9,10,5,0,3,4] [] Required := by
  refine priced 10002 [(247,p 0x326292314818a38f18831a3082),(123,p 0x19314918a40f18831a3082),(247,p 0x19314918a40f1883162882),(618,p 0xc98a48b14830e1882)] ?_
  decide +kernel

theorem step107103 : Forces 13 101 11 [1,0,2,0,6,8,9,0,5,10,3,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step55199 : Forces 13 101 10 [1,0,2,0,6,8,9,0,5,0,3,4] [] Required := by
  refine splitGap ?_ step107099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107100⟩, True.intro⟩, step107101⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107102⟩, True.intro⟩, step107103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55200 : Forces 13 101 10 [1,0,2,0,6,8,0,9,5,0,3,4] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step55201 : Forces 13 101 10 [1,0,2,0,6,8,0,0,5,9,3,4] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step24821 : Forces 13 101 9 [1,0,2,0,6,8,0,0,5,0,3,4] [] Required := by
  refine splitGap ?_ step55196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55197⟩, True.intro⟩, step55198⟩, True.intro⟩, True.intro⟩, step55199⟩, step55200⟩, True.intro⟩, step55201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55202 : Forces 13 101 10 [1,0,2,0,6,0,8,0,5,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step55203 : Forces 13 101 10 [1,9,2,0,6,0,8,0,5,0,3,4] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e44731458a41842082102),(1666,p 0x8420318c)] ?_
  decide +kernel

theorem step55204 : Forces 13 101 10 [1,0,2,9,6,0,8,0,5,0,3,4] [] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step107104 : Forces 13 101 11 [1,0,2,0,6,9,8,0,5,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step405784 : Forces 13 101 15 [1,10,2,0,6,9,8,0,5,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step405785 : Forces 13 101 15 [1,10,2,14,6,9,8,0,5,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step444690 : Forces 13 101 17 [1,10,2,0,6,9,8,14,5,0,3,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444691 : Forces 13 101 17 [1,10,2,16,6,9,8,14,5,0,3,4] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step444692 : Forces 13 101 17 [1,10,2,0,6,9,8,14,5,16,3,4] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step432864 : Forces 13 101 16 [1,10,2,0,6,9,8,14,5,0,3,4] [] Required := by
  refine splitGap ?_ step444690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405786 : Forces 13 101 15 [1,10,2,0,6,9,8,14,5,0,3,4] [] Required := by
  refine advance 4 6 ?_ step432864
  decide +kernel

theorem step405787 : Forces 13 101 15 [1,10,2,0,6,9,8,0,5,14,3,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step352914 : Forces 13 101 14 [1,10,2,0,6,9,8,0,5,0,3,4] [] Required := by
  refine splitGap ?_ step405784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step405785⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405786⟩, True.intro⟩, step405787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261921 : Forces 13 101 13 [1,10,2,0,6,9,8,0,5,0,3,4] [] Required := by
  refine advance 0 3 ?_ step352914
  decide +kernel

theorem step173653 : Forces 13 101 12 [1,10,2,0,6,9,8,0,5,0,3,4] [] Required := by
  refine advance 1 3 ?_ step261921
  decide +kernel

theorem step107105 : Forces 13 101 11 [1,10,2,0,6,9,8,0,5,0,3,4] [] Required := by
  refine advance 0 2 ?_ step173653
  decide +kernel

theorem step107106 : Forces 13 101 11 [1,0,2,10,6,9,8,0,5,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step107107 : Forces 13 101 11 [1,0,2,0,6,9,8,10,5,0,3,4] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step107108 : Forces 13 101 11 [1,0,2,0,6,9,8,0,5,10,3,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step55205 : Forces 13 101 10 [1,0,2,0,6,9,8,0,5,0,3,4] [] Required := by
  refine splitGap ?_ step107104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107105⟩, True.intro⟩, step107106⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107107⟩, True.intro⟩, step107108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55206 : Forces 13 101 10 [1,0,2,0,6,0,8,9,5,0,3,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992628f1c83162882)] ?_
  decide +kernel

theorem step55207 : Forces 13 101 10 [1,0,2,0,6,0,8,0,5,9,3,4] [] Required := by
  refine priced 10000 [(48,p 0x64b41ca92629120831a3082),(104,p 0x64b41ca92628f1c831a3082),(48,p 0x64b41ca90628f1c831a3082),(19,p 0x64b41c890628f1c83162882),(200,p 0x64b41c890628d1883162882),(200,p 0x64a41c890628d1883162882),(19,p 0x5ca41c890628d1883162882),(19,p 0x5c841c88e628d1483162882),(57,p 0x5c841c88e628b1483122082),(38,p 0x54841c88e628b1483122082),(19,p 0x54841c88c628b1483122082),(915,p 0x44841c78c628910830e1882)] ?_
  decide +kernel

theorem step24822 : Forces 13 101 9 [1,0,2,0,6,0,8,0,5,0,3,4] [] Required := by
  refine splitGap ?_ step55202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55203⟩, True.intro⟩, step55204⟩, True.intro⟩, step55205⟩, True.intro⟩, step55206⟩, True.intro⟩, step55207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24823 : Forces 13 101 9 [1,0,2,0,6,0,0,8,5,0,3,4] [] Required := by
  refine priced 20 [(2,p 0x32629231482a990628d1883162882),(1,p 0x44d18c50e1882)] ?_
  decide +kernel

theorem step24824 : Forces 13 101 9 [1,0,2,0,6,0,0,0,5,8,3,4] [] Required := by
  refine priced 10000 [(48,p 0xcaea92629120831a3082),(104,p 0xcaea92628f1c831a3082),(48,p 0xcaea90628f1c831a3082),(19,p 0xcae890628f1c83162882),(200,p 0xcae890628d1883162882),(200,p 0xcaa890628d1883162882),(19,p 0xbaa890628d1883162882),(19,p 0xba288e628d1483162882),(57,p 0xba288e628b1483122082),(38,p 0xaa288e628b1483122082),(19,p 0xaa288c628b1483122082),(915,p 0x8a278c628910830e1882)] ?_
  decide +kernel

theorem step11118 : Forces 13 101 8 [1,0,2,0,6,0,0,0,5,0,3,4] [] Required := by
  refine splitGap ?_ step24818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step24819⟩, True.intro⟩, step24820⟩, True.intro⟩, step24821⟩, step24822⟩, step24823⟩, True.intro⟩, step24824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4432 : Forces 13 101 7 [1,0,2,0,6,0,0,0,5,0,3,4] [] Required := by
  refine advance 10 12 ?_ step11118
  decide +kernel

theorem step24825 : Forces 13 101 9 [1,0,2,0,0,6,0,0,5,0,3,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step24826 : Forces 13 101 9 [1,8,2,0,0,6,0,0,5,0,3,4] [] Required := by
  refine priced 2 [(1,p 0x16a5133c73986922106)] ?_
  decide +kernel

theorem step24827 : Forces 13 101 9 [1,0,2,8,0,6,0,0,5,0,3,4] [] Required := by
  refine priced 10002 [(1333,p 0x32629255324e61e314818a3122082),(334,p 0xb52899e39cc18a5122082)] ?_
  decide +kernel

theorem step55208 : Forces 13 101 10 [1,0,2,0,8,6,0,0,5,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step55209 : Forces 13 101 10 [1,9,2,0,8,6,0,0,5,0,3,4] [] Required := by
  refine priced 10001 [(882,p 0x1931492e992730739468c41852082902),(589,p 0x325a924cf1ce6122106),(1764,p 0x2239ce),(883,p 0x39ce)] ?_
  decide +kernel

theorem step55210 : Forces 13 101 10 [1,0,2,9,8,6,0,0,5,0,3,4] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step107109 : Forces 13 101 11 [1,0,2,0,8,6,9,0,5,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step444693 : Forces 13 101 17 [1,10,2,0,8,6,9,0,5,0,3,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step444694 : Forces 13 101 17 [1,10,2,16,8,6,9,0,5,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step449308 : Forces 13 101 18 [1,10,2,0,8,6,9,16,5,0,3,4] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449309 : Forces 13 101 18 [1,10,2,17,8,6,9,16,5,0,3,4] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step449310 : Forces 13 101 18 [1,10,2,0,8,6,9,16,5,17,3,4] [] Required := by
  refine collision 6 8 8 11 25 ?_
  decide +kernel

theorem step444695 : Forces 13 101 17 [1,10,2,0,8,6,9,16,5,0,3,4] [] Required := by
  refine splitGap ?_ step449308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449309⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step444696 : Forces 13 101 17 [1,10,2,0,8,6,9,0,5,16,3,4] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step432865 : Forces 13 101 16 [1,10,2,0,8,6,9,0,5,0,3,4] [] Required := by
  refine splitGap ?_ step444693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444694⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444695⟩, True.intro⟩, step444696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405788 : Forces 13 101 15 [1,10,2,0,8,6,9,0,5,0,3,4] [] Required := by
  refine advance 5 7 ?_ step432865
  decide +kernel

theorem step352915 : Forces 13 101 14 [1,10,2,0,8,6,9,0,5,0,3,4] [] Required := by
  refine advance 4 6 ?_ step405788
  decide +kernel

theorem step261922 : Forces 13 101 13 [1,10,2,0,8,6,9,0,5,0,3,4] [] Required := by
  refine advance 0 3 ?_ step352915
  decide +kernel

theorem step173654 : Forces 13 101 12 [1,10,2,0,8,6,9,0,5,0,3,4] [] Required := by
  refine advance 1 3 ?_ step261922
  decide +kernel

theorem step107110 : Forces 13 101 11 [1,10,2,0,8,6,9,0,5,0,3,4] [] Required := by
  refine advance 0 2 ?_ step173654
  decide +kernel

theorem step107111 : Forces 13 101 11 [1,0,2,10,8,6,9,0,5,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step107112 : Forces 13 101 11 [1,0,2,0,8,6,9,10,5,0,3,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step107113 : Forces 13 101 11 [1,0,2,0,8,6,9,0,5,10,3,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step55211 : Forces 13 101 10 [1,0,2,0,8,6,9,0,5,0,3,4] [] Required := by
  refine splitGap ?_ step107109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107110⟩, True.intro⟩, step107111⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107112⟩, True.intro⟩, step107113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55212 : Forces 13 101 10 [1,0,2,0,8,6,0,9,5,0,3,4] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step55213 : Forces 13 101 10 [1,0,2,0,8,6,0,0,5,9,3,4] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step24828 : Forces 13 101 9 [1,0,2,0,8,6,0,0,5,0,3,4] [] Required := by
  refine splitGap ?_ step55208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55209⟩, True.intro⟩, step55210⟩, True.intro⟩, True.intro⟩, step55211⟩, step55212⟩, True.intro⟩, step55213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55214 : Forces 13 101 10 [1,0,2,0,0,6,8,0,5,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step55215 : Forces 13 101 10 [1,9,2,0,0,6,8,0,5,0,3,4] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e25061e58a41842082102),(1666,p 0x294a)] ?_
  decide +kernel

theorem step55216 : Forces 13 101 10 [1,0,2,9,0,6,8,0,5,0,3,4] [] Required := by
  refine priced 10002 [(111,p 0x19314932620e2d0626494824a31e3882),(222,p 0x193149264a0e25061e314818a3122082),(1000,p 0xc98a493250710830f18a4122082),(223,p 0xc96a493250710830f18a4122082)] ?_
  decide +kernel

theorem step107114 : Forces 13 101 11 [1,0,2,0,9,6,8,0,5,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step444697 : Forces 13 101 17 [1,10,2,0,9,6,8,0,5,0,3,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step444698 : Forces 13 101 17 [1,10,2,16,9,6,8,0,5,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step449311 : Forces 13 101 18 [1,10,2,0,9,6,8,16,5,0,3,4] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449312 : Forces 13 101 18 [1,10,2,17,9,6,8,16,5,0,3,4] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step449313 : Forces 13 101 18 [1,10,2,0,9,6,8,16,5,17,3,4] [] Required := by
  refine collision 6 8 9 12 24 ?_
  decide +kernel

theorem step444699 : Forces 13 101 17 [1,10,2,0,9,6,8,16,5,0,3,4] [] Required := by
  refine splitGap ?_ step449311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449312⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step444700 : Forces 13 101 17 [1,10,2,0,9,6,8,0,5,16,3,4] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step432866 : Forces 13 101 16 [1,10,2,0,9,6,8,0,5,0,3,4] [] Required := by
  refine splitGap ?_ step444697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444698⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444699⟩, True.intro⟩, step444700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405789 : Forces 13 101 15 [1,10,2,0,9,6,8,0,5,0,3,4] [] Required := by
  refine advance 4 6 ?_ step432866
  decide +kernel

theorem step352916 : Forces 13 101 14 [1,10,2,0,9,6,8,0,5,0,3,4] [] Required := by
  refine advance 5 7 ?_ step405789
  decide +kernel

theorem step261923 : Forces 13 101 13 [1,10,2,0,9,6,8,0,5,0,3,4] [] Required := by
  refine advance 0 3 ?_ step352916
  decide +kernel

theorem step173655 : Forces 13 101 12 [1,10,2,0,9,6,8,0,5,0,3,4] [] Required := by
  refine advance 1 3 ?_ step261923
  decide +kernel

theorem step107115 : Forces 13 101 11 [1,10,2,0,9,6,8,0,5,0,3,4] [] Required := by
  refine advance 0 2 ?_ step173655
  decide +kernel

theorem step107116 : Forces 13 101 11 [1,0,2,10,9,6,8,0,5,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step107117 : Forces 13 101 11 [1,0,2,0,9,6,8,10,5,0,3,4] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step107118 : Forces 13 101 11 [1,0,2,0,9,6,8,0,5,10,3,4] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step55217 : Forces 13 101 10 [1,0,2,0,9,6,8,0,5,0,3,4] [] Required := by
  refine splitGap ?_ step107114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107115⟩, True.intro⟩, step107116⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107117⟩, True.intro⟩, step107118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55218 : Forces 13 101 10 [1,0,2,0,0,6,8,9,5,0,3,4] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step55219 : Forces 13 101 10 [1,0,2,0,0,6,8,0,5,9,3,4] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step24829 : Forces 13 101 9 [1,0,2,0,0,6,8,0,5,0,3,4] [] Required := by
  refine splitGap ?_ step55214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55215⟩, True.intro⟩, step55216⟩, step55217⟩, True.intro⟩, True.intro⟩, step55218⟩, True.intro⟩, step55219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24830 : Forces 13 101 9 [1,0,2,0,0,6,0,8,5,0,3,4] [] Required := by
  refine priced 16 [(1,p 0x32629231482649cc44d1883122082),(1,p 0x32629229482649cc3cd1883122082),(1,p 0x39ce14a50e1882)] ?_
  decide +kernel

theorem step24831 : Forces 13 101 9 [1,0,2,0,0,6,0,0,5,8,3,4] [] Required := by
  refine priced 10000 [(48,p 0xcae51cc4d120831a3082),(104,p 0xcae51cc4cf1c831a3082),(48,p 0xcae51cc44f1c831a3082),(19,p 0xcae41cc44f1c83162882),(200,p 0xcae41cc44d1883162882),(200,p 0xcaa41cc44d1883162882),(19,p 0xbaa41cc44d1883162882),(19,p 0xba241cc3cd1483162882),(57,p 0xba241cc3cb1483122082),(38,p 0xaa241cc3cb1483122082),(19,p 0xaa241cc34b1483122082),(915,p 0x8a239cc34910830e1882)] ?_
  decide +kernel

theorem step11119 : Forces 13 101 8 [1,0,2,0,0,6,0,0,5,0,3,4] [] Required := by
  refine splitGap ?_ step24825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step24826⟩, True.intro⟩, step24827⟩, step24828⟩, True.intro⟩, step24829⟩, step24830⟩, True.intro⟩, step24831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4433 : Forces 13 101 7 [1,0,2,0,0,6,0,0,5,0,3,4] [] Required := by
  refine advance 10 12 ?_ step11119
  decide +kernel

theorem step24832 : Forces 13 101 9 [1,0,2,0,0,0,6,0,5,0,3,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step24833 : Forces 13 101 9 [1,8,2,0,0,0,6,0,5,0,3,4] [] Required := by
  refine priced 10000 [(435,p 0x3262924c941c99e58a41842082102),(869,p 0x3262924c941c79e58a41842082102),(435,p 0x325a924c941c79a58841842082102),(2174,p 0x21081a294a)] ?_
  decide +kernel

theorem step24834 : Forces 13 101 9 [1,0,2,8,0,0,6,0,5,0,3,4] [] Required := by
  refine priced 10002 [(190,p 0x32629264b41c9a239481ca3162882),(245,p 0x32629254941c9a239481ca3162882),(108,p 0x3262924c941c99e314814a3122082),(544,p 0x3262924c941c99e294814a3122082),(109,p 0x3262924c941c89e294814a3122082),(217,p 0x325a924c941c796294814a3122082),(109,p 0x192d49264a0e3cb14a4122082)] ?_
  decide +kernel

theorem step55220 : Forces 13 101 10 [1,0,2,0,8,0,6,0,5,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step55221 : Forces 13 101 10 [1,9,2,0,8,0,6,0,5,0,3,4] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e44731458a41842082102),(1666,p 0x8420318c)] ?_
  decide +kernel

theorem step55222 : Forces 13 101 10 [1,0,2,9,8,0,6,0,5,0,3,4] [] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step107119 : Forces 13 101 11 [1,0,2,0,8,9,6,0,5,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step405790 : Forces 13 101 15 [1,10,2,0,8,9,6,0,5,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step405791 : Forces 13 101 15 [1,10,2,14,8,9,6,0,5,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step444701 : Forces 13 101 17 [1,10,2,0,8,9,6,14,5,0,3,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444702 : Forces 13 101 17 [1,10,2,16,8,9,6,14,5,0,3,4] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step444703 : Forces 13 101 17 [1,10,2,0,8,9,6,14,5,16,3,4] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step432867 : Forces 13 101 16 [1,10,2,0,8,9,6,14,5,0,3,4] [] Required := by
  refine splitGap ?_ step444701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444702⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405792 : Forces 13 101 15 [1,10,2,0,8,9,6,14,5,0,3,4] [] Required := by
  refine advance 5 7 ?_ step432867
  decide +kernel

theorem step405793 : Forces 13 101 15 [1,10,2,0,8,9,6,0,5,14,3,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step352917 : Forces 13 101 14 [1,10,2,0,8,9,6,0,5,0,3,4] [] Required := by
  refine splitGap ?_ step405790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step405791⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405792⟩, True.intro⟩, step405793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261924 : Forces 13 101 13 [1,10,2,0,8,9,6,0,5,0,3,4] [] Required := by
  refine advance 0 3 ?_ step352917
  decide +kernel

theorem step173656 : Forces 13 101 12 [1,10,2,0,8,9,6,0,5,0,3,4] [] Required := by
  refine advance 1 3 ?_ step261924
  decide +kernel

theorem step107120 : Forces 13 101 11 [1,10,2,0,8,9,6,0,5,0,3,4] [] Required := by
  refine advance 0 2 ?_ step173656
  decide +kernel

theorem step107121 : Forces 13 101 11 [1,0,2,10,8,9,6,0,5,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step107122 : Forces 13 101 11 [1,0,2,0,8,9,6,10,5,0,3,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step107123 : Forces 13 101 11 [1,0,2,0,8,9,6,0,5,10,3,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step55223 : Forces 13 101 10 [1,0,2,0,8,9,6,0,5,0,3,4] [] Required := by
  refine splitGap ?_ step107119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107120⟩, True.intro⟩, step107121⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107122⟩, True.intro⟩, step107123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55224 : Forces 13 101 10 [1,0,2,0,8,0,6,9,5,0,3,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992628f1c83162882)] ?_
  decide +kernel

theorem step55225 : Forces 13 101 10 [1,0,2,0,8,0,6,0,5,9,3,4] [] Required := by
  refine priced 10000 [(48,p 0x64b41ca92629120831a3082),(104,p 0x64b41ca92628f1c831a3082),(48,p 0x64b41ca90628f1c831a3082),(19,p 0x64b41c890628f1c83162882),(200,p 0x64b41c890628d1883162882),(200,p 0x64a41c890628d1883162882),(19,p 0x5ca41c890628d1883162882),(19,p 0x5c841c88e628d1483162882),(57,p 0x5c841c88e628b1483122082),(38,p 0x54841c88e628b1483122082),(19,p 0x54841c88c628b1483122082),(915,p 0x44841c78c628910830e1882)] ?_
  decide +kernel

theorem step24835 : Forces 13 101 9 [1,0,2,0,8,0,6,0,5,0,3,4] [] Required := by
  refine splitGap ?_ step55220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55221⟩, True.intro⟩, step55222⟩, True.intro⟩, step55223⟩, True.intro⟩, step55224⟩, True.intro⟩, step55225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24836 : Forces 13 101 9 [1,0,2,0,0,8,6,0,5,0,3,4] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3cb1483122082)] ?_
  decide +kernel

theorem step24837 : Forces 13 101 9 [1,0,2,0,0,0,6,8,5,0,3,4] [] Required := by
  refine priced 10000 [(263,p 0x326292314818a3954cf1883162882),(526,p 0x326292314816a39344d1883162882),(395,p 0x16a51134910830e1882),(527,p 0xd2c910830e1882)] ?_
  decide +kernel

theorem step24838 : Forces 13 101 9 [1,0,2,0,0,0,6,0,5,8,3,4] [] Required := by
  refine priced 10000 [(48,p 0xc9683954d120831a3082),(104,p 0xc9683954cf1c831a3082),(48,p 0xc96839544f1c831a3082),(19,p 0xc96839144f1c83162882),(200,p 0xc96839144d1883162882),(200,p 0xc94839144d1883162882),(19,p 0xb94839144d1883162882),(19,p 0xb9083913cd1483162882),(57,p 0xb9083913cb1483122082),(38,p 0xa9083913cb1483122082),(19,p 0xa90839134b1483122082),(915,p 0x890838f34910830e1882)] ?_
  decide +kernel

theorem step11120 : Forces 13 101 8 [1,0,2,0,0,0,6,0,5,0,3,4] [] Required := by
  refine splitGap ?_ step24832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step24833⟩, True.intro⟩, step24834⟩, step24835⟩, step24836⟩, True.intro⟩, step24837⟩, True.intro⟩, step24838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4434 : Forces 13 101 7 [1,0,2,0,0,0,6,0,5,0,3,4] [] Required := by
  refine advance 10 12 ?_ step11120
  decide +kernel

theorem step4435 : Forces 13 101 7 [1,0,2,0,0,0,0,6,5,0,3,4] [] Required := by
  refine priced 10004 [(125,p 0x64c52462905534cd1883162882),(722,p 0x64c52462904d344d1883162882),(125,p 0x64c52462904d344b1483122082),(7,p 0x64c52462904d34491083122082),(103,p 0x64c52462904d13491083122082),(8,p 0x64c5245a904d13491083122082),(77,p 0x52944d12c91083122082),(326,p 0x44f14a50e1882)] ?_
  decide +kernel

theorem step4436 : Forces 13 101 7 [1,0,2,0,0,0,0,0,5,6,3,4] [] Required := by
  refine priced 18 [(1,p 0x194d344f1483162882),(1,p 0x134d13cd1083122082),(1,p 0x4d13cd14840e1882)] ?_
  decide +kernel

theorem step1555 : Forces 13 101 6 [1,0,2,0,0,0,0,0,5,0,3,4] [] Required := by
  refine splitGap ?_ step4429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4430⟩, True.intro⟩, step4431⟩, step4432⟩, step4433⟩, step4434⟩, step4435⟩, True.intro⟩, step4436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1556 : Forces 13 101 6 [1,0,2,0,0,0,0,0,0,5,3,4] [] Required := by
  refine priced 40 [(2,p 0x65955344f1883162882),(1,p 0x65955144d1883162882),(4,p 0x55144f34910830e1882)] ?_
  decide +kernel

end Pure13L101
