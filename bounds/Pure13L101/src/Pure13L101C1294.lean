import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7818 : Forces 13 101 7 [1,0,4,0,5,0,3,0,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965964941c990628f1483162882),(1,p 0x196594c941c88e628d1083122082),(1,p 0x6594d321071e318a14840e1882)] ?_
  decide +kernel

theorem step37943 : Forces 13 101 9 [1,6,4,0,5,0,3,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c831478a41852082902),(1,p 0xcb2ca64a0e44731468841842082102),(1,p 0xcb29a6420e3c63142908)] ?_
  decide +kernel

theorem step37944 : Forces 13 101 9 [1,6,4,8,5,0,3,0,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c83143988),(1,p 0xcb2ca64a0e4473143188),(1,p 0x6594d321071e318a)] ?_
  decide +kernel

theorem step37945 : Forces 13 101 9 [1,6,4,0,5,8,3,0,0,0,0,2] [] Required := by
  refine collision 0 3 5 7 11 ?_
  decide +kernel

theorem step37946 : Forces 13 101 9 [1,6,4,0,5,0,3,8,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 11 ?_
  decide +kernel

theorem step79786 : Forces 13 101 10 [1,6,4,0,5,0,3,0,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step79787 : Forces 13 101 10 [1,6,4,9,5,0,3,0,8,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step79788 : Forces 13 101 10 [1,6,4,0,5,9,3,0,8,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x32c98a495290712830941478c41852082902),(834,p 0xcaa529244841c2108),(1666,p 0x325294)] ?_
  decide +kernel

theorem step79789 : Forces 13 101 10 [1,6,4,0,5,0,3,9,8,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32c98a48a520528e4c931478a41852082902),(2,p 0x325294)] ?_
  decide +kernel

theorem step311235 : Forces 13 101 13 [1,6,4,0,5,0,3,0,8,9,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step311236 : Forces 13 101 13 [1,6,4,12,5,0,3,0,8,9,0,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step311237 : Forces 13 101 13 [1,6,4,0,5,12,3,0,8,9,0,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step311238 : Forces 13 101 13 [1,6,4,0,5,0,3,12,8,9,0,2] [] Required := by
  refine priced 8 [(1,p 0x64c5a862d244831458a41852082902),(1,p 0xc5ac398c)] ?_
  decide +kernel

theorem step382587 : Forces 13 101 14 [1,6,4,0,5,0,3,0,8,9,12,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step382588 : Forces 13 101 14 [1,6,4,13,5,0,3,0,8,9,12,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step382589 : Forces 13 101 14 [1,6,4,0,5,13,3,0,8,9,12,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step382590 : Forces 13 101 14 [1,6,4,0,5,0,3,13,8,9,12,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step311239 : Forces 13 101 13 [1,6,4,0,5,0,3,0,8,9,12,2] [] Required := by
  refine splitGap ?_ step382587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step382588⟩, True.intro⟩, step382589⟩, True.intro⟩, step382590⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218074 : Forces 13 101 12 [1,6,4,0,5,0,3,0,8,9,0,2] [] Required := by
  refine splitGap ?_ step311235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311236⟩, True.intro⟩, step311237⟩, True.intro⟩, step311238⟩, True.intro⟩, True.intro⟩, step311239⟩, True.intro⟩
  decide +kernel

theorem step140369 : Forces 13 101 11 [1,6,4,0,5,0,3,0,8,9,0,2] [] Required := by
  refine advance 0 3 ?_ step218074
  decide +kernel

theorem step79790 : Forces 13 101 10 [1,6,4,0,5,0,3,0,8,9,0,2] [] Required := by
  refine advance 1 3 ?_ step140369
  decide +kernel

theorem step79791 : Forces 13 101 10 [1,6,4,0,5,0,3,0,8,0,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step37947 : Forces 13 101 9 [1,6,4,0,5,0,3,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step79786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79787⟩, True.intro⟩, step79788⟩, True.intro⟩, step79789⟩, True.intro⟩, step79790⟩, step79791⟩, True.intro⟩
  decide +kernel

theorem step79792 : Forces 13 101 10 [1,6,4,0,5,0,3,0,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step79793 : Forces 13 101 10 [1,6,4,9,5,0,3,0,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step79794 : Forces 13 101 10 [1,6,4,0,5,9,3,0,0,8,0,2] [] Required := by
  refine priced 10002 [(123,p 0x3262d4655290712830841478e41872083902),(494,p 0x3262d4655290712830841478a41852082902),(124,p 0x3262d4653250710830841478a41852082902),(1852,p 0xc96b51544841c2108)] ?_
  decide +kernel

theorem step79795 : Forces 13 101 10 [1,6,4,0,5,0,3,9,0,8,0,2] [] Required := by
  refine priced 10002 [(1667,p 0x3262d454a4a04a4e44731458a41842082102),(1666,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step311240 : Forces 13 101 13 [1,6,4,0,5,0,3,0,9,8,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step311241 : Forces 13 101 13 [1,6,4,12,5,0,3,0,9,8,0,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step311242 : Forces 13 101 13 [1,6,4,0,5,12,3,0,9,8,0,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step311243 : Forces 13 101 13 [1,6,4,0,5,0,3,12,9,8,0,2] [] Required := by
  refine priced 8 [(1,p 0x64c5a862d244831458a41852082902),(1,p 0xc5ac398c)] ?_
  decide +kernel

theorem step382591 : Forces 13 101 14 [1,6,4,0,5,0,3,0,9,8,12,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step382592 : Forces 13 101 14 [1,6,4,13,5,0,3,0,9,8,12,2] [] Required := by
  refine collision 2 5 9 12 22 ?_
  decide +kernel

theorem step439795 : Forces 13 101 16 [1,6,4,0,5,13,3,0,9,8,12,2] [15] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step439796 : Forces 13 101 16 [1,6,4,15,5,13,3,0,9,8,12,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step439797 : Forces 13 101 16 [1,6,4,0,5,13,3,15,9,8,12,2] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step421340 : Forces 13 101 15 [1,6,4,0,5,13,3,0,9,8,12,2] [] Required := by
  refine splitGap ?_ step439795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439796⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439797⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382593 : Forces 13 101 14 [1,6,4,0,5,13,3,0,9,8,12,2] [] Required := by
  refine advance 10 12 ?_ step421340
  decide +kernel

theorem step382594 : Forces 13 101 14 [1,6,4,0,5,0,3,13,9,8,12,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step311244 : Forces 13 101 13 [1,6,4,0,5,0,3,0,9,8,12,2] [] Required := by
  refine splitGap ?_ step382591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step382592⟩, True.intro⟩, step382593⟩, True.intro⟩, step382594⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218075 : Forces 13 101 12 [1,6,4,0,5,0,3,0,9,8,0,2] [] Required := by
  refine splitGap ?_ step311240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311241⟩, True.intro⟩, step311242⟩, True.intro⟩, step311243⟩, True.intro⟩, True.intro⟩, step311244⟩, True.intro⟩
  decide +kernel

theorem step140370 : Forces 13 101 11 [1,6,4,0,5,0,3,0,9,8,0,2] [] Required := by
  refine advance 0 3 ?_ step218075
  decide +kernel

theorem step79796 : Forces 13 101 10 [1,6,4,0,5,0,3,0,9,8,0,2] [] Required := by
  refine advance 1 3 ?_ step140370
  decide +kernel

theorem step79797 : Forces 13 101 10 [1,6,4,0,5,0,3,0,0,8,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step37948 : Forces 13 101 9 [1,6,4,0,5,0,3,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step79792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79793⟩, True.intro⟩, step79794⟩, True.intro⟩, step79795⟩, step79796⟩, True.intro⟩, step79797⟩, True.intro⟩
  decide +kernel

theorem step37949 : Forces 13 101 9 [1,6,4,0,5,0,3,0,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step16978 : Forces 13 101 8 [1,6,4,0,5,0,3,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step37943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37944⟩, True.intro⟩, step37945⟩, True.intro⟩, step37946⟩, step37947⟩, step37948⟩, step37949⟩, True.intro⟩
  decide +kernel

theorem step7819 : Forces 13 101 7 [1,6,4,0,5,0,3,0,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step16978
  decide +kernel

theorem step7820 : Forces 13 101 7 [1,0,4,6,5,0,3,0,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x659659250726418a1cc4162882),(1,p 0x659653250722398a18c4122082),(1,p 0x32ca6990838f18c50e1882)] ?_
  decide +kernel

theorem step7821 : Forces 13 101 7 [1,0,4,0,5,6,3,0,0,0,0,2] [] Required := by
  refine priced 10004 [(667,p 0xcb2cb2520e290612828f1c831a3082),(166,p 0x32caa890838b10830e1882),(167,p 0xcb2aa2420e10840e1882),(167,p 0x65955121070e1882),(166,p 0x1965321080e1882),(167,p 0x1955321080e1882)] ?_
  decide +kernel

theorem step16979 : Forces 13 101 8 [1,0,4,0,5,0,3,6,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f1483162882),(1,p 0xcb2c92940949c88e628d1083122082),(1,p 0x1965325281e318a14840e1882)] ?_
  decide +kernel

theorem step16980 : Forces 13 101 8 [1,7,4,0,5,0,3,6,0,0,0,2] [] Required := by
  refine priced 10002 [(278,p 0x65964a4a0524e4c831458a41852082902),(555,p 0x65954a4a04a4e44731458a41842082102),(278,p 0x65954a4a04a4e44731458841842082102),(556,p 0x6595494a04a4e44731458841842082102),(277,p 0x32a9294863182108),(834,p 0x195494a4318c),(278,p 0x325294)] ?_
  decide +kernel

theorem step16981 : Forces 13 101 8 [1,0,4,7,5,0,3,6,0,0,0,2] [] Required := by
  refine priced 10000 [(411,p 0x65964c4a0524e4c8314318818c3162882),(222,p 0x65964c4a04a4e4c8314318818c3162882),(126,p 0x32cb25a50252722418a18c4162882),(159,p 0x19657292812939120c5162882),(601,p 0xcb2992941118c50e1882),(32,p 0x32ca64a5018c60e1882),(31,p 0xcaa4a5218c60e1882),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step16982 : Forces 13 101 8 [1,0,4,0,5,7,3,6,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x19659252812938b1483122082),(1,p 0x19655252812938b14830e1882)] ?_
  decide +kernel

theorem step16983 : Forces 13 101 8 [1,0,4,0,5,0,3,6,7,0,0,2] [] Required := by
  refine priced 5001 [(37,p 0x659314918a40c51cc94629320831e3882),(257,p 0x659314918a40c51c992628f1883162882),(147,p 0x32c98a48c520990628f1483162882)] ?_
  decide +kernel

theorem step37950 : Forces 13 101 9 [1,0,4,0,5,0,3,6,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step37951 : Forces 13 101 9 [1,8,4,0,5,0,3,6,0,7,0,2] [] Required := by
  refine collision 0 2 6 8 9 ?_
  decide +kernel

theorem step37952 : Forces 13 101 9 [1,0,4,8,5,0,3,6,0,7,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step37953 : Forces 13 101 9 [1,0,4,0,5,8,3,6,0,7,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step37954 : Forces 13 101 9 [1,0,4,0,5,0,3,6,8,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step218076 : Forces 13 101 12 [1,0,4,0,5,0,3,6,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step218077 : Forces 13 101 12 [1,11,4,0,5,0,3,6,0,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step218078 : Forces 13 101 12 [1,0,4,11,5,0,3,6,0,7,8,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step218079 : Forces 13 101 12 [1,0,4,0,5,11,3,6,0,7,8,2] [] Required := by
  refine priced 10 [(1,p 0x19252812938b1483122082),(1,p 0x15252812938b14830e1882)] ?_
  decide +kernel

theorem step218080 : Forces 13 101 12 [1,0,4,0,5,0,3,6,11,7,8,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step140371 : Forces 13 101 11 [1,0,4,0,5,0,3,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step218076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step218077⟩, True.intro⟩, step218078⟩, True.intro⟩, step218079⟩, True.intro⟩, True.intro⟩, step218080⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79798 : Forces 13 101 10 [1,0,4,0,5,0,3,6,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step140371
  decide +kernel

theorem step37955 : Forces 13 101 9 [1,0,4,0,5,0,3,6,0,7,8,2] [] Required := by
  refine advance 6 8 ?_ step79798
  decide +kernel

theorem step16984 : Forces 13 101 8 [1,0,4,0,5,0,3,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step37950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37951⟩, True.intro⟩, step37952⟩, True.intro⟩, step37953⟩, True.intro⟩, True.intro⟩, step37954⟩, True.intro⟩, step37955⟩, True.intro⟩
  decide +kernel

theorem step16985 : Forces 13 101 8 [1,0,4,0,5,0,3,6,0,0,7,2] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step7822 : Forces 13 101 7 [1,0,4,0,5,0,3,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step16979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16980⟩, True.intro⟩, step16981⟩, True.intro⟩, step16982⟩, True.intro⟩, True.intro⟩, step16983⟩, step16984⟩, step16985⟩, True.intro⟩
  decide +kernel

theorem step16986 : Forces 13 101 8 [1,0,4,0,5,0,3,0,6,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f1483162882),(1,p 0xcb262924c941c88e628d1083122082),(1,p 0xc98a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step79799 : Forces 13 101 10 [1,7,4,0,5,0,3,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step79800 : Forces 13 101 10 [1,7,4,9,5,0,3,0,6,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step79801 : Forces 13 101 10 [1,7,4,0,5,9,3,0,6,0,0,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step79802 : Forces 13 101 10 [1,7,4,0,5,0,3,9,6,0,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step140372 : Forces 13 101 11 [1,7,4,0,5,0,3,0,6,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step140373 : Forces 13 101 11 [1,7,4,10,5,0,3,0,6,9,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step140374 : Forces 13 101 11 [1,7,4,0,5,10,3,0,6,9,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step140375 : Forces 13 101 11 [1,7,4,0,5,0,3,10,6,9,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step140376 : Forces 13 101 11 [1,7,4,0,5,0,3,0,6,9,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step79803 : Forces 13 101 10 [1,7,4,0,5,0,3,0,6,9,0,2] [] Required := by
  refine splitGap ?_ step140372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step140373⟩, True.intro⟩, step140374⟩, True.intro⟩, step140375⟩, True.intro⟩, True.intro⟩, step140376⟩, True.intro⟩
  decide +kernel

theorem step79804 : Forces 13 101 10 [1,7,4,0,5,0,3,0,6,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step37956 : Forces 13 101 9 [1,7,4,0,5,0,3,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step79799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79800⟩, True.intro⟩, step79801⟩, True.intro⟩, step79802⟩, True.intro⟩, step79803⟩, step79804⟩, True.intro⟩
  decide +kernel

theorem step16987 : Forces 13 101 8 [1,7,4,0,5,0,3,0,6,0,0,2] [] Required := by
  refine advance 0 2 ?_ step37956
  decide +kernel

theorem step16988 : Forces 13 101 8 [1,0,4,7,5,0,3,0,6,0,0,2] [] Required := by
  refine priced 10000 [(667,p 0x32c98a499250726418a1cc4162882),(666,p 0x32c98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step16989 : Forces 13 101 8 [1,0,4,0,5,7,3,0,6,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x65931492e520e250612828f1c83162882),(1,p 0x32c98a493250710830b14830e1882),(1,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step16990 : Forces 13 101 8 [1,0,4,0,5,0,3,7,6,0,0,2] [] Required := by
  refine priced 5001 [(37,p 0x659314918a40c51cc94629320831e3882),(257,p 0x659314918a40c51c992628f1883162882),(147,p 0x32c98a48c520990628f1483162882)] ?_
  decide +kernel

theorem step16991 : Forces 13 101 8 [1,0,4,0,5,0,3,0,6,7,0,2] [] Required := by
  refine priced 10004 [(36,p 0x64c5a862d264c41ca94628f1c831e3882),(393,p 0x64c5a862d254a41c990628f1c83162882),(1178,p 0x64c5a862d254941c78e628b14830e1882),(107,p 0x18b58f18c50e1882)] ?_
  decide +kernel

theorem step37957 : Forces 13 101 9 [1,0,4,0,5,0,3,0,6,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step37958 : Forces 13 101 9 [1,8,4,0,5,0,3,0,6,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step37959 : Forces 13 101 9 [1,0,4,8,5,0,3,0,6,0,7,2] [] Required := by
  refine priced 10000 [(714,p 0x19314932520e4c8314398818c3162882),(143,p 0x1931492e4a0e447314398818c3162882),(286,p 0xc98a49325071e398a1cc40e1882),(1000,p 0xa1082)] ?_
  decide +kernel

theorem step37960 : Forces 13 101 9 [1,0,4,0,5,8,3,0,6,0,7,2] [] Required := by
  refine priced 10002 [(667,p 0x1931492e520e250612828f1c83162882),(666,p 0x64c524992838b10830e1882),(1000,p 0xa1082)] ?_
  decide +kernel

theorem step37961 : Forces 13 101 9 [1,0,4,0,5,0,3,8,6,0,7,2] [] Required := by
  refine priced 9997 [(625,p 0x19314918a40c51c99262911c83162882),(208,p 0x19314918a40c51c992628d1483162882),(1250,p 0xa1082)] ?_
  decide +kernel

theorem step37962 : Forces 13 101 9 [1,0,4,0,5,0,3,0,6,8,7,2] [] Required := by
  refine priced 8 [(1,p 0x54941c78e628b14830e1882),(1,p 0x4c841c78c628b14830e1882)] ?_
  decide +kernel

theorem step16992 : Forces 13 101 8 [1,0,4,0,5,0,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step37957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37958⟩, True.intro⟩, step37959⟩, True.intro⟩, step37960⟩, True.intro⟩, step37961⟩, True.intro⟩, step37962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7823 : Forces 13 101 7 [1,0,4,0,5,0,3,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step16986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16987⟩, True.intro⟩, step16988⟩, True.intro⟩, step16989⟩, True.intro⟩, step16990⟩, True.intro⟩, step16991⟩, step16992⟩, True.intro⟩
  decide +kernel

theorem step16993 : Forces 13 101 8 [1,0,4,0,5,0,3,0,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f1483162882),(1,p 0xc98b5194c941c88e628d1083122082),(1,p 0x3262d44d321071e318a14840e1882)] ?_
  decide +kernel

theorem step79805 : Forces 13 101 10 [1,7,4,0,5,0,3,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step79806 : Forces 13 101 10 [1,7,4,9,5,0,3,0,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step79807 : Forces 13 101 10 [1,7,4,0,5,9,3,0,0,6,0,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step79808 : Forces 13 101 10 [1,7,4,0,5,0,3,9,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step79809 : Forces 13 101 10 [1,7,4,0,5,0,3,0,9,6,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d431692a520e44831468a41852082902),(1,p 0x3262d431692a4a0e44731458a41842082102),(1,p 0x19316a22420e3c73142108)] ?_
  decide +kernel

theorem step79810 : Forces 13 101 10 [1,7,4,0,5,0,3,0,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step37963 : Forces 13 101 9 [1,7,4,0,5,0,3,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step79805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79806⟩, True.intro⟩, step79807⟩, True.intro⟩, step79808⟩, step79809⟩, True.intro⟩, step79810⟩, True.intro⟩
  decide +kernel

theorem step16994 : Forces 13 101 8 [1,7,4,0,5,0,3,0,0,6,0,2] [] Required := by
  refine advance 0 2 ?_ step37963
  decide +kernel

theorem step16995 : Forces 13 101 8 [1,0,4,7,5,0,3,0,0,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb25a0e549314418820c31a3082),(104,p 0x64c5a8cb25a0e54931439881cc31a3082),(48,p 0x64c5a8cb25a0e54831439881cc31a3082),(19,p 0x64c5a8cb25a0e44831439881cc3162882),(200,p 0x64c5a8cb25a0e448314318818c3162882),(200,p 0x64c5a8cb2520e448314318818c3162882),(19,p 0x64c5a8cae520e448314318818c3162882),(19,p 0x3262d4657210722398a18c4162882),(57,p 0x19316a32b9083911cc5122082),(38,p 0x19316a32a9083911cc5122082),(19,p 0x19316a2aa90839118c5122082),(915,p 0x19316a2a890838f18c50e1882)] ?_
  decide +kernel

theorem step16996 : Forces 13 101 8 [1,0,4,0,5,7,3,0,0,6,0,2] [] Required := by
  refine priced 10006 [(417,p 0x64c5a8cb2620e310614828f1c831e3882),(833,p 0x19316a2a890838b14830e1882),(417,p 0x3262d455121070e1882)] ?_
  decide +kernel

theorem step37964 : Forces 13 101 9 [1,0,4,0,5,0,3,7,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step37965 : Forces 13 101 9 [1,8,4,0,5,0,3,7,0,6,0,2] [] Required := by
  refine priced 10000 [(1000,p 0x3262d464a4a0524e44831458a41852082902),(286,p 0xc98b515252812939120c5162906),(285,p 0x64c5a8a9294111cc5162106),(858,p 0xc5ac318c)] ?_
  decide +kernel

theorem step37966 : Forces 13 101 9 [1,0,4,8,5,0,3,7,0,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step37967 : Forces 13 101 9 [1,0,4,0,5,8,3,7,0,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step37968 : Forces 13 101 9 [1,0,4,0,5,0,3,7,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step37969 : Forces 13 101 9 [1,0,4,0,5,0,3,7,0,6,8,2] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step16997 : Forces 13 101 8 [1,0,4,0,5,0,3,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step37964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37965⟩, True.intro⟩, step37966⟩, True.intro⟩, step37967⟩, True.intro⟩, True.intro⟩, step37968⟩, True.intro⟩, step37969⟩, True.intro⟩
  decide +kernel

theorem step16998 : Forces 13 101 8 [1,0,4,0,5,0,3,0,7,6,0,2] [] Required := by
  refine priced 10004 [(36,p 0x64c5a862d264c41ca94628f1c831e3882),(393,p 0x64c5a862d254a41c990628f1c83162882),(1178,p 0x64c5a862d254941c78e628b14830e1882),(107,p 0x18b58f18c50e1882)] ?_
  decide +kernel

theorem step37970 : Forces 13 101 9 [1,0,4,0,5,0,3,0,0,6,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step37971 : Forces 13 101 9 [1,8,4,0,5,0,3,0,0,6,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step37972 : Forces 13 101 9 [1,0,4,8,5,0,3,0,0,6,7,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step37973 : Forces 13 101 9 [1,0,4,0,5,8,3,0,0,6,7,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step140377 : Forces 13 101 11 [1,0,4,0,5,0,3,8,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step140378 : Forces 13 101 11 [1,10,4,0,5,0,3,8,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step140379 : Forces 13 101 11 [1,0,4,10,5,0,3,8,0,6,7,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step140380 : Forces 13 101 11 [1,0,4,0,5,10,3,8,0,6,7,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step140381 : Forces 13 101 11 [1,0,4,0,5,0,3,8,10,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step79811 : Forces 13 101 10 [1,0,4,0,5,0,3,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step140377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step140378⟩, True.intro⟩, step140379⟩, True.intro⟩, step140380⟩, True.intro⟩, True.intro⟩, step140381⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37974 : Forces 13 101 9 [1,0,4,0,5,0,3,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step79811
  decide +kernel

theorem step37975 : Forces 13 101 9 [1,0,4,0,5,0,3,0,8,6,7,2] [] Required := by
  refine priced 8 [(1,p 0x54941c78e628b14830e1882),(1,p 0x4c841c78c628b14830e1882)] ?_
  decide +kernel

theorem step16999 : Forces 13 101 8 [1,0,4,0,5,0,3,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step37970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37971⟩, True.intro⟩, step37972⟩, True.intro⟩, step37973⟩, True.intro⟩, step37974⟩, step37975⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7824 : Forces 13 101 7 [1,0,4,0,5,0,3,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step16993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16994⟩, True.intro⟩, step16995⟩, True.intro⟩, step16996⟩, True.intro⟩, step16997⟩, step16998⟩, True.intro⟩, step16999⟩, True.intro⟩
  decide +kernel

theorem step17000 : Forces 13 101 8 [1,0,4,0,5,0,3,0,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step17001 : Forces 13 101 8 [1,7,4,0,5,0,3,0,0,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step17002 : Forces 13 101 8 [1,0,4,7,5,0,3,0,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x32cb2520e44831439881cc3162882)] ?_
  decide +kernel

theorem step17003 : Forces 13 101 8 [1,0,4,0,5,7,3,0,0,0,6,2] [] Required := by
  refine priced 10000 [(357,p 0x32caa4a0e250612828f1c83162882),(714,p 0x32ca64a0e210610828d14830e1882),(715,p 0xcaa990838b10830e1882),(357,p 0x55321080e1882)] ?_
  decide +kernel

theorem step79812 : Forces 13 101 10 [1,0,4,0,5,0,3,7,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step79813 : Forces 13 101 10 [1,9,4,0,5,0,3,7,0,0,6,2] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step79814 : Forces 13 101 10 [1,0,4,9,5,0,3,7,0,0,6,2] [] Required := by
  refine priced 10004 [(149,p 0x1964c4a0624e4c831441881cc3162882),(373,p 0x1964c4a0624e44831441881cc3162882),(150,p 0x195494a04a4e44831441881cc3162882),(671,p 0x655252812938f18c5122082),(150,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step79815 : Forces 13 101 10 [1,0,4,0,5,9,3,7,0,0,6,2] [] Required := by
  refine priced 10002 [(152,p 0x1964c4a0624e312614929320831e3882),(252,p 0x1964c4a0624e312612929120831a3082),(1263,p 0x32992940910830e1882),(303,p 0x4a5210840a1082)] ?_
  decide +kernel

theorem step79816 : Forces 13 101 10 [1,0,4,0,5,0,3,7,9,0,6,2] [] Required := by
  refine priced 9999 [(75,p 0x19314918a40c51ca9262932483224082),(752,p 0x19314918a40c51c992628f1883162882),(1466,p 0xa1082)] ?_
  decide +kernel

theorem step218081 : Forces 13 101 12 [1,0,4,0,5,0,3,7,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step218082 : Forces 13 101 12 [1,11,4,0,5,0,3,7,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step218083 : Forces 13 101 12 [1,0,4,11,5,0,3,7,0,9,6,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step218084 : Forces 13 101 12 [1,0,4,0,5,11,3,7,0,9,6,2] [] Required := by
  refine priced 10 [(1,p 0x19252812938b1483122082),(1,p 0x15252812938b14830e1882)] ?_
  decide +kernel

theorem step218085 : Forces 13 101 12 [1,0,4,0,5,0,3,7,11,9,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step140382 : Forces 13 101 11 [1,0,4,0,5,0,3,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step218081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step218082⟩, True.intro⟩, step218083⟩, True.intro⟩, step218084⟩, True.intro⟩, True.intro⟩, step218085⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79817 : Forces 13 101 10 [1,0,4,0,5,0,3,7,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step140382
  decide +kernel

theorem step37976 : Forces 13 101 9 [1,0,4,0,5,0,3,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step79812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step79813⟩, True.intro⟩, step79814⟩, True.intro⟩, step79815⟩, True.intro⟩, True.intro⟩, step79816⟩, step79817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17004 : Forces 13 101 8 [1,0,4,0,5,0,3,7,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step37976
  decide +kernel

theorem step79818 : Forces 13 101 10 [1,0,4,0,5,0,3,0,7,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step218086 : Forces 13 101 12 [1,9,4,0,5,0,3,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step218087 : Forces 13 101 12 [1,9,4,11,5,0,3,0,7,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step218088 : Forces 13 101 12 [1,9,4,0,5,11,3,0,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step218089 : Forces 13 101 12 [1,9,4,0,5,0,3,11,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step218090 : Forces 13 101 12 [1,9,4,0,5,0,3,0,7,11,6,2] [] Required := by
  refine priced 10 [(1,p 0x264a0e44731458a41842082102),(1,p 0x99283911cc5162906)] ?_
  decide +kernel

theorem step140383 : Forces 13 101 11 [1,9,4,0,5,0,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step218086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218087⟩, True.intro⟩, step218088⟩, True.intro⟩, step218089⟩, True.intro⟩, step218090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79819 : Forces 13 101 10 [1,9,4,0,5,0,3,0,7,0,6,2] [] Required := by
  refine advance 0 2 ?_ step140383
  decide +kernel

theorem step79820 : Forces 13 101 10 [1,0,4,9,5,0,3,0,7,0,6,2] [] Required := by
  refine priced 10003 [(227,p 0x19314932620e4c931439881cc3162882),(228,p 0x19314932620e4c831439881cc3162882),(227,p 0x193149264a0e4c831439881cc3162882),(341,p 0x64c524992838f1cc5162882),(227,p 0x64b524992838f1cc5162882)] ?_
  decide +kernel

theorem step140384 : Forces 13 101 11 [1,0,4,0,5,9,3,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step140385 : Forces 13 101 11 [1,10,4,0,5,9,3,0,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step140386 : Forces 13 101 11 [1,0,4,10,5,9,3,0,7,0,6,2] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step140387 : Forces 13 101 11 [1,0,4,0,5,9,3,10,7,0,6,2] [] Required := by
  refine collision 4 7 7 9 17 ?_
  decide +kernel

theorem step140388 : Forces 13 101 11 [1,0,4,0,5,9,3,0,7,10,6,2] [] Required := by
  refine collision 4 7 8 10 17 ?_
  decide +kernel

theorem step79821 : Forces 13 101 10 [1,0,4,0,5,9,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step140384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step140385⟩, True.intro⟩, step140386⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140387⟩, True.intro⟩, step140388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79822 : Forces 13 101 10 [1,0,4,0,5,0,3,9,7,0,6,2] [] Required := by
  refine priced 9999 [(75,p 0x19314918a40c51ca9262932483224082),(752,p 0x19314918a40c51c992628f1883162882),(1466,p 0xa1082)] ?_
  decide +kernel

theorem step79823 : Forces 13 101 10 [1,0,4,0,5,0,3,0,7,9,6,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step37977 : Forces 13 101 9 [1,0,4,0,5,0,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step79818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step79819⟩, True.intro⟩, step79820⟩, True.intro⟩, step79821⟩, True.intro⟩, step79822⟩, True.intro⟩, step79823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17005 : Forces 13 101 8 [1,0,4,0,5,0,3,0,7,0,6,2] [] Required := by
  refine advance 10 12 ?_ step37977
  decide +kernel

theorem step79824 : Forces 13 101 10 [1,0,4,0,5,0,3,0,0,7,6,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step79825 : Forces 13 101 10 [1,9,4,0,5,0,3,0,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step79826 : Forces 13 101 10 [1,0,4,9,5,0,3,0,0,7,6,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step79827 : Forces 13 101 10 [1,0,4,0,5,9,3,0,0,7,6,2] [] Required := by
  refine priced 10003 [(77,p 0xcaa4a0e210610828f1c83162882),(154,p 0xcaa4a0e210610828f1883122082),(77,p 0xca64a0e210610828f1883122082),(923,p 0x653250710830b14830e1882),(77,p 0x653210710830b14830e1882),(1000,p 0x551210710830b10830e1882)] ?_
  decide +kernel

theorem step140389 : Forces 13 101 11 [1,0,4,0,5,0,3,9,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step140390 : Forces 13 101 11 [1,10,4,0,5,0,3,9,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step140391 : Forces 13 101 11 [1,0,4,10,5,0,3,9,0,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step140392 : Forces 13 101 11 [1,0,4,0,5,10,3,9,0,7,6,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step140393 : Forces 13 101 11 [1,0,4,0,5,0,3,9,10,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step79828 : Forces 13 101 10 [1,0,4,0,5,0,3,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step140389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step140390⟩, True.intro⟩, step140391⟩, True.intro⟩, step140392⟩, True.intro⟩, True.intro⟩, step140393⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79829 : Forces 13 101 10 [1,0,4,0,5,0,3,0,9,7,6,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step37978 : Forces 13 101 9 [1,0,4,0,5,0,3,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step79824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step79825⟩, True.intro⟩, step79826⟩, True.intro⟩, step79827⟩, True.intro⟩, step79828⟩, step79829⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17006 : Forces 13 101 8 [1,0,4,0,5,0,3,0,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step37978
  decide +kernel

theorem step7825 : Forces 13 101 7 [1,0,4,0,5,0,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step17000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17001⟩, True.intro⟩, step17002⟩, True.intro⟩, step17003⟩, True.intro⟩, step17004⟩, step17005⟩, step17006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3056 : Forces 13 101 6 [1,0,4,0,5,0,3,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step7818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7819⟩, True.intro⟩, step7820⟩, True.intro⟩, step7821⟩, True.intro⟩, step7822⟩, step7823⟩, step7824⟩, step7825⟩, True.intro⟩
  decide +kernel

end Pure13L101
