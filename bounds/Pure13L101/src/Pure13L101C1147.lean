import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7326 : Forces 13 101 7 [1,0,4,0,3,0,0,0,0,5,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32ca6990628f1483162882),(1,p 0x19316a329a688e628d1083122082),(1,p 0x64c5a89a689e318a14840e1882)] ?_
  decide +kernel

theorem step35784 : Forces 13 101 9 [1,6,4,0,3,0,0,0,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5196534c831478a41852082902),(1,p 0xc98b5194d344731468841842082102),(1,p 0xc98b5134d13c63142908)] ?_
  decide +kernel

theorem step35785 : Forces 13 101 9 [1,6,4,8,3,0,0,0,0,5,0,2] [] Required := by
  refine collision 0 3 3 5 11 ?_
  decide +kernel

theorem step35786 : Forces 13 101 9 [1,6,4,0,3,8,0,0,0,5,0,2] [] Required := by
  refine collision 0 3 4 6 11 ?_
  decide +kernel

theorem step75999 : Forces 13 101 10 [1,6,4,0,3,0,8,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step76000 : Forces 13 101 10 [1,6,4,9,3,0,8,0,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step76001 : Forces 13 101 10 [1,6,4,0,3,9,8,0,0,5,0,2] [] Required := by
  refine priced 10006 [(556,p 0x3262d4659290714830941478e41862083102),(1111,p 0xc98b51544841c2908),(555,p 0x316b264210)] ?_
  decide +kernel

theorem step305671 : Forces 13 101 13 [1,6,4,0,3,0,8,9,0,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step305672 : Forces 13 101 13 [1,6,4,12,3,0,8,9,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step378525 : Forces 13 101 14 [1,6,4,0,3,12,8,9,0,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step378526 : Forces 13 101 14 [1,6,4,13,3,12,8,9,0,5,0,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step378527 : Forces 13 101 14 [1,6,4,0,3,12,8,9,13,5,0,2] [] Required := by
  refine priced 9 [(1,p 0xc98b50c5a468a41852082902),(3,p 0x5ad6)] ?_
  decide +kernel

theorem step378528 : Forces 13 101 14 [1,6,4,0,3,12,8,9,0,5,13,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step305673 : Forces 13 101 13 [1,6,4,0,3,12,8,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step378525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378527⟩, True.intro⟩, step378528⟩, True.intro⟩
  decide +kernel

theorem step305674 : Forces 13 101 13 [1,6,4,0,3,0,8,9,12,5,0,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step305675 : Forces 13 101 13 [1,6,4,0,3,0,8,9,0,5,12,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step212904 : Forces 13 101 12 [1,6,4,0,3,0,8,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step305671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305672⟩, True.intro⟩, step305673⟩, True.intro⟩, True.intro⟩, step305674⟩, True.intro⟩, step305675⟩, True.intro⟩
  decide +kernel

theorem step136043 : Forces 13 101 11 [1,6,4,0,3,0,8,9,0,5,0,2] [] Required := by
  refine advance 0 3 ?_ step212904
  decide +kernel

theorem step76002 : Forces 13 101 10 [1,6,4,0,3,0,8,9,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step136043
  decide +kernel

theorem step76003 : Forces 13 101 10 [1,6,4,0,3,0,8,0,9,5,0,2] [] Required := by
  refine priced 5001 [(96,p 0x3262d4316932520e4c931468c41852082902),(385,p 0x3262d431692a520e44731468a41852082902),(96,p 0x3262d431692a4a0e3c731458a41842082102),(673,p 0x62d621081a318a)] ?_
  decide +kernel

theorem step76004 : Forces 13 101 10 [1,6,4,0,3,0,8,0,0,5,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step35787 : Forces 13 101 9 [1,6,4,0,3,0,8,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step75999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76000⟩, True.intro⟩, step76001⟩, True.intro⟩, step76002⟩, step76003⟩, True.intro⟩, step76004⟩, True.intro⟩
  decide +kernel

theorem step76005 : Forces 13 101 10 [1,6,4,0,3,0,0,8,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step76006 : Forces 13 101 10 [1,6,4,9,3,0,0,8,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step76007 : Forces 13 101 10 [1,6,4,0,3,9,0,8,0,5,0,2] [] Required := by
  refine priced 50 [(5,p 0x3262d464a4a0990730839468c41852082902),(1,p 0x3262d45494a039ce),(2,p 0x18b5894a439ce),(10,p 0x16b5894a439ce),(2,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step305676 : Forces 13 101 13 [1,6,4,0,3,0,9,8,0,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step305677 : Forces 13 101 13 [1,6,4,12,3,0,9,8,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step378529 : Forces 13 101 14 [1,6,4,0,3,12,9,8,0,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step378530 : Forces 13 101 14 [1,6,4,13,3,12,9,8,0,5,0,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step378531 : Forces 13 101 14 [1,6,4,0,3,12,9,8,13,5,0,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step378532 : Forces 13 101 14 [1,6,4,0,3,12,9,8,0,5,13,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step305678 : Forces 13 101 13 [1,6,4,0,3,12,9,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step378529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378531⟩, True.intro⟩, step378532⟩, True.intro⟩
  decide +kernel

theorem step305679 : Forces 13 101 13 [1,6,4,0,3,0,9,8,12,5,0,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step305680 : Forces 13 101 13 [1,6,4,0,3,0,9,8,0,5,12,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step212905 : Forces 13 101 12 [1,6,4,0,3,0,9,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step305676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305677⟩, True.intro⟩, step305678⟩, True.intro⟩, True.intro⟩, step305679⟩, True.intro⟩, step305680⟩, True.intro⟩
  decide +kernel

theorem step136044 : Forces 13 101 11 [1,6,4,0,3,0,9,8,0,5,0,2] [] Required := by
  refine advance 0 3 ?_ step212905
  decide +kernel

theorem step76008 : Forces 13 101 10 [1,6,4,0,3,0,9,8,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step136044
  decide +kernel

theorem step76009 : Forces 13 101 10 [1,6,4,0,3,0,0,8,9,5,0,2] [] Required := by
  refine priced 10000 [(1111,p 0x3262d4316918b41544831468a41852082902),(278,p 0xc5ac89a318a),(278,p 0xc5ac79a318a),(277,p 0x79a318a),(278,p 0x1a318a)] ?_
  decide +kernel

theorem step76010 : Forces 13 101 10 [1,6,4,0,3,0,0,8,0,5,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step35788 : Forces 13 101 9 [1,6,4,0,3,0,0,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step76005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76006⟩, True.intro⟩, step76007⟩, step76008⟩, True.intro⟩, step76009⟩, True.intro⟩, step76010⟩, True.intro⟩
  decide +kernel

theorem step35789 : Forces 13 101 9 [1,6,4,0,3,0,0,0,8,5,0,2] [] Required := by
  refine priced 9999 [(909,p 0x64c5a862d255544831468a41852082902),(227,p 0x64c5a862d25533c731458a41852082902),(1364,p 0x316b2279a318a),(227,p 0x316b2239ce)] ?_
  decide +kernel

theorem step35790 : Forces 13 101 9 [1,6,4,0,3,0,0,0,0,5,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step15982 : Forces 13 101 8 [1,6,4,0,3,0,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step35784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35785⟩, True.intro⟩, step35786⟩, step35787⟩, step35788⟩, step35789⟩, True.intro⟩, step35790⟩, True.intro⟩
  decide +kernel

theorem step7327 : Forces 13 101 7 [1,6,4,0,3,0,0,0,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step15982
  decide +kernel

theorem step7328 : Forces 13 101 7 [1,0,4,6,3,0,0,0,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb29a6418a1cc4162882),(1,p 0x64c5a8ca69a2398a18c4122082),(1,p 0x3262d44d344f18c50e1882)] ?_
  decide +kernel

theorem step15983 : Forces 13 101 8 [1,0,4,0,3,6,0,0,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f1483162882),(1,p 0xc98b5194d320e60e728d1083122082),(1,p 0x19316a269a239cc14840e1882)] ?_
  decide +kernel

theorem step15984 : Forces 13 101 8 [1,7,4,0,3,6,0,0,0,5,0,2] [] Required := by
  refine priced 10000 [(645,p 0x64c5a8cb2a92730939478c41862083102),(161,p 0x64c5a8caa890730839468c41852082902),(646,p 0x19316a2a89e39cc),(645,p 0x316b2239ce)] ?_
  decide +kernel

theorem step15985 : Forces 13 101 8 [1,0,4,7,3,6,0,0,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d46594c939841ca1ce4162882),(1,p 0x19316a329a641cc1ce5122082),(1,p 0xc98b5134d11ce60e1882)] ?_
  decide +kernel

theorem step15986 : Forces 13 101 8 [1,0,4,0,3,6,7,0,0,5,0,2] [] Required := by
  refine priced 10006 [(417,p 0x64c5a8cb2620e310614828f1c831e3882),(833,p 0x19316a2a890838b14830e1882),(417,p 0x3262d455121070e1882)] ?_
  decide +kernel

theorem step35791 : Forces 13 101 9 [1,0,4,0,3,6,0,7,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step35792 : Forces 13 101 9 [1,8,4,0,3,6,0,7,0,5,0,2] [] Required := by
  refine collision 0 2 4 6 9 ?_
  decide +kernel

theorem step35793 : Forces 13 101 9 [1,0,4,8,3,6,0,7,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step35794 : Forces 13 101 9 [1,0,4,0,3,6,8,7,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step35795 : Forces 13 101 9 [1,0,4,0,3,6,0,7,8,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step35796 : Forces 13 101 9 [1,0,4,0,3,6,0,7,0,5,8,2] [] Required := by
  refine priced 3334 [(89,p 0xc98941320e610728d1883162882),(111,p 0xc94941120e610728d1883122082),(311,p 0xc94941120e610728d14830e1882),(178,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step15987 : Forces 13 101 8 [1,0,4,0,3,6,0,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step35791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35792⟩, True.intro⟩, step35793⟩, True.intro⟩, True.intro⟩, step35794⟩, True.intro⟩, step35795⟩, True.intro⟩, step35796⟩, True.intro⟩
  decide +kernel

theorem step15988 : Forces 13 101 8 [1,0,4,0,3,6,0,0,7,5,0,2] [] Required := by
  refine priced 9998 [(561,p 0x64c5a862d265528e612728f1c831a3082),(51,p 0x64c5a862d265528e612728d1883162882),(26,p 0x64c5a862d25511ce60e728b10830e1882),(510,p 0x64c5a862d24cf1ce60e728b10830e1882),(25,p 0x19316a18b4933c739839ca10840e1882),(434,p 0xc98b5131ce70e1882)] ?_
  decide +kernel

theorem step15989 : Forces 13 101 8 [1,0,4,0,3,6,0,0,0,5,7,2] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step7329 : Forces 13 101 7 [1,0,4,0,3,6,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step15983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15984⟩, True.intro⟩, step15985⟩, True.intro⟩, True.intro⟩, step15986⟩, step15987⟩, step15988⟩, True.intro⟩, step15989⟩, True.intro⟩
  decide +kernel

theorem step15990 : Forces 13 101 8 [1,0,4,0,3,0,6,0,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f1483162882),(1,p 0xc98b5194c941c88e628d1083122082),(1,p 0x3262d44d321071e318a14840e1882)] ?_
  decide +kernel

theorem step76011 : Forces 13 101 10 [1,7,4,0,3,0,6,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step76012 : Forces 13 101 10 [1,7,4,9,3,0,6,0,0,5,0,2] [] Required := by
  refine collision 0 3 3 5 12 ?_
  decide +kernel

theorem step76013 : Forces 13 101 10 [1,7,4,0,3,9,6,0,0,5,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step136045 : Forces 13 101 11 [1,7,4,0,3,0,6,9,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step136046 : Forces 13 101 11 [1,7,4,10,3,0,6,9,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step136047 : Forces 13 101 11 [1,7,4,0,3,10,6,9,0,5,0,2] [] Required := by
  refine priced 2001 [(91,p 0x19316a326250292714930949488e41862083102),(250,p 0x3262d45494a02908),(68,p 0xc98b5094a42908)] ?_
  decide +kernel

theorem step136048 : Forces 13 101 11 [1,7,4,0,3,0,6,9,10,5,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step136049 : Forces 13 101 11 [1,7,4,0,3,0,6,9,0,5,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step76014 : Forces 13 101 10 [1,7,4,0,3,0,6,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step136045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136046⟩, True.intro⟩, step136047⟩, True.intro⟩, True.intro⟩, step136048⟩, True.intro⟩, step136049⟩, True.intro⟩
  decide +kernel

theorem step76015 : Forces 13 101 10 [1,7,4,0,3,0,6,0,9,5,0,2] [] Required := by
  refine priced 10000 [(769,p 0x3262d431692a520e44831468a41852082902),(385,p 0xc98b50c5a4a92838f1cc5162906),(384,p 0x64c5a8990838f1cc5162106),(385,p 0x19316a22420e3c73142108)] ?_
  decide +kernel

theorem step76016 : Forces 13 101 10 [1,7,4,0,3,0,6,0,0,5,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step35797 : Forces 13 101 9 [1,7,4,0,3,0,6,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step76011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76012⟩, True.intro⟩, step76013⟩, True.intro⟩, step76014⟩, step76015⟩, True.intro⟩, step76016⟩, True.intro⟩
  decide +kernel

theorem step15991 : Forces 13 101 8 [1,7,4,0,3,0,6,0,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step35797
  decide +kernel

theorem step15992 : Forces 13 101 8 [1,0,4,7,3,0,6,0,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4659250726418a1cc4162882),(1,p 0x3262d4653250722398a18c4122082),(1,p 0x19316a26990838f18c50e1882)] ?_
  decide +kernel

theorem step15993 : Forces 13 101 8 [1,0,4,0,3,7,6,0,0,5,0,2] [] Required := by
  refine priced 10006 [(417,p 0x64c5a8cb2620e310614828f1c831e3882),(833,p 0x19316a2a890838b14830e1882),(417,p 0x3262d455121070e1882)] ?_
  decide +kernel

theorem step35798 : Forces 13 101 9 [1,0,4,0,3,0,6,7,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step35799 : Forces 13 101 9 [1,8,4,0,3,0,6,7,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step35800 : Forces 13 101 9 [1,0,4,8,3,0,6,7,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step35801 : Forces 13 101 9 [1,0,4,0,3,8,6,7,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step35802 : Forces 13 101 9 [1,0,4,0,3,0,6,7,8,5,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step35803 : Forces 13 101 9 [1,0,4,0,3,0,6,7,0,5,8,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step15994 : Forces 13 101 8 [1,0,4,0,3,0,6,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step35798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35799⟩, True.intro⟩, step35800⟩, True.intro⟩, step35801⟩, True.intro⟩, True.intro⟩, step35802⟩, True.intro⟩, step35803⟩, True.intro⟩
  decide +kernel

theorem step15995 : Forces 13 101 8 [1,0,4,0,3,0,6,0,7,5,0,2] [] Required := by
  refine priced 10004 [(36,p 0x64c5a862d264c41ca94628f1c831e3882),(393,p 0x64c5a862d254a41c990628f1c83162882),(1178,p 0x64c5a862d254941c78e628b14830e1882),(107,p 0x18b58f18c50e1882)] ?_
  decide +kernel

theorem step35804 : Forces 13 101 9 [1,0,4,0,3,0,6,0,0,5,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step35805 : Forces 13 101 9 [1,8,4,0,3,0,6,0,0,5,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step35806 : Forces 13 101 9 [1,0,4,8,3,0,6,0,0,5,7,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step35807 : Forces 13 101 9 [1,0,4,0,3,8,6,0,0,5,7,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step35808 : Forces 13 101 9 [1,0,4,0,3,0,6,8,0,5,7,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step35809 : Forces 13 101 9 [1,0,4,0,3,0,6,0,8,5,7,2] [] Required := by
  refine priced 10000 [(833,p 0x4c841c88e628b14830e1882),(834,p 0x4c841c78e628b14830e1882),(833,p 0x44841c78c628b14830e1882),(2500,p 0x4210)] ?_
  decide +kernel

theorem step15996 : Forces 13 101 8 [1,0,4,0,3,0,6,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step35804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35805⟩, True.intro⟩, step35806⟩, True.intro⟩, step35807⟩, True.intro⟩, step35808⟩, step35809⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7330 : Forces 13 101 7 [1,0,4,0,3,0,6,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step15990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15991⟩, True.intro⟩, step15992⟩, True.intro⟩, step15993⟩, True.intro⟩, step15994⟩, step15995⟩, True.intro⟩, step15996⟩, True.intro⟩
  decide +kernel

theorem step15997 : Forces 13 101 8 [1,0,4,0,3,0,0,6,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f1483162882),(1,p 0xc98b51925282688e628d1083122082),(1,p 0x3262d44c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step76017 : Forces 13 101 10 [1,7,4,0,3,0,0,6,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step76018 : Forces 13 101 10 [1,7,4,9,3,0,0,6,0,5,0,2] [] Required := by
  refine collision 0 3 3 5 12 ?_
  decide +kernel

theorem step76019 : Forces 13 101 10 [1,7,4,0,3,9,0,6,0,5,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step136050 : Forces 13 101 11 [1,7,4,0,3,0,9,6,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step136051 : Forces 13 101 11 [1,7,4,10,3,0,9,6,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step136052 : Forces 13 101 11 [1,7,4,0,3,10,9,6,0,5,0,2] [] Required := by
  refine priced 100 [(3,p 0x19316a326250292714930949488e41862083102),(2,p 0x19316a2a52502527162106),(15,p 0xc98b5152528162106),(2,p 0x3262d45494a02908)] ?_
  decide +kernel

theorem step136053 : Forces 13 101 11 [1,7,4,0,3,0,9,6,10,5,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step136054 : Forces 13 101 11 [1,7,4,0,3,0,9,6,0,5,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step76020 : Forces 13 101 10 [1,7,4,0,3,0,9,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step136050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136051⟩, True.intro⟩, step136052⟩, True.intro⟩, True.intro⟩, step136053⟩, True.intro⟩, step136054⟩, True.intro⟩
  decide +kernel

theorem step76021 : Forces 13 101 10 [1,7,4,0,3,0,0,6,9,5,0,2] [] Required := by
  refine priced 10000 [(1111,p 0x3262d4316918b41544831468a41852082902),(278,p 0xc5ac89a318a),(278,p 0xc5ac79a318a),(277,p 0x79a318a),(278,p 0x1a318a)] ?_
  decide +kernel

theorem step76022 : Forces 13 101 10 [1,7,4,0,3,0,0,6,0,5,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step35810 : Forces 13 101 9 [1,7,4,0,3,0,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step76017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76018⟩, True.intro⟩, step76019⟩, step76020⟩, True.intro⟩, step76021⟩, True.intro⟩, step76022⟩, True.intro⟩
  decide +kernel

theorem step15998 : Forces 13 101 8 [1,7,4,0,3,0,0,6,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step35810
  decide +kernel

theorem step15999 : Forces 13 101 8 [1,0,4,7,3,0,0,6,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a09a6418a1cc4162882),(1,p 0x3262d46494a09a2398a18c4122082),(1,p 0x19316a264a5044f18c50e1882)] ?_
  decide +kernel

theorem step35811 : Forces 13 101 9 [1,0,4,0,3,7,0,6,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step35812 : Forces 13 101 9 [1,8,4,0,3,7,0,6,0,5,0,2] [] Required := by
  refine priced 10004 [(488,p 0x3262d464c4a0a94730939478c41862083102),(366,p 0x3262d464c4a0990730839468c41852082902),(366,p 0x18b5894a439ce),(1219,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step35813 : Forces 13 101 9 [1,0,4,8,3,7,0,6,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step35814 : Forces 13 101 9 [1,0,4,0,3,7,8,6,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step35815 : Forces 13 101 9 [1,0,4,0,3,7,0,6,8,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step35816 : Forces 13 101 9 [1,0,4,0,3,7,0,6,0,5,8,2] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step16000 : Forces 13 101 8 [1,0,4,0,3,7,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step35811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35812⟩, True.intro⟩, step35813⟩, True.intro⟩, True.intro⟩, step35814⟩, True.intro⟩, step35815⟩, True.intro⟩, step35816⟩, True.intro⟩
  decide +kernel

theorem step35817 : Forces 13 101 9 [1,0,4,0,3,0,7,6,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step35818 : Forces 13 101 9 [1,8,4,0,3,0,7,6,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step35819 : Forces 13 101 9 [1,0,4,8,3,0,7,6,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step35820 : Forces 13 101 9 [1,0,4,0,3,8,7,6,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step35821 : Forces 13 101 9 [1,0,4,0,3,0,7,6,8,5,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step35822 : Forces 13 101 9 [1,0,4,0,3,0,7,6,0,5,8,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step16001 : Forces 13 101 8 [1,0,4,0,3,0,7,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step35817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35818⟩, True.intro⟩, step35819⟩, True.intro⟩, step35820⟩, True.intro⟩, True.intro⟩, step35821⟩, True.intro⟩, step35822⟩, True.intro⟩
  decide +kernel

theorem step16002 : Forces 13 101 8 [1,0,4,0,3,0,0,6,7,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a862d231682ea92629120831a3082),(104,p 0x64c5a862d231682ea92628f1c831a3082),(48,p 0x64c5a862d231682ea90628f1c831a3082),(19,p 0x64c5a862d231682e890628f1c83162882),(200,p 0x64c5a862d231682e890628d1883162882),(200,p 0x64c5a862d231682a890628d1883162882),(19,p 0x64c5a862d22d682a890628d1883162882),(19,p 0x64c5a862d22d682288e628d1483162882),(57,p 0x64c5a862d22d682288e628b1483122082),(38,p 0x3262d431692288e628b1483122082),(19,p 0x19316a2288c628b1483122082),(915,p 0x19316a2278c628910830e1882)] ?_
  decide +kernel

theorem step35823 : Forces 13 101 9 [1,0,4,0,3,0,0,6,0,5,7,2] [8] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step35824 : Forces 13 101 9 [1,8,4,0,3,0,0,6,0,5,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step35825 : Forces 13 101 9 [1,0,4,8,3,0,0,6,0,5,7,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step136055 : Forces 13 101 11 [1,0,4,0,3,8,0,6,0,5,7,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step136056 : Forces 13 101 11 [1,10,4,0,3,8,0,6,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step136057 : Forces 13 101 11 [1,0,4,10,3,8,0,6,0,5,7,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step136058 : Forces 13 101 11 [1,0,4,0,3,8,10,6,0,5,7,2] [] Required := by
  refine priced 10000 [(333,p 0xc94940d1883122082),(1334,p 0xc92940b14830e1882),(666,p 0x14948b10830e1882)] ?_
  decide +kernel

theorem step136059 : Forces 13 101 11 [1,0,4,0,3,8,0,6,10,5,7,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step76023 : Forces 13 101 10 [1,0,4,0,3,8,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step136055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136056⟩, True.intro⟩, step136057⟩, True.intro⟩, True.intro⟩, step136058⟩, True.intro⟩, step136059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35826 : Forces 13 101 9 [1,0,4,0,3,8,0,6,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step76023
  decide +kernel

theorem step35827 : Forces 13 101 9 [1,0,4,0,3,0,8,6,0,5,7,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step35828 : Forces 13 101 9 [1,0,4,0,3,0,0,6,8,5,7,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step16003 : Forces 13 101 8 [1,0,4,0,3,0,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step35823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35824⟩, True.intro⟩, step35825⟩, True.intro⟩, step35826⟩, step35827⟩, True.intro⟩, step35828⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7331 : Forces 13 101 7 [1,0,4,0,3,0,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step15997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15998⟩, True.intro⟩, step15999⟩, True.intro⟩, step16000⟩, step16001⟩, True.intro⟩, step16002⟩, True.intro⟩, step16003⟩, True.intro⟩
  decide +kernel

theorem step7332 : Forces 13 101 7 [1,0,4,0,3,0,0,0,6,5,0,2] [] Required := by
  refine priced 10002 [(131,p 0xc98b50c5a4caea94628f1c831a3082),(185,p 0xc98b50c5a4caaa92628f1c831a3082),(703,p 0xc98b50c5a4aa678e628b1483122082),(453,p 0xc98b50c5a4aa278e628b10830e1882),(101,p 0x18b5933cf18c50e1882),(102,p 0x18b5913cd18c50e1882)] ?_
  decide +kernel

theorem step16004 : Forces 13 101 8 [1,0,4,0,3,0,0,0,0,5,6,2] [7] Required := by
  refine priced 18 [(1,p 0x32ca6990628f1483162882),(1,p 0x329a688e628d1083122082),(1,p 0x9a689e318a14840e1882)] ?_
  decide +kernel

theorem step16005 : Forces 13 101 8 [1,7,4,0,3,0,0,0,0,5,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step16006 : Forces 13 101 8 [1,0,4,7,3,0,0,0,0,5,6,2] [] Required := by
  refine collision 2 4 9 11 11 ?_
  decide +kernel

theorem step16007 : Forces 13 101 8 [1,0,4,0,3,7,0,0,0,5,6,2] [] Required := by
  refine priced 40 [(1,p 0x1965320e610728d1883162882),(3,p 0x1955120e610728d18830e1882),(2,p 0x194d120e610728d18830e1882),(3,p 0x4d11ce70e1882)] ?_
  decide +kernel

theorem step76024 : Forces 13 101 10 [1,0,4,0,3,0,7,0,0,5,6,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step76025 : Forces 13 101 10 [1,9,4,0,3,0,7,0,0,5,6,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step76026 : Forces 13 101 10 [1,0,4,9,3,0,7,0,0,5,6,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step76027 : Forces 13 101 10 [1,0,4,0,3,9,7,0,0,5,6,2] [] Required := by
  refine priced 20 [(1,p 0xca6420e210610828d14830e1882),(1,p 0xca6420e210610828b14830e1882),(1,p 0xba6420e210610828b14830e1882),(1,p 0x2e990838b14830e1882),(1,p 0x2a890838b10830e1882)] ?_
  decide +kernel

theorem step136060 : Forces 13 101 11 [1,0,4,0,3,0,7,9,0,5,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step136061 : Forces 13 101 11 [1,10,4,0,3,0,7,9,0,5,6,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step136062 : Forces 13 101 11 [1,0,4,10,3,0,7,9,0,5,6,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step136063 : Forces 13 101 11 [1,0,4,0,3,10,7,9,0,5,6,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step136064 : Forces 13 101 11 [1,0,4,0,3,0,7,9,10,5,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step76028 : Forces 13 101 10 [1,0,4,0,3,0,7,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step136060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136061⟩, True.intro⟩, step136062⟩, True.intro⟩, step136063⟩, True.intro⟩, True.intro⟩, step136064⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76029 : Forces 13 101 10 [1,0,4,0,3,0,7,0,9,5,6,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step35829 : Forces 13 101 9 [1,0,4,0,3,0,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step76024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76025⟩, True.intro⟩, step76026⟩, True.intro⟩, step76027⟩, True.intro⟩, step76028⟩, step76029⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16008 : Forces 13 101 8 [1,0,4,0,3,0,7,0,0,5,6,2] [] Required := by
  refine advance 10 12 ?_ step35829
  decide +kernel

theorem step76030 : Forces 13 101 10 [1,0,4,0,3,0,0,7,0,5,6,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step76031 : Forces 13 101 10 [1,9,4,0,3,0,0,7,0,5,6,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step76032 : Forces 13 101 10 [1,0,4,9,3,0,0,7,0,5,6,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step136065 : Forces 13 101 11 [1,0,4,0,3,9,0,7,0,5,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step136066 : Forces 13 101 11 [1,10,4,0,3,9,0,7,0,5,6,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step136067 : Forces 13 101 11 [1,0,4,10,3,9,0,7,0,5,6,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step136068 : Forces 13 101 11 [1,0,4,0,3,9,10,7,0,5,6,2] [] Required := by
  refine priced 10004 [(455,p 0x19312814938d1883122082),(909,p 0xa92940b14830e1882),(909,p 0xa92940b10830e1882)] ?_
  decide +kernel

theorem step136069 : Forces 13 101 11 [1,0,4,0,3,9,0,7,10,5,6,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step76033 : Forces 13 101 10 [1,0,4,0,3,9,0,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step136065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136066⟩, True.intro⟩, step136067⟩, True.intro⟩, True.intro⟩, step136068⟩, True.intro⟩, step136069⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136070 : Forces 13 101 11 [1,0,4,0,3,0,9,7,0,5,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step136071 : Forces 13 101 11 [1,10,4,0,3,0,9,7,0,5,6,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step136072 : Forces 13 101 11 [1,0,4,10,3,0,9,7,0,5,6,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step136073 : Forces 13 101 11 [1,0,4,0,3,10,9,7,0,5,6,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step136074 : Forces 13 101 11 [1,0,4,0,3,0,9,7,10,5,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step76034 : Forces 13 101 10 [1,0,4,0,3,0,9,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step136070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136071⟩, True.intro⟩, step136072⟩, True.intro⟩, step136073⟩, True.intro⟩, True.intro⟩, step136074⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76035 : Forces 13 101 10 [1,0,4,0,3,0,0,7,9,5,6,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step35830 : Forces 13 101 9 [1,0,4,0,3,0,0,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step76030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76031⟩, True.intro⟩, step76032⟩, True.intro⟩, step76033⟩, step76034⟩, True.intro⟩, step76035⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16009 : Forces 13 101 8 [1,0,4,0,3,0,0,7,0,5,6,2] [] Required := by
  refine advance 10 12 ?_ step35830
  decide +kernel

theorem step16010 : Forces 13 101 8 [1,0,4,0,3,0,0,0,7,5,6,2] [] Required := by
  refine priced 4 [(1,p 0x9a278c628b14830e1882),(1,p 0x89e318c)] ?_
  decide +kernel

theorem step7333 : Forces 13 101 7 [1,0,4,0,3,0,0,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step16004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16005⟩, True.intro⟩, step16006⟩, True.intro⟩, step16007⟩, step16008⟩, step16009⟩, step16010⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2923 : Forces 13 101 6 [1,0,4,0,3,0,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step7326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7327⟩, True.intro⟩, step7328⟩, True.intro⟩, step7329⟩, step7330⟩, step7331⟩, step7332⟩, True.intro⟩, step7333⟩, True.intro⟩
  decide +kernel

theorem step7334 : Forces 13 101 7 [1,0,4,0,3,0,0,0,0,0,5,2] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f1483162882),(1,p 0xcb29a688e628d1083122082),(1,p 0x329a689e318a14840e1882)] ?_
  decide +kernel

theorem step7335 : Forces 13 101 7 [1,6,4,0,3,0,0,0,0,0,5,2] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step7336 : Forces 13 101 7 [1,0,4,6,3,0,0,0,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32cb29a6418a1cc4162882),(1,p 0x32ca69a2398a18c4122082),(1,p 0x194d344f18c50e1882)] ?_
  decide +kernel

end Pure13L101
