import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9699 : Forces 13 101 7 [2,0,5,0,1,0,0,0,0,0,4,3] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f1483162882),(1,p 0xcb29a688e628d1083122082),(1,p 0x329a689e318a14840e1882)] ?_
  decide +kernel

theorem step9700 : Forces 13 101 7 [2,6,5,0,1,0,0,0,0,0,4,3] [] Required := by
  refine priced 9 [(1,p 0x65955344831468a41852082902),(1,p 0x2a9a279a318a),(1,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step9701 : Forces 13 101 7 [2,0,5,6,1,0,0,0,0,0,4,3] [] Required := by
  refine collision 3 5 10 12 7 ?_
  decide +kernel

theorem step9702 : Forces 13 101 7 [2,0,5,0,1,6,0,0,0,0,4,3] [] Required := by
  refine collision 4 6 10 12 7 ?_
  decide +kernel

theorem step48340 : Forces 13 101 9 [2,0,5,0,1,0,6,0,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step98735 : Forces 13 101 10 [2,8,5,0,1,0,6,0,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step98736 : Forces 13 101 10 [2,8,5,9,1,0,6,0,0,0,4,3] [] Required := by
  refine collision 0 2 3 5 10 ?_
  decide +kernel

theorem step98737 : Forces 13 101 10 [2,8,5,0,1,9,6,0,0,0,4,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step98738 : Forces 13 101 10 [2,8,5,0,1,0,6,9,0,0,4,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step252031 : Forces 13 101 12 [2,8,5,0,1,0,6,0,9,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step252032 : Forces 13 101 12 [2,8,5,11,1,0,6,0,9,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step252033 : Forces 13 101 12 [2,8,5,0,1,11,6,0,9,0,4,3] [] Required := by
  refine priced 9997 [(333,p 0xc98a499290712830941478e41862083102),(667,p 0xc94a4932107162906),(1333,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step252034 : Forces 13 101 12 [2,8,5,0,1,0,6,11,9,0,4,3] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e4c931478c41852082902)] ?_
  decide +kernel

theorem step252035 : Forces 13 101 12 [2,8,5,0,1,0,6,0,9,11,4,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step164818 : Forces 13 101 11 [2,8,5,0,1,0,6,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step252031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252032⟩, True.intro⟩, step252033⟩, True.intro⟩, step252034⟩, True.intro⟩, step252035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98739 : Forces 13 101 10 [2,8,5,0,1,0,6,0,9,0,4,3] [] Required := by
  refine advance 0 2 ?_ step164818
  decide +kernel

theorem step98740 : Forces 13 101 10 [2,8,5,0,1,0,6,0,0,9,4,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step48341 : Forces 13 101 9 [2,8,5,0,1,0,6,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step98735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98736⟩, True.intro⟩, step98737⟩, True.intro⟩, step98738⟩, step98739⟩, step98740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48342 : Forces 13 101 9 [2,0,5,8,1,0,6,0,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x19659250726418a1cc4162882),(1,p 0x19653250722398a18c4122082),(1,p 0xca6990838f18c50e1882)] ?_
  decide +kernel

theorem step48343 : Forces 13 101 9 [2,0,5,0,1,8,6,0,0,0,4,3] [] Required := by
  refine priced 10000 [(510,p 0x32cb2520e250612828f1c831a3082),(204,p 0x19653210710830b14830e1882),(204,p 0xcb2990838910830e1882),(817,p 0xca6990838910830e1882)] ?_
  decide +kernel

theorem step98741 : Forces 13 101 10 [2,0,5,0,1,0,6,8,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step98742 : Forces 13 101 10 [2,9,5,0,1,0,6,8,0,0,4,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step98743 : Forces 13 101 10 [2,0,5,9,1,0,6,8,0,0,4,3] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step98744 : Forces 13 101 10 [2,0,5,0,1,9,6,8,0,0,4,3] [] Required := by
  refine priced 10005 [(417,p 0x1964c4a0624e2d2612929120831a3082),(139,p 0x653252812938b1483122082),(416,p 0x653252812938b10830e1882),(139,p 0x32992940b10830e1882),(139,p 0xca64a5014840e1882),(556,p 0xca64a5010840e1882)] ?_
  decide +kernel

theorem step98745 : Forces 13 101 10 [2,0,5,0,1,0,6,8,9,0,4,3] [] Required := by
  refine priced 9998 [(556,p 0x19314918a40c51c992628f1c831a2882),(277,p 0x19314918a40c51c992628d1883162882)] ?_
  decide +kernel

theorem step98746 : Forces 13 101 10 [2,0,5,0,1,0,6,8,0,9,4,3] [] Required := by
  refine priced 10000 [(370,p 0xc98940b49c890628f1883162882),(371,p 0xc94940949c890628b14830e1882),(1111,p 0x5494a078e628b14830e1882)] ?_
  decide +kernel

theorem step48344 : Forces 13 101 9 [2,0,5,0,1,0,6,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step98741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step98742⟩, True.intro⟩, step98743⟩, True.intro⟩, step98744⟩, True.intro⟩, True.intro⟩, step98745⟩, step98746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48345 : Forces 13 101 9 [2,0,5,0,1,0,6,0,8,0,4,3] [] Required := by
  refine priced 20 [(1,p 0x32629264a41c992628f1c83162882),(2,p 0x325a924c941c78e628b14830e1882)] ?_
  decide +kernel

theorem step48346 : Forces 13 101 9 [2,0,5,0,1,0,6,0,0,8,4,3] [] Required := by
  refine priced 10000 [(833,p 0x194c941c78e628b14830e1882),(1667,p 0x154c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step21163 : Forces 13 101 8 [2,0,5,0,1,0,6,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step48340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step48341⟩, True.intro⟩, step48342⟩, True.intro⟩, step48343⟩, True.intro⟩, step48344⟩, step48345⟩, step48346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9703 : Forces 13 101 7 [2,0,5,0,1,0,6,0,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step21163
  decide +kernel

theorem step48347 : Forces 13 101 9 [2,0,5,0,1,0,0,6,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step98747 : Forces 13 101 10 [2,8,5,0,1,0,0,6,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step98748 : Forces 13 101 10 [2,8,5,9,1,0,0,6,0,0,4,3] [] Required := by
  refine collision 0 2 3 5 10 ?_
  decide +kernel

theorem step98749 : Forces 13 101 10 [2,8,5,0,1,9,0,6,0,0,4,3] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step98750 : Forces 13 101 10 [2,8,5,0,1,0,9,6,0,0,4,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step98751 : Forces 13 101 10 [2,8,5,0,1,0,0,6,9,0,4,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step98752 : Forces 13 101 10 [2,8,5,0,1,0,0,6,0,9,4,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step48348 : Forces 13 101 9 [2,8,5,0,1,0,0,6,0,0,4,3] [] Required := by
  refine splitGap ?_ step98747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98748⟩, True.intro⟩, step98749⟩, step98750⟩, True.intro⟩, step98751⟩, step98752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48349 : Forces 13 101 9 [2,0,5,8,1,0,0,6,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a09a6418a1cc4162882),(1,p 0x196494a09a2398a18c4122082),(1,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step48350 : Forces 13 101 9 [2,0,5,0,1,8,0,6,0,0,4,3] [] Required := by
  refine priced 10001 [(323,p 0x32c98941524e612728f18831a2882),(161,p 0x32c98941524e612728d1883162882),(322,p 0x32c98941320e610728d1883162882),(646,p 0xca64a5044739839ca14840e1882),(322,p 0x294a0a1082)] ?_
  decide +kernel

theorem step98753 : Forces 13 101 10 [2,0,5,0,1,0,8,6,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step98754 : Forces 13 101 10 [2,9,5,0,1,0,8,6,0,0,4,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step98755 : Forces 13 101 10 [2,0,5,9,1,0,8,6,0,0,4,3] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step98756 : Forces 13 101 10 [2,0,5,0,1,9,8,6,0,0,4,3] [] Required := by
  refine priced 10005 [(417,p 0x1964c4a0624e2d2612929120831a3082),(139,p 0x653252812938b1483122082),(416,p 0x653252812938b10830e1882),(139,p 0x32992940b10830e1882),(139,p 0xca64a5014840e1882),(556,p 0xca64a5010840e1882)] ?_
  decide +kernel

theorem step98757 : Forces 13 101 10 [2,0,5,0,1,0,8,6,9,0,4,3] [] Required := by
  refine priced 9998 [(556,p 0x19314918a40c51c992628f1c831a2882),(277,p 0x19314918a40c51c992628d1883162882)] ?_
  decide +kernel

theorem step98758 : Forces 13 101 10 [2,0,5,0,1,0,8,6,0,9,4,3] [] Required := by
  refine priced 10000 [(833,p 0xc98940a49c890628d1883162882),(834,p 0x1325281e398a14840e1882)] ?_
  decide +kernel

theorem step48351 : Forces 13 101 9 [2,0,5,0,1,0,8,6,0,0,4,3] [] Required := by
  refine splitGap ?_ step98753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step98754⟩, True.intro⟩, step98755⟩, True.intro⟩, step98756⟩, True.intro⟩, True.intro⟩, step98757⟩, step98758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48352 : Forces 13 101 9 [2,0,5,0,1,0,0,6,8,0,4,3] [] Required := by
  refine priced 10003 [(208,p 0x326292314832992628d1883162882),(417,p 0x32629231482a992628d1883162882),(417,p 0x3262922d4826990628d1883162082)] ?_
  decide +kernel

theorem step48353 : Forces 13 101 9 [2,0,5,0,1,0,0,6,0,8,4,3] [] Required := by
  refine priced 10000 [(833,p 0x1931282a890628d1883162882),(417,p 0x1525282288e628b14830e1882),(417,p 0x4a5244f18c50e1882)] ?_
  decide +kernel

theorem step21164 : Forces 13 101 8 [2,0,5,0,1,0,0,6,0,0,4,3] [] Required := by
  refine splitGap ?_ step48347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step48348⟩, True.intro⟩, step48349⟩, True.intro⟩, step48350⟩, step48351⟩, True.intro⟩, step48352⟩, step48353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9704 : Forces 13 101 7 [2,0,5,0,1,0,0,6,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step21164
  decide +kernel

theorem step9705 : Forces 13 101 7 [2,0,5,0,1,0,0,0,6,0,4,3] [] Required := by
  refine priced 10001 [(313,p 0x64c524caa992628f18831a3082),(312,p 0x64c524caa992628f1883162882),(625,p 0x64c5249a678e628b14830e1882),(1875,p 0x1084)] ?_
  decide +kernel

theorem step9706 : Forces 13 101 7 [2,0,5,0,1,0,0,0,0,6,4,3] [] Required := by
  refine priced 10001 [(291,p 0x32caa890628d1883162882),(290,p 0x32ca6890628d1483162882),(291,p 0x32aa6890628d14830e1882),(349,p 0x329a278e628b14830e1882),(407,p 0x268a278e628b14830e1882),(291,p 0x4d144d18c50e1882)] ?_
  decide +kernel

theorem step3803 : Forces 13 101 6 [2,0,5,0,1,0,0,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step9699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9700⟩, True.intro⟩, step9701⟩, True.intro⟩, step9702⟩, step9703⟩, step9704⟩, step9705⟩, step9706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3804 : Forces 13 101 6 [2,0,0,5,1,0,0,0,0,0,4,3] [] Required := by
  refine priced 9998 [(441,p 0xcb2caa89062883106962882),(294,p 0xcb2ca689062873106962882),(294,p 0xcb2aa689062873105962882),(442,p 0x5d344f18c60a1082),(147,p 0x12948f18c60a1082),(294,p 0x4a521ce70a1082)] ?_
  decide +kernel

theorem step3805 : Forces 13 101 6 [2,0,0,0,1,5,0,0,0,0,4,3] [] Required := by
  refine priced 10000 [(612,p 0xcb2caa49cc24e51e69a3082),(408,p 0xcae9a239cc1ce51a38e1882),(409,p 0xca69a239cc1ce51638e1882),(204,p 0x194c842038a1082),(102,p 0xa1082)] ?_
  decide +kernel

theorem step9707 : Forces 13 101 7 [2,0,0,0,1,0,5,0,0,0,4,3] [6] Required := by
  refine priced 18 [(1,p 0xcb2c92839320c51e5962882),(1,p 0xcb299283911cc51a4922082),(1,p 0xca6990838f18c51638e1882)] ?_
  decide +kernel

theorem step98759 : Forces 13 101 10 [2,6,0,0,1,0,5,0,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step164819 : Forces 13 101 11 [2,6,9,0,1,0,5,0,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step164820 : Forces 13 101 11 [2,6,9,10,1,0,5,0,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step164821 : Forces 13 101 11 [2,6,9,0,1,10,5,0,0,0,4,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step164822 : Forces 13 101 11 [2,6,9,0,1,0,5,10,0,0,4,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step252036 : Forces 13 101 12 [2,6,9,0,1,0,5,0,10,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step252037 : Forces 13 101 12 [2,6,9,11,1,0,5,0,10,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step252038 : Forces 13 101 12 [2,6,9,0,1,11,5,0,10,0,4,3] [] Required := by
  refine collision 0 3 4 7 17 ?_
  decide +kernel

theorem step348296 : Forces 13 101 13 [2,6,9,0,1,0,5,11,10,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step348297 : Forces 13 101 13 [2,6,9,12,1,0,5,11,10,0,4,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step348298 : Forces 13 101 13 [2,6,9,0,1,12,5,11,10,0,4,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step348299 : Forces 13 101 13 [2,6,9,0,1,0,5,11,10,12,4,3] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step252039 : Forces 13 101 12 [2,6,9,0,1,0,5,11,10,0,4,3] [] Required := by
  refine splitGap ?_ step348296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348297⟩, True.intro⟩, step348298⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252040 : Forces 13 101 12 [2,6,9,0,1,0,5,0,10,11,4,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step164823 : Forces 13 101 11 [2,6,9,0,1,0,5,0,10,0,4,3] [] Required := by
  refine splitGap ?_ step252036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252037⟩, True.intro⟩, step252038⟩, True.intro⟩, step252039⟩, True.intro⟩, step252040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164824 : Forces 13 101 11 [2,6,9,0,1,0,5,0,0,10,4,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step98760 : Forces 13 101 10 [2,6,9,0,1,0,5,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step164819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step164820⟩, True.intro⟩, step164821⟩, True.intro⟩, step164822⟩, step164823⟩, step164824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98761 : Forces 13 101 10 [2,6,0,9,1,0,5,0,0,0,4,3] [] Required := by
  refine priced 10002 [(149,p 0x32cb2620e4c931441883c618830c2),(150,p 0x32cb2520e44831439882c518828c2),(746,p 0x32cae4a0e44831439882c518828c2),(298,p 0x5d321081a318a),(150,p 0x2a4a52)] ?_
  decide +kernel

theorem step98762 : Forces 13 101 10 [2,6,0,0,1,9,5,0,0,0,4,3] [] Required := by
  refine priced 9999 [(222,p 0x32ca64a0e210610828f34518828c2),(889,p 0x32ca64a0e210610828f2c318818c2),(1111,p 0xca6990838b1c318818c2),(1111,p 0x4a52)] ?_
  decide +kernel

theorem step164825 : Forces 13 101 11 [2,6,0,0,1,0,5,9,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step252041 : Forces 13 101 12 [2,6,10,0,1,0,5,9,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step252042 : Forces 13 101 12 [2,6,10,11,1,0,5,9,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step252043 : Forces 13 101 12 [2,6,10,0,1,11,5,9,0,0,4,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step252044 : Forces 13 101 12 [2,6,10,0,1,0,5,9,11,0,4,3] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e4c931478c41852082902)] ?_
  decide +kernel

theorem step252045 : Forces 13 101 12 [2,6,10,0,1,0,5,9,0,11,4,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step164826 : Forces 13 101 11 [2,6,10,0,1,0,5,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step252041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252042⟩, True.intro⟩, step252043⟩, True.intro⟩, True.intro⟩, step252044⟩, step252045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164827 : Forces 13 101 11 [2,6,0,10,1,0,5,9,0,0,4,3] [] Required := by
  refine priced 10001 [(556,p 0x1964c4a0524e4c831441882c518828c2),(555,p 0x1964a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step164828 : Forces 13 101 11 [2,6,0,0,1,10,5,9,0,0,4,3] [] Required := by
  refine priced 9999 [(196,p 0x1964c4a0624e292612929134618828c2),(392,p 0x1964c4a0524e252612929134618828c2),(1177,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step164829 : Forces 13 101 11 [2,6,0,0,1,0,5,9,10,0,4,3] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992628f34618828c2)] ?_
  decide +kernel

theorem step164830 : Forces 13 101 11 [2,6,0,0,1,0,5,9,0,10,4,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step98763 : Forces 13 101 10 [2,6,0,0,1,0,5,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step164825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164826⟩, step164827⟩, True.intro⟩, step164828⟩, True.intro⟩, True.intro⟩, step164829⟩, step164830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164831 : Forces 13 101 11 [2,6,0,0,1,0,5,0,9,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step252046 : Forces 13 101 12 [2,6,10,0,1,0,5,0,9,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step252047 : Forces 13 101 12 [2,6,10,11,1,0,5,0,9,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step252048 : Forces 13 101 12 [2,6,10,0,1,11,5,0,9,0,4,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step252049 : Forces 13 101 12 [2,6,10,0,1,0,5,11,9,0,4,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step252050 : Forces 13 101 12 [2,6,10,0,1,0,5,0,9,11,4,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step164832 : Forces 13 101 11 [2,6,10,0,1,0,5,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step252046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252047⟩, True.intro⟩, step252048⟩, True.intro⟩, step252049⟩, True.intro⟩, step252050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164833 : Forces 13 101 11 [2,6,0,10,1,0,5,0,9,0,4,3] [] Required := by
  refine priced 9997 [(357,p 0x193149325a0e4c9314418834518828c2),(714,p 0x1931492a4a0e44831439882c518828c2),(1072,p 0x5294)] ?_
  decide +kernel

theorem step164834 : Forces 13 101 11 [2,6,0,0,1,10,5,0,9,0,4,3] [] Required := by
  refine priced 10000 [(333,p 0x19314932620e25061282913c718838c2),(67,p 0x193149264a0e210610828f34518828c2),(267,p 0x193149264a0e210610828f2c318818c2),(1000,p 0x64a524990838b1c318818c2)] ?_
  decide +kernel

theorem step164835 : Forces 13 101 11 [2,6,0,0,1,0,5,10,9,0,4,3] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992628f34618828c2)] ?_
  decide +kernel

theorem step164836 : Forces 13 101 11 [2,6,0,0,1,0,5,0,9,10,4,3] [] Required := by
  refine priced 10000 [(588,p 0x64a41c890628f2c518828c2),(588,p 0x4c941c78e628d2c318818c2),(589,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step98764 : Forces 13 101 10 [2,6,0,0,1,0,5,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step164831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164832⟩, step164833⟩, True.intro⟩, step164834⟩, True.intro⟩, step164835⟩, True.intro⟩, step164836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164837 : Forces 13 101 11 [2,6,0,0,1,0,5,0,0,9,4,3] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step164838 : Forces 13 101 11 [2,6,10,0,1,0,5,0,0,9,4,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step164839 : Forces 13 101 11 [2,6,0,10,1,0,5,0,0,9,4,3] [] Required := by
  refine priced 10002 [(1000,p 0xcae520e44831439882c518828c2),(143,p 0xca6420e3c731439882c318818c2),(286,p 0x9a2420e3c731418c6)] ?_
  decide +kernel

theorem step164840 : Forces 13 101 11 [2,6,0,0,1,10,5,0,0,9,4,3] [] Required := by
  refine collision 4 7 9 12 16 ?_
  decide +kernel

theorem step252051 : Forces 13 101 12 [2,6,0,0,1,0,5,10,0,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step348300 : Forces 13 101 13 [2,6,11,0,1,0,5,10,0,9,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step348301 : Forces 13 101 13 [2,6,11,12,1,0,5,10,0,9,4,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step348302 : Forces 13 101 13 [2,6,11,0,1,12,5,10,0,9,4,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step348303 : Forces 13 101 13 [2,6,11,0,1,0,5,10,12,9,4,3] [] Required := by
  refine priced 11 [(1,p 0x4c931478c41852082902)] ?_
  decide +kernel

theorem step252052 : Forces 13 101 12 [2,6,11,0,1,0,5,10,0,9,4,3] [] Required := by
  refine splitGap ?_ step348300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348301⟩, True.intro⟩, step348302⟩, True.intro⟩, True.intro⟩, step348303⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252053 : Forces 13 101 12 [2,6,0,11,1,0,5,10,0,9,4,3] [] Required := by
  refine priced 10003 [(526,p 0x64c4a0524e44831441882c518828c2),(527,p 0x64b4a04a4e44831439882c518828c2),(526,p 0x4a5234631418c6)] ?_
  decide +kernel

theorem step252054 : Forces 13 101 12 [2,6,0,0,1,11,5,10,0,9,4,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step252055 : Forces 13 101 12 [2,6,0,0,1,0,5,10,11,9,4,3] [] Required := by
  refine priced 10002 [(75,p 0x990628f34518828c2),(373,p 0x990628f2c518828c2),(74,p 0x890628f2c518828c2),(299,p 0x890628d2c518828c2),(75,p 0x890628d2c518818c2),(149,p 0x78e628d1c318818c2),(373,p 0x78e628b1c318818c2),(149,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step164841 : Forces 13 101 11 [2,6,0,0,1,0,5,10,0,9,4,3] [] Required := by
  refine splitGap ?_ step252051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252052⟩, step252053⟩, True.intro⟩, step252054⟩, True.intro⟩, True.intro⟩, step252055⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164842 : Forces 13 101 11 [2,6,0,0,1,0,5,0,10,9,4,3] [] Required := by
  refine priced 10000 [(588,p 0x64a41c890628f2c518828c2),(588,p 0x4c941c78e628d2c318818c2),(589,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step98765 : Forces 13 101 10 [2,6,0,0,1,0,5,0,0,9,4,3] [] Required := by
  refine splitGap ?_ step164837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164838⟩, step164839⟩, True.intro⟩, step164840⟩, True.intro⟩, step164841⟩, step164842⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48354 : Forces 13 101 9 [2,6,0,0,1,0,5,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step98759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98760⟩, step98761⟩, True.intro⟩, step98762⟩, True.intro⟩, step98763⟩, step98764⟩, step98765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21165 : Forces 13 101 8 [2,6,0,0,1,0,5,0,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step48354
  decide +kernel

theorem step9708 : Forces 13 101 7 [2,6,0,0,1,0,5,0,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step21165
  decide +kernel

theorem step48355 : Forces 13 101 9 [2,0,6,0,1,0,5,0,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step98766 : Forces 13 101 10 [2,8,6,0,1,0,5,0,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step98767 : Forces 13 101 10 [2,8,6,9,1,0,5,0,0,0,4,3] [] Required := by
  refine collision 0 2 3 5 10 ?_
  decide +kernel

theorem step98768 : Forces 13 101 10 [2,8,6,0,1,9,5,0,0,0,4,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step98769 : Forces 13 101 10 [2,8,6,0,1,0,5,9,0,0,4,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step252056 : Forces 13 101 12 [2,8,6,0,1,0,5,0,9,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step252057 : Forces 13 101 12 [2,8,6,11,1,0,5,0,9,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step252058 : Forces 13 101 12 [2,8,6,0,1,11,5,0,9,0,4,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step252059 : Forces 13 101 12 [2,8,6,0,1,0,5,11,9,0,4,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step252060 : Forces 13 101 12 [2,8,6,0,1,0,5,0,9,11,4,3] [] Required := by
  refine priced 8 [(1,p 0xa92838f1cc5162906),(1,p 0x990838f1cc5162906)] ?_
  decide +kernel

theorem step164843 : Forces 13 101 11 [2,8,6,0,1,0,5,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step252056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252057⟩, True.intro⟩, step252058⟩, True.intro⟩, step252059⟩, True.intro⟩, step252060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98770 : Forces 13 101 10 [2,8,6,0,1,0,5,0,9,0,4,3] [] Required := by
  refine advance 0 2 ?_ step164843
  decide +kernel

theorem step98771 : Forces 13 101 10 [2,8,6,0,1,0,5,0,0,9,4,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step48356 : Forces 13 101 9 [2,8,6,0,1,0,5,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step98766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98767⟩, True.intro⟩, step98768⟩, True.intro⟩, step98769⟩, step98770⟩, step98771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48357 : Forces 13 101 9 [2,0,6,8,1,0,5,0,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x19659250726418a1cc4162882),(1,p 0x19653250722398a18c4122082),(1,p 0xca6990838f18c50e1882)] ?_
  decide +kernel

theorem step48358 : Forces 13 101 9 [2,0,6,0,1,8,5,0,0,0,4,3] [] Required := by
  refine priced 10001 [(366,p 0x32cb2520e250612828f1c831a3082),(610,p 0x19653250710830b14830e1882),(487,p 0x19553210710830b14830e1882),(122,p 0xca6890838b14830e1882),(366,p 0x55321080e1882)] ?_
  decide +kernel

theorem step98772 : Forces 13 101 10 [2,0,6,0,1,0,5,8,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step164844 : Forces 13 101 11 [2,9,6,0,1,0,5,8,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step164845 : Forces 13 101 11 [2,9,6,10,1,0,5,8,0,0,4,3] [] Required := by
  refine collision 0 2 3 5 11 ?_
  decide +kernel

theorem step164846 : Forces 13 101 11 [2,9,6,0,1,10,5,8,0,0,4,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step164847 : Forces 13 101 11 [2,9,6,0,1,0,5,8,10,0,4,3] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520528e4c931478c41852082902),(1,p 0xc98a48c520528e4c931468a41852082902)] ?_
  decide +kernel

theorem step164848 : Forces 13 101 11 [2,9,6,0,1,0,5,8,0,10,4,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step98773 : Forces 13 101 10 [2,9,6,0,1,0,5,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step164844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step164845⟩, True.intro⟩, step164846⟩, True.intro⟩, True.intro⟩, step164847⟩, step164848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98774 : Forces 13 101 10 [2,0,6,9,1,0,5,8,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step98775 : Forces 13 101 10 [2,0,6,0,1,9,5,8,0,0,4,3] [] Required := by
  refine priced 10005 [(417,p 0x1964c4a0624e2d2612929120831a3082),(139,p 0x653252812938b1483122082),(416,p 0x653252812938b10830e1882),(139,p 0x32992940b10830e1882),(139,p 0xca64a5014840e1882),(556,p 0xca64a5010840e1882)] ?_
  decide +kernel

theorem step98776 : Forces 13 101 10 [2,0,6,0,1,0,5,8,9,0,4,3] [] Required := by
  refine priced 9998 [(556,p 0x19314918a40c51c992628f1c831a2882),(277,p 0x19314918a40c51c992628d1883162882)] ?_
  decide +kernel

theorem step98777 : Forces 13 101 10 [2,0,6,0,1,0,5,8,0,9,4,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step48359 : Forces 13 101 9 [2,0,6,0,1,0,5,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step98772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step98773⟩, True.intro⟩, step98774⟩, True.intro⟩, step98775⟩, True.intro⟩, True.intro⟩, step98776⟩, step98777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48360 : Forces 13 101 9 [2,0,6,0,1,0,5,0,8,0,4,3] [] Required := by
  refine priced 20 [(1,p 0x32629264a41c992628f1c83162882),(2,p 0x325a924c941c78e628b14830e1882)] ?_
  decide +kernel

theorem step48361 : Forces 13 101 9 [2,0,6,0,1,0,5,0,0,8,4,3] [] Required := by
  refine priced 10000 [(833,p 0x194c941c78e628b14830e1882),(1667,p 0x154c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step21166 : Forces 13 101 8 [2,0,6,0,1,0,5,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step48355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step48356⟩, True.intro⟩, step48357⟩, True.intro⟩, step48358⟩, True.intro⟩, step48359⟩, step48360⟩, step48361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9709 : Forces 13 101 7 [2,0,6,0,1,0,5,0,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step21166
  decide +kernel

theorem step9710 : Forces 13 101 7 [2,0,0,6,1,0,5,0,0,0,4,3] [] Required := by
  refine collision 3 5 10 12 7 ?_
  decide +kernel

theorem step9711 : Forces 13 101 7 [2,0,0,0,1,6,5,0,0,0,4,3] [] Required := by
  refine collision 4 6 10 12 7 ?_
  decide +kernel

theorem step9712 : Forces 13 101 7 [2,0,0,0,1,0,5,6,0,0,4,3] [] Required := by
  refine priced 9998 [(143,p 0x659312818939324c52289e3882),(571,p 0x659312818939324c5227962882),(1429,p 0xa52838a1082)] ?_
  decide +kernel

theorem step9713 : Forces 13 101 7 [2,0,0,0,1,0,5,0,6,0,4,3] [] Required := by
  refine priced 9998 [(588,p 0x64c524c96839324c51e7962882),(588,p 0x64c524992838f1cc51a58e1882),(589,p 0x38a1082),(1764,p 0x1084)] ?_
  decide +kernel

theorem step9714 : Forces 13 101 7 [2,0,0,0,1,0,5,0,0,6,4,3] [] Required := by
  refine priced 25 [(1,p 0x32c98839120c51e6962882),(1,p 0x32b94839120c51e5962882),(2,p 0x2a890838f1cc51638e1882)] ?_
  decide +kernel

theorem step3806 : Forces 13 101 6 [2,0,0,0,1,0,5,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step9707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9708⟩, step9709⟩, step9710⟩, True.intro⟩, step9711⟩, True.intro⟩, step9712⟩, step9713⟩, step9714⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
