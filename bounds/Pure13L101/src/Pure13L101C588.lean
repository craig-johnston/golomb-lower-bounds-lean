import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2569 : Forces 13 101 6 [1,0,4,0,3,0,0,0,0,0,2,0] [5] Required := by
  refine priced 18 [(1,p 0x64c62ccb2ca6990628f1483162882),(1,p 0x64c62ccb29a688e628d1083122082),(1,p 0x19318b329a689e318a14840e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step2570 : Forces 13 101 6 [1,5,4,0,3,0,0,0,0,0,2,0] [] Required := by
  refine priced 10000 [(294,p 0x3263166596554c931478c41852082902),(294,p 0x3263166595d344831478a41852082902),(294,p 0x3263166595d344831468a41852082902),(589,p 0x3263166554d13c73142908),(3823,p 0x6318)] ?_
  decide +kernel

theorem step2571 : Forces 13 101 6 [1,0,4,5,3,0,0,0,0,0,2,0] [] Required := by
  refine priced 18 [(1,p 0x19318b32cb29a6418a1cc4162882),(1,p 0x19318b32ca69a2398a18c4122082),(1,p 0xc98c5994d344f18c50e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step2572 : Forces 13 101 6 [1,0,4,0,3,5,0,0,0,0,2,0] [] Required := by
  refine priced 10001 [(174,p 0x32631665965930e616729120831e3882),(478,p 0x32631665965324e612728f18831a3082),(218,p 0x3263166574cf1ce60e728b10830e1882),(565,p 0xc98c5974d11ce70e1882)] ?_
  decide +kernel

theorem step2573 : Forces 13 101 6 [1,0,4,0,3,0,5,0,0,0,2,0] [] Required := by
  refine priced 4 [(1,p 0x3263166554c941c78e628b14830e1882)] ?_
  decide +kernel

theorem step2574 : Forces 13 101 6 [1,0,4,0,3,0,0,5,0,0,2,0] [] Required := by
  refine priced 10002 [(411,p 0x32631665931282a990628d1883162882),(222,p 0x326316659312826990628d1883162882),(126,p 0x3263166592d2826890628d1483162882),(159,p 0x326316657292826890628b1483162882),(601,p 0x32631665325282288c628910830e1882),(32,p 0xc98c5994c94a088c630910830e1882),(31,p 0x64c62ca92949118c60e1882),(665,p 0x6318)] ?_
  decide +kernel

theorem step2575 : Forces 13 101 6 [1,0,4,0,3,0,0,0,5,0,2,0] [] Required := by
  refine priced 10000 [(128,p 0x32631664c524cae992628f1c831a3082),(534,p 0x32631664c524ca6990628d1883162882),(706,p 0x32631664b5249a678e628b14830e1882),(42,p 0xc98c59729492689e398a10840e1882),(43,p 0x64c62cb94a4913cd18c50e1882),(321,p 0xc98c58f18c60e1882)] ?_
  decide +kernel

theorem step2576 : Forces 13 101 6 [1,0,4,0,3,0,0,0,0,5,2,0] [] Required := by
  refine priced 10000 [(48,p 0x326316318a32caea92629120831a3082),(104,p 0x326316318a32caea92628f1c831a3082),(48,p 0x326316318a32caea90628f1c831a3082),(19,p 0x326316318a32cae890628f1c83162882),(200,p 0x326316318a32cae890628d1883162882),(200,p 0x326316318a32caa890628d1883162882),(19,p 0x326316318a32baa890628d1883162882),(19,p 0x326316318a32ba288e628d1483162882),(57,p 0x326316318a32ba288e628b1483122082),(38,p 0x326316318a32aa288e628b1483122082),(19,p 0x326316318a2aaa288c628b1483122082),(915,p 0x326316318a2a8a278c628910830e1882)] ?_
  decide +kernel

theorem step6500 : Forces 13 101 7 [1,0,4,0,3,0,0,0,0,0,2,5] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f1483162882),(1,p 0xcb29a688e628d1083122082),(1,p 0x329a689e318a14840e1882)] ?_
  decide +kernel

theorem step6501 : Forces 13 101 7 [1,6,4,0,3,0,0,0,0,0,2,5] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step6502 : Forces 13 101 7 [1,0,4,6,3,0,0,0,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x32cb29a6418a1cc4162882),(1,p 0x32ca69a2398a18c4122082),(1,p 0x194d344f18c50e1882)] ?_
  decide +kernel

theorem step6503 : Forces 13 101 7 [1,0,4,0,3,6,0,0,0,0,2,5] [] Required := by
  refine priced 10000 [(776,p 0x6595d324e610728d1883162882),(172,p 0x65955320e610728d18830e1882),(173,p 0x6574d120e610728b14830e1882),(172,p 0x6574d11ce60e728b10830e1882),(431,p 0x5d344f1ce60e1882)] ?_
  decide +kernel

theorem step29746 : Forces 13 101 9 [1,0,4,0,3,0,6,0,0,0,2,5] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step117097 : Forces 13 101 11 [1,8,4,0,3,0,6,0,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step117098 : Forces 13 101 11 [1,8,4,10,3,0,6,0,0,0,2,5] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step117099 : Forces 13 101 11 [1,8,4,0,3,10,6,0,0,0,2,5] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step186788 : Forces 13 101 12 [1,8,4,0,3,0,6,10,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step186789 : Forces 13 101 12 [1,8,4,11,3,0,6,10,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step186790 : Forces 13 101 12 [1,8,4,0,3,11,6,10,0,0,2,5] [] Required := by
  refine priced 9998 [(588,p 0x659312812938949878c41862083102),(2353,p 0x5c94a42108)] ?_
  decide +kernel

theorem step409912 : Forces 13 101 15 [1,8,4,0,3,0,6,10,11,0,2,5] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step409913 : Forces 13 101 15 [1,8,4,14,3,0,6,10,11,0,2,5] [] Required := by
  refine collision 2 5 7 9 21 ?_
  decide +kernel

theorem step434770 : Forces 13 101 16 [1,8,4,0,3,14,6,10,11,0,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434771 : Forces 13 101 16 [1,8,4,15,3,14,6,10,11,0,2,5] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step434772 : Forces 13 101 16 [1,8,4,0,3,14,6,10,11,15,2,5] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step409914 : Forces 13 101 15 [1,8,4,0,3,14,6,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step434770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434771⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409915 : Forces 13 101 15 [1,8,4,0,3,0,6,10,11,14,2,5] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step361042 : Forces 13 101 14 [1,8,4,0,3,0,6,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step409912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step409913⟩, True.intro⟩, step409914⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275152 : Forces 13 101 13 [1,8,4,0,3,0,6,10,11,0,2,5] [] Required := by
  refine advance 0 3 ?_ step361042
  decide +kernel

theorem step186791 : Forces 13 101 12 [1,8,4,0,3,0,6,10,11,0,2,5] [] Required := by
  refine advance 1 3 ?_ step275152
  decide +kernel

theorem step186792 : Forces 13 101 12 [1,8,4,0,3,0,6,10,0,11,2,5] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step117100 : Forces 13 101 11 [1,8,4,0,3,0,6,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step186788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186789⟩, True.intro⟩, step186790⟩, True.intro⟩, True.intro⟩, step186791⟩, step186792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186793 : Forces 13 101 12 [1,8,4,0,3,0,6,0,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step186794 : Forces 13 101 12 [1,8,4,11,3,0,6,0,10,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step186795 : Forces 13 101 12 [1,8,4,0,3,11,6,0,10,0,2,5] [] Required := by
  refine priced 9999 [(833,p 0x64c524992838841868a41852082902),(2500,p 0x16a5084202108),(3334,p 0x4210)] ?_
  decide +kernel

theorem step409916 : Forces 13 101 15 [1,8,4,0,3,0,6,11,10,0,2,5] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step409917 : Forces 13 101 15 [1,8,4,14,3,0,6,11,10,0,2,5] [] Required := by
  refine collision 2 5 7 9 21 ?_
  decide +kernel

theorem step409918 : Forces 13 101 15 [1,8,4,0,3,14,6,11,10,0,2,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step409919 : Forces 13 101 15 [1,8,4,0,3,0,6,11,10,14,2,5] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step361043 : Forces 13 101 14 [1,8,4,0,3,0,6,11,10,0,2,5] [] Required := by
  refine splitGap ?_ step409916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step409917⟩, True.intro⟩, step409918⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275153 : Forces 13 101 13 [1,8,4,0,3,0,6,11,10,0,2,5] [] Required := by
  refine advance 0 3 ?_ step361043
  decide +kernel

theorem step186796 : Forces 13 101 12 [1,8,4,0,3,0,6,11,10,0,2,5] [] Required := by
  refine advance 1 3 ?_ step275153
  decide +kernel

theorem step186797 : Forces 13 101 12 [1,8,4,0,3,0,6,0,10,11,2,5] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step117101 : Forces 13 101 11 [1,8,4,0,3,0,6,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step186793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186794⟩, True.intro⟩, step186795⟩, True.intro⟩, step186796⟩, True.intro⟩, step186797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117102 : Forces 13 101 11 [1,8,4,0,3,0,6,0,0,10,2,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step63341 : Forces 13 101 10 [1,8,4,0,3,0,6,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step117097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step117098⟩, True.intro⟩, step117099⟩, True.intro⟩, step117100⟩, step117101⟩, step117102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29747 : Forces 13 101 9 [1,8,4,0,3,0,6,0,0,0,2,5] [] Required := by
  refine advance 0 2 ?_ step63341
  decide +kernel

theorem step29748 : Forces 13 101 9 [1,0,4,8,3,0,6,0,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x19659250726418a1cc4162882),(1,p 0x19653250722398a18c4122082),(1,p 0xca6990838f18c50e1882)] ?_
  decide +kernel

theorem step29749 : Forces 13 101 9 [1,0,4,0,3,8,6,0,0,0,2,5] [] Required := by
  refine priced 500 [(30,p 0x32cb25a0e250612828f1c83162882),(4,p 0x32caa4a0e250610828f1c83162882),(7,p 0xcae990838b14830e1882),(7,p 0xca6890838b10830e1882),(43,p 0xba6421010840e1882)] ?_
  decide +kernel

theorem step63342 : Forces 13 101 10 [1,0,4,0,3,0,6,8,0,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step63343 : Forces 13 101 10 [1,9,4,0,3,0,6,8,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step63344 : Forces 13 101 10 [1,0,4,9,3,0,6,8,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step63345 : Forces 13 101 10 [1,0,4,0,3,9,6,8,0,0,2,5] [] Required := by
  refine priced 10001 [(313,p 0x1964c4a05a4e252612928f1883162882),(312,p 0x1964c4a04a4e252612928f1883162882),(625,p 0x32992940b10830e1882),(625,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step63346 : Forces 13 101 10 [1,0,4,0,3,0,6,8,9,0,2,5] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c992628f1c83162882),(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step63347 : Forces 13 101 10 [1,0,4,0,3,0,6,8,0,9,2,5] [] Required := by
  refine priced 10000 [(385,p 0xc98940b49c990628f1883162882),(192,p 0xc98940b49c990628d1883162882),(192,p 0xc98940b49c890628d1883162882),(962,p 0x94a478c628910830e1882)] ?_
  decide +kernel

theorem step29750 : Forces 13 101 9 [1,0,4,0,3,0,6,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step63342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63343⟩, True.intro⟩, step63344⟩, True.intro⟩, step63345⟩, True.intro⟩, True.intro⟩, step63346⟩, step63347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29751 : Forces 13 101 9 [1,0,4,0,3,0,6,0,8,0,2,5] [] Required := by
  refine priced 10001 [(238,p 0x32629264b41c992628f1c831a3082),(238,p 0x32629264b41c992628f1c83162882),(953,p 0x325a924c941c78e628b14830e1882)] ?_
  decide +kernel

theorem step29752 : Forces 13 101 9 [1,0,4,0,3,0,6,0,0,8,2,5] [] Required := by
  refine priced 10000 [(370,p 0x1964c41c990628f1c83162882),(93,p 0x1964c41c890628b1483162882),(185,p 0x194c941c88e628b1483122082),(556,p 0x174c841c78e628b14830e1882),(740,p 0x1344841c78c628910830e1882)] ?_
  decide +kernel

theorem step13693 : Forces 13 101 8 [1,0,4,0,3,0,6,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step29746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29747⟩, True.intro⟩, step29748⟩, True.intro⟩, step29749⟩, True.intro⟩, step29750⟩, step29751⟩, step29752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6504 : Forces 13 101 7 [1,0,4,0,3,0,6,0,0,0,2,5] [] Required := by
  refine advance 10 12 ?_ step13693
  decide +kernel

theorem step29753 : Forces 13 101 9 [1,0,4,0,3,0,0,6,0,0,2,5] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step29754 : Forces 13 101 9 [1,8,4,0,3,0,0,6,0,0,2,5] [] Required := by
  refine priced 10 [(1,p 0x32c98941344831468c41852082902),(1,p 0x5494a489a318a),(1,p 0x39ce)] ?_
  decide +kernel

theorem step29755 : Forces 13 101 9 [1,0,4,8,3,0,0,6,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a09a6418a1cc4162882),(1,p 0x196494a09a2398a18c4122082),(1,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step29756 : Forces 13 101 9 [1,0,4,0,3,8,0,6,0,0,2,5] [] Required := by
  refine priced 10000 [(341,p 0x32c98941524e612728d1883162882),(454,p 0x32c98941320e610728d1883162882),(682,p 0x3299294111ce60e728b10830e1882),(228,p 0x2e99294111ce60e1882)] ?_
  decide +kernel

theorem step63348 : Forces 13 101 10 [1,0,4,0,3,0,8,6,0,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step63349 : Forces 13 101 10 [1,9,4,0,3,0,8,6,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step63350 : Forces 13 101 10 [1,0,4,9,3,0,8,6,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step63351 : Forces 13 101 10 [1,0,4,0,3,9,8,6,0,0,2,5] [] Required := by
  refine priced 10001 [(313,p 0x1964c4a05a4e252612928f1883162882),(312,p 0x1964c4a04a4e252612928f1883162882),(625,p 0x32992940b10830e1882),(625,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step63352 : Forces 13 101 10 [1,0,4,0,3,0,8,6,9,0,2,5] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c992628f1c83162882),(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step63353 : Forces 13 101 10 [1,0,4,0,3,0,8,6,0,9,2,5] [] Required := by
  refine priced 10000 [(385,p 0xc98940b49c990628f1883162882),(192,p 0xc98940b49c990628d1883162882),(192,p 0xc98940b49c890628d1883162882),(962,p 0x94a478c628910830e1882)] ?_
  decide +kernel

theorem step29757 : Forces 13 101 9 [1,0,4,0,3,0,8,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step63348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63349⟩, True.intro⟩, step63350⟩, True.intro⟩, step63351⟩, True.intro⟩, True.intro⟩, step63352⟩, step63353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29758 : Forces 13 101 9 [1,0,4,0,3,0,0,6,8,0,2,5] [] Required := by
  refine priced 20 [(1,p 0x32629231482e992628d1883162882),(1,p 0x326292314826992628d1883162882)] ?_
  decide +kernel

theorem step29759 : Forces 13 101 9 [1,0,4,0,3,0,0,6,0,8,2,5] [] Required := by
  refine priced 40 [(1,p 0x1931282e990628d1883162882),(2,p 0x19312826890628d1883122082),(4,p 0x1325282278c628b10830e1882),(1,p 0x1325282278c628910830e1882)] ?_
  decide +kernel

theorem step13694 : Forces 13 101 8 [1,0,4,0,3,0,0,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step29753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29754⟩, True.intro⟩, step29755⟩, True.intro⟩, step29756⟩, step29757⟩, True.intro⟩, step29758⟩, step29759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6505 : Forces 13 101 7 [1,0,4,0,3,0,0,6,0,0,2,5] [] Required := by
  refine advance 10 12 ?_ step13694
  decide +kernel

theorem step6506 : Forces 13 101 7 [1,0,4,0,3,0,0,0,6,0,2,5] [] Required := by
  refine priced 10000 [(139,p 0x64c524caa992628f1883162882),(69,p 0x64c524caa992628d1883162882),(139,p 0x64c524ca6992628d1883162882),(417,p 0x64c524ba6990628d1883162882),(555,p 0x64c5249a678e628b14830e1882),(417,p 0xf18c60e1882)] ?_
  decide +kernel

theorem step6507 : Forces 13 101 7 [1,0,4,0,3,0,0,0,0,6,2,5] [] Required := by
  refine priced 10000 [(485,p 0x32cae890628f1883162882),(280,p 0x32ba6890628d1883162882),(112,p 0x329a2890628b14830e1882),(242,p 0x329a278e628b14830e1882),(112,p 0x2e9a278e628b14830e1882),(206,p 0x4d144f18c50e1882),(93,p 0x1144f18c50e1882),(205,p 0x113cd18c50e1882)] ?_
  decide +kernel

theorem step2577 : Forces 13 101 6 [1,0,4,0,3,0,0,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step6500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6501⟩, True.intro⟩, step6502⟩, True.intro⟩, step6503⟩, step6504⟩, step6505⟩, step6506⟩, step6507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step850 : Forces 13 101 5 [1,0,4,0,3,0,0,0,0,0,2,0] [] Required := by
  refine splitGap ?_ step2569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2570⟩, True.intro⟩, step2571⟩, True.intro⟩, step2572⟩, step2573⟩, step2574⟩, step2575⟩, step2576⟩, True.intro⟩, step2577⟩
  decide +kernel

theorem step851 : Forces 13 101 5 [1,0,0,4,3,0,0,0,0,0,2,0] [] Required := by
  refine priced 10000 [(270,p 0x64c62ccb2cae990628831079a3082),(361,p 0x64c62ccb2ca699062873105962882),(270,p 0x64c62ccb2ca689062873105962882),(90,p 0x64c62ccb29a688e62873105962882),(180,p 0x64c62cc92948f18c60a1082),(30,p 0x64c62c62941ce70a1082),(180,p 0x64c62c52941ce70a1082)] ?_
  decide +kernel

theorem step852 : Forces 13 101 5 [1,0,0,0,3,4,0,0,0,0,2,0] [] Required := by
  refine priced 10002 [(586,p 0x64c62ccb2ca649cc24e51e69a3082),(34,p 0x64c62ccb2ba241cc20e51a48e1882),(368,p 0x64c62ccae9a241cc20e51a38e1882),(226,p 0x64c62ccae9a239cc1ce51638e1882),(118,p 0x64c62ccae99e39cc1ce51638e1882),(226,p 0x3263166534cf1ce61638e1882),(17,p 0x3263165d344739c38a1082),(92,p 0x64c62c5a9421080a1082),(16,p 0x19318b0a1082)] ?_
  decide +kernel

theorem step2578 : Forces 13 101 6 [1,0,0,0,3,0,4,0,0,0,2,0] [5] Required := by
  refine priced 18 [(1,p 0x64c62ccb2c92839320c51e5962882),(1,p 0x64c62ccb299283911cc51a4922082),(1,p 0x64c62cca6990838f18c51638e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step2579 : Forces 13 101 6 [1,5,0,0,3,0,4,0,0,0,2,0] [] Required := by
  refine priced 10000 [(294,p 0x32631665964a41c992628f34518828c2),(294,p 0x3263166595c941c890628f2c518828c2),(294,p 0x3263166595c941c890628d2c518828c2),(589,p 0x3263166554c841c78e628b1c318818c2),(3823,p 0x6318)] ?_
  decide +kernel

theorem step2580 : Forces 13 101 6 [1,0,5,0,3,0,4,0,0,0,2,0] [] Required := by
  refine priced 4 [(1,p 0x3263166554c941c78e628b14830e1882)] ?_
  decide +kernel

theorem step2581 : Forces 13 101 6 [1,0,0,5,3,0,4,0,0,0,2,0] [] Required := by
  refine priced 25 [(1,p 0x32631665964a41c99062883106962882),(1,p 0x3263166595c941c89062873105962882),(1,p 0x3263166594c941c88e62863104922082)] ?_
  decide +kernel

theorem step2582 : Forces 13 101 6 [1,0,0,0,3,5,4,0,0,0,2,0] [] Required := by
  refine priced 10003 [(61,p 0x32631665964c41c620c31051e79e3882),(106,p 0x32631665964941c4a0c25051e79a3082),(580,p 0x32631665964941c4a0c21051e5962882),(228,p 0xc98c5995d321071a38e1882),(301,p 0xc98c5994d321071638e1882),(228,p 0x32631665321081638e1882),(73,p 0xc98c5894a438e1882),(3548,p 0x6318)] ?_
  decide +kernel

theorem step2583 : Forces 13 101 6 [1,0,0,0,3,0,4,5,0,0,2,0] [] Required := by
  refine priced 9998 [(659,p 0x326316659312818939324c5227962882),(110,p 0x326316653252812939120c51a5962882),(220,p 0x19318b32992940f18c51638e1882),(1099,p 0x64c62c38a1082)] ?_
  decide +kernel

theorem step2584 : Forces 13 101 6 [1,0,0,0,3,0,4,0,5,0,2,0] [] Required := by
  refine priced 10002 [(247,p 0x32631664c524c98839324c51e69a3082),(123,p 0x32631664c524c92839324c51e69a3082),(247,p 0x32631664c524c92839324c51e6962882),(618,p 0x32631664c524992838f1cc51658e1882),(4197,p 0x6318)] ?_
  decide +kernel

theorem step2585 : Forces 13 101 6 [1,0,0,0,3,0,4,0,0,5,2,0] [] Required := by
  refine priced 10001 [(120,p 0x326316318a32b96839120c51e5962882),(723,p 0x326316318a32b96839120c51e5962082),(121,p 0x326316318a2e890838f1cc51a5962082),(321,p 0x326316318a2e890838f1cc51638e1882),(121,p 0x326316318a2a890838f1cc51638e1882),(221,p 0xc98c58c628890838f1cc51638e1882),(180,p 0xc63018c6)] ?_
  decide +kernel

theorem step6508 : Forces 13 101 7 [1,0,0,0,3,0,4,0,0,0,2,5] [6] Required := by
  refine priced 18 [(1,p 0xcb2c92839320c51e5962882),(1,p 0xcb299283911cc51a4922082),(1,p 0xca6990838f18c51638e1882)] ?_
  decide +kernel

theorem step6509 : Forces 13 101 7 [1,6,0,0,3,0,4,0,0,0,2,5] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step29760 : Forces 13 101 9 [1,0,6,0,3,0,4,0,0,0,2,5] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step117103 : Forces 13 101 11 [1,8,6,0,3,0,4,0,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step117104 : Forces 13 101 11 [1,8,6,10,3,0,4,0,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step117105 : Forces 13 101 11 [1,8,6,0,3,10,4,0,0,0,2,5] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step117106 : Forces 13 101 11 [1,8,6,0,3,0,4,10,0,0,2,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step186798 : Forces 13 101 12 [1,8,6,0,3,0,4,0,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step186799 : Forces 13 101 12 [1,8,6,11,3,0,4,0,10,0,2,5] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step186800 : Forces 13 101 12 [1,8,6,0,3,11,4,0,10,0,2,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step186801 : Forces 13 101 12 [1,8,6,0,3,0,4,11,10,0,2,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step186802 : Forces 13 101 12 [1,8,6,0,3,0,4,0,10,11,2,5] [] Required := by
  refine priced 10 [(1,p 0x264a0e44731458a41842082102),(1,p 0x99283911cc5162906)] ?_
  decide +kernel

theorem step117107 : Forces 13 101 11 [1,8,6,0,3,0,4,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step186798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186799⟩, True.intro⟩, step186800⟩, True.intro⟩, step186801⟩, True.intro⟩, step186802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117108 : Forces 13 101 11 [1,8,6,0,3,0,4,0,0,10,2,5] [] Required := by
  refine priced 5 [(1,p 0x2e990838f1cc5162906),(1,p 0x2689083863182108)] ?_
  decide +kernel

theorem step63354 : Forces 13 101 10 [1,8,6,0,3,0,4,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step117103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step117104⟩, True.intro⟩, step117105⟩, True.intro⟩, step117106⟩, step117107⟩, step117108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29761 : Forces 13 101 9 [1,8,6,0,3,0,4,0,0,0,2,5] [] Required := by
  refine advance 0 2 ?_ step63354
  decide +kernel

theorem step29762 : Forces 13 101 9 [1,0,6,8,3,0,4,0,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x19659250726418a1cc4162882),(1,p 0x19653250722398a18c4122082),(1,p 0xca6990838f18c50e1882)] ?_
  decide +kernel

theorem step29763 : Forces 13 101 9 [1,0,6,0,3,8,4,0,0,0,2,5] [] Required := by
  refine priced 500 [(30,p 0x32cb25a0e250612828f1c83162882),(4,p 0x32caa4a0e250610828f1c83162882),(7,p 0xcae990838b14830e1882),(7,p 0xca6890838b10830e1882),(43,p 0xba6421010840e1882)] ?_
  decide +kernel

theorem step29764 : Forces 13 101 9 [1,0,6,0,3,0,4,8,0,0,2,5] [] Required := by
  refine priced 10000 [(714,p 0x32c98940b49c990628f1883162882),(715,p 0x194c94a078e628b10830e1882)] ?_
  decide +kernel

theorem step29765 : Forces 13 101 9 [1,0,6,0,3,0,4,0,8,0,2,5] [] Required := by
  refine priced 10001 [(238,p 0x32629264b41c992628f1c831a3082),(238,p 0x32629264b41c992628f1c83162882),(953,p 0x325a924c941c78e628b14830e1882)] ?_
  decide +kernel

theorem step29766 : Forces 13 101 9 [1,0,6,0,3,0,4,0,0,8,2,5] [] Required := by
  refine priced 10002 [(323,p 0x1964b41c890628f1883162882),(1129,p 0x174c841c88e628b14830e1882),(483,p 0x174c841c78c628b14830e1882),(484,p 0x21080a1082)] ?_
  decide +kernel

theorem step13695 : Forces 13 101 8 [1,0,6,0,3,0,4,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step29760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29761⟩, True.intro⟩, step29762⟩, True.intro⟩, step29763⟩, True.intro⟩, step29764⟩, step29765⟩, step29766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6510 : Forces 13 101 7 [1,0,6,0,3,0,4,0,0,0,2,5] [] Required := by
  refine advance 10 12 ?_ step13695
  decide +kernel

theorem step6511 : Forces 13 101 7 [1,0,0,6,3,0,4,0,0,0,2,5] [] Required := by
  refine priced 10001 [(194,p 0x65964b41c99062883107962882),(583,p 0x65964941c99062873105962882),(97,p 0x65964941c89062873105962882),(194,p 0x6594c841c88e62873105962882),(291,p 0x5a9418c60a1082)] ?_
  decide +kernel

theorem step6512 : Forces 13 101 7 [1,0,0,0,3,6,4,0,0,0,2,5] [] Required := by
  refine priced 10004 [(263,p 0x65964c41c620c31052689e3882),(211,p 0x6595ca41c4a0c25052279e3882),(473,p 0x194d321071638e1882),(237,p 0x1725291638a1082),(737,p 0x5c94a438a1082),(237,p 0x94a438a1082)] ?_
  decide +kernel

theorem step6513 : Forces 13 101 7 [1,0,0,0,3,0,4,6,0,0,2,5] [] Required := by
  refine priced 9998 [(34,p 0x659312818939320c5227962882),(656,p 0x659312818939320c5226962882),(34,p 0x659312816939320c5226962882),(310,p 0x32992941120c51648e1882),(138,p 0x629418c61238a1082),(207,p 0x1238a1082),(1138,p 0x38a1082)] ?_
  decide +kernel

theorem step6514 : Forces 13 101 7 [1,0,0,0,3,0,4,0,6,0,2,5] [] Required := by
  refine priced 16 [(1,p 0x64c524c94839324c51e6962882),(1,p 0x64c524992838f1cc51a58e1882),(1,p 0x38a1082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step6515 : Forces 13 101 7 [1,0,0,0,3,0,4,0,0,6,2,5] [] Required := by
  refine priced 10001 [(693,p 0x32c96839120c51e5962882),(99,p 0x32990838f1cc51658e1882),(149,p 0x32890838f1cc51658e1882),(148,p 0x2a890838f1cc51658e1882),(248,p 0x2a890838f1cc51638e1882),(99,p 0x26890838f1cc51638e1882),(297,p 0x26890838f1cc51638a1082),(99,p 0x26890838f18c51638a1082),(346,p 0x38a1082)] ?_
  decide +kernel

theorem step2586 : Forces 13 101 6 [1,0,0,0,3,0,4,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step6508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6509⟩, step6510⟩, step6511⟩, True.intro⟩, step6512⟩, True.intro⟩, step6513⟩, step6514⟩, step6515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step853 : Forces 13 101 5 [1,0,0,0,3,0,4,0,0,0,2,0] [] Required := by
  refine splitGap ?_ step2578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2579⟩, step2580⟩, step2581⟩, True.intro⟩, step2582⟩, True.intro⟩, step2583⟩, step2584⟩, step2585⟩, True.intro⟩, step2586⟩
  decide +kernel

theorem step2587 : Forces 13 101 6 [1,0,0,0,3,0,0,4,0,0,2,0] [5] Required := by
  refine priced 18 [(1,p 0x64c62ccb262504d320c51e5962882),(1,p 0x64c62ccb24a504d11cc51a4922082),(1,p 0x64c62cca64a5044f18c51638e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step2588 : Forces 13 101 6 [1,5,0,0,3,0,0,4,0,0,2,0] [] Required := by
  refine priced 10000 [(833,p 0x326316659312826990628f2c518828c2),(834,p 0x32631665325282278c628b1c318818c2),(3333,p 0x6318)] ?_
  decide +kernel

theorem step2589 : Forces 13 101 6 [1,0,5,0,3,0,0,4,0,0,2,0] [] Required := by
  refine priced 10002 [(411,p 0x32631665931282a990628d1883162882),(222,p 0x326316659312826990628d1883162882),(126,p 0x3263166592d2826890628d1483162882),(159,p 0x326316657292826890628b1483162882),(601,p 0x32631665325282288c628910830e1882),(32,p 0xc98c5994c94a088c630910830e1882),(31,p 0x64c62ca92949118c60e1882),(665,p 0x6318)] ?_
  decide +kernel

theorem step2590 : Forces 13 101 6 [1,0,0,5,3,0,0,4,0,0,2,0] [] Required := by
  refine priced 10002 [(471,p 0x32631665931282e99062883106962882),(117,p 0x3263166592d282688e62873105962082),(118,p 0x32631665925282688e62873105922082),(118,p 0x32631665925282688e62863104922082),(117,p 0x32631665925282288e62863104922082),(353,p 0x32631665725282288c62863104922082),(1177,p 0x64c62c1084),(2353,p 0x6318)] ?_
  decide +kernel

theorem step2591 : Forces 13 101 6 [1,0,0,0,3,5,0,4,0,0,2,0] [] Required := by
  refine priced 9998 [(714,p 0x32631665931282e51cc24e52269a3082),(715,p 0xc98c58b52838a1082),(714,p 0x19318b0a1082)] ?_
  decide +kernel

theorem step2592 : Forces 13 101 6 [1,0,0,0,3,0,5,4,0,0,2,0] [] Required := by
  refine priced 9998 [(659,p 0x326316659312818939324c5227962882),(110,p 0x326316653252812939120c51a5962882),(220,p 0x19318b32992940f18c51638e1882),(1099,p 0x64c62c38a1082)] ?_
  decide +kernel

theorem step2593 : Forces 13 101 6 [1,0,0,0,3,0,0,4,5,0,2,0] [] Required := by
  refine priced 10002 [(247,p 0x32631664c524629065324c51e69a3082),(123,p 0x32631664c52462904d324c51e69a3082),(247,p 0x32631664c52462904d324c51e6962882),(618,p 0x19318b3262924cf1cc51658e1882),(4197,p 0x6318)] ?_
  decide +kernel

theorem step2594 : Forces 13 101 6 [1,0,0,0,3,0,0,4,0,5,2,0] [] Required := by
  refine priced 50 [(1,p 0x326316318a32625065320c51e5962882),(2,p 0x326316318a3262504d320c51e5962882),(1,p 0x326316318a3262504d120c51a5962882),(1,p 0x326316318a32625045120c51658e1882),(2,p 0x64c62c631444d18c51638e1882),(3,p 0x64c62c63143cd18c51238a1082)] ?_
  decide +kernel

theorem step6516 : Forces 13 101 7 [1,0,0,0,3,0,0,4,0,0,2,5] [6] Required := by
  refine priced 18 [(1,p 0xcb262504d320c51e5962882),(1,p 0xcb24a504d11cc51a4922082),(1,p 0xca64a5044f18c51638e1882)] ?_
  decide +kernel

theorem step6517 : Forces 13 101 7 [1,6,0,0,3,0,0,4,0,0,2,5] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step29767 : Forces 13 101 9 [1,0,6,0,3,0,0,4,0,0,2,5] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step117109 : Forces 13 101 11 [1,8,6,0,3,0,0,4,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step117110 : Forces 13 101 11 [1,8,6,10,3,0,0,4,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step117111 : Forces 13 101 11 [1,8,6,0,3,10,0,4,0,0,2,5] [] Required := by
  refine priced 9999 [(577,p 0x1964c4a0992730939468c41852082902),(192,p 0x195cb4a0990730839468c41852082902),(1154,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step117112 : Forces 13 101 11 [1,8,6,0,3,0,10,4,0,0,2,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step117113 : Forces 13 101 11 [1,8,6,0,3,0,0,4,10,0,2,5] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step117114 : Forces 13 101 11 [1,8,6,0,3,0,0,4,0,10,2,5] [] Required := by
  refine priced 10000 [(769,p 0xc98941344831468a41852082902),(1539,p 0x99294113c63142908)] ?_
  decide +kernel

theorem step63355 : Forces 13 101 10 [1,8,6,0,3,0,0,4,0,0,2,5] [] Required := by
  refine splitGap ?_ step117109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step117110⟩, True.intro⟩, step117111⟩, step117112⟩, True.intro⟩, step117113⟩, step117114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29768 : Forces 13 101 9 [1,8,6,0,3,0,0,4,0,0,2,5] [] Required := by
  refine advance 0 2 ?_ step63355
  decide +kernel

theorem step29769 : Forces 13 101 9 [1,0,6,8,3,0,0,4,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a09a6418a1cc4162882),(1,p 0x196494a09a2398a18c4122082),(1,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step29770 : Forces 13 101 9 [1,0,6,0,3,8,0,4,0,0,2,5] [] Required := by
  refine priced 10001 [(417,p 0x32c98941324e612728d1883162882),(416,p 0x32c98941320e610728d1883162882),(417,p 0xca64a5044839839ca14840e1882),(417,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step29771 : Forces 13 101 9 [1,0,6,0,3,0,8,4,0,0,2,5] [] Required := by
  refine priced 10000 [(714,p 0x32c98940b49c990628f1883162882),(715,p 0x194c94a078e628b10830e1882)] ?_
  decide +kernel

theorem step29772 : Forces 13 101 9 [1,0,6,0,3,0,0,4,8,0,2,5] [] Required := by
  refine priced 20 [(1,p 0x32629231482e992628d1883162882),(1,p 0x326292314826992628d1883162882)] ?_
  decide +kernel

theorem step29773 : Forces 13 101 9 [1,0,6,0,3,0,0,4,0,8,2,5] [] Required := by
  refine priced 10000 [(313,p 0x1931282e890628d1883162882),(312,p 0x19312826890628d1883162882),(833,p 0x1725282288e628b14830e1882),(417,p 0x94a489a318a10840e1882)] ?_
  decide +kernel

theorem step13696 : Forces 13 101 8 [1,0,6,0,3,0,0,4,0,0,2,5] [] Required := by
  refine splitGap ?_ step29767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29768⟩, True.intro⟩, step29769⟩, True.intro⟩, step29770⟩, step29771⟩, True.intro⟩, step29772⟩, step29773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6518 : Forces 13 101 7 [1,0,6,0,3,0,0,4,0,0,2,5] [] Required := by
  refine advance 10 12 ?_ step13696
  decide +kernel

theorem step6519 : Forces 13 101 7 [1,0,0,6,3,0,0,4,0,0,2,5] [] Required := by
  refine priced 10003 [(526,p 0x65931282699062883106962882),(527,p 0x65931282689062873105962882)] ?_
  decide +kernel

theorem step6520 : Forces 13 101 7 [1,0,0,0,3,6,0,4,0,0,2,5] [] Required := by
  refine priced 9998 [(588,p 0x65931282e49cc24e52269a3082),(196,p 0x65931282241cc20e51a58e1882),(392,p 0x3299294111ce61638e1882),(131,p 0xc52838a1082),(98,p 0xb52838a1082),(556,p 0x38a1082),(98,p 0xa1082)] ?_
  decide +kernel

theorem step6521 : Forces 13 101 7 [1,0,0,0,3,0,6,4,0,0,2,5] [] Required := by
  refine priced 9998 [(34,p 0x659312818939320c5227962882),(656,p 0x659312818939320c5226962882),(34,p 0x659312816939320c5226962882),(310,p 0x32992941120c51648e1882),(138,p 0x629418c61238a1082),(207,p 0x1238a1082),(1138,p 0x38a1082)] ?_
  decide +kernel

theorem step6522 : Forces 13 101 7 [1,0,0,0,3,0,0,4,6,0,2,5] [] Required := by
  refine priced 40 [(1,p 0x64c524629065524c51e6962882),(2,p 0x64c52462904d324c51a6962882),(1,p 0x64c52462904d320c51a5962882)] ?_
  decide +kernel

theorem step6523 : Forces 13 101 7 [1,0,0,0,3,0,0,4,0,6,2,5] [] Required := by
  refine priced 10003 [(417,p 0x32625055120c51a6962882),(208,p 0x32625055120c51a5962882),(417,p 0x3262504d120c51a5922082),(1041,p 0x44d18c51238a1082),(209,p 0x18c60a1082)] ?_
  decide +kernel

theorem step2595 : Forces 13 101 6 [1,0,0,0,3,0,0,4,0,0,2,5] [] Required := by
  refine splitGap ?_ step6516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6517⟩, step6518⟩, step6519⟩, True.intro⟩, step6520⟩, step6521⟩, True.intro⟩, step6522⟩, step6523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step854 : Forces 13 101 5 [1,0,0,0,3,0,0,4,0,0,2,0] [] Required := by
  refine splitGap ?_ step2587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2588⟩, step2589⟩, step2590⟩, True.intro⟩, step2591⟩, step2592⟩, True.intro⟩, step2593⟩, step2594⟩, True.intro⟩, step2595⟩
  decide +kernel

end Pure13L101
