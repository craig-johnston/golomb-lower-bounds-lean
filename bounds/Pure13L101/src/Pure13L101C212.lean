import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4397 : Forces 13 101 7 [1,0,2,0,5,0,0,0,0,0,3,4] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f1483162882),(1,p 0xcb29a688e628d1083122082),(1,p 0x329a689e318a14840e1882)] ?_
  decide +kernel

theorem step4398 : Forces 13 101 7 [1,6,2,0,5,0,0,0,0,0,3,4] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step4399 : Forces 13 101 7 [1,0,2,6,5,0,0,0,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x32cb29a6418a1cc4162882),(1,p 0x32ca69a2398a18c4122082),(1,p 0x194d344f18c50e1882)] ?_
  decide +kernel

theorem step24741 : Forces 13 101 9 [1,0,2,0,5,6,0,0,0,0,3,4] [8] Required := by
  refine priced 18 [(1,p 0x65965324e610728f1483162882),(1,p 0x6594d320e60e728d1083122082),(1,p 0xca69a239cc14840e1882)] ?_
  decide +kernel

theorem step24742 : Forces 13 101 9 [1,8,2,0,5,6,0,0,0,0,3,4] [] Required := by
  refine collision 0 3 4 6 11 ?_
  decide +kernel

theorem step24743 : Forces 13 101 9 [1,0,2,8,5,6,0,0,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step24744 : Forces 13 101 9 [1,0,2,0,5,6,8,0,0,0,3,4] [] Required := by
  refine priced 10006 [(91,p 0x32cb2620e2d0614828f1c831a3082),(364,p 0x32cb2520e250612828f1c831a3082),(909,p 0x195d3210710830b14830e1882),(454,p 0x55321080e1882)] ?_
  decide +kernel

theorem step55094 : Forces 13 101 10 [1,0,2,0,5,6,0,8,0,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step55095 : Forces 13 101 10 [1,9,2,0,5,6,0,8,0,0,3,4] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step55096 : Forces 13 101 10 [1,0,2,9,5,6,0,8,0,0,3,4] [] Required := by
  refine collision 2 4 4 6 11 ?_
  decide +kernel

theorem step55097 : Forces 13 101 10 [1,0,2,0,5,6,9,8,0,0,3,4] [] Required := by
  refine priced 10003 [(222,p 0x1964c4a0624e312618929120831a3082),(262,p 0x1964c4a0524e252612929120831a3082),(1129,p 0xca64a5014840e1882),(161,p 0x25290e1882)] ?_
  decide +kernel

theorem step55098 : Forces 13 101 10 [1,0,2,0,5,6,0,8,9,0,3,4] [] Required := by
  refine priced 9999 [(185,p 0x19314918a41324e612728f1c831a3082),(926,p 0x19314918a41324e610728d1883122082),(556,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step55099 : Forces 13 101 10 [1,0,2,0,5,6,0,8,0,9,3,4] [] Required := by
  refine priced 10002 [(333,p 0xc98941320e610728d1883162882),(334,p 0xc96941320e610728d1883122082),(1000,p 0xb92941120e60e728b14830e1882),(333,p 0x4a521ce70e1882)] ?_
  decide +kernel

theorem step24745 : Forces 13 101 9 [1,0,2,0,5,6,0,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step55094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55095⟩, True.intro⟩, step55096⟩, True.intro⟩, True.intro⟩, step55097⟩, True.intro⟩, step55098⟩, step55099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24746 : Forces 13 101 9 [1,0,2,0,5,6,0,0,8,0,3,4] [] Required := by
  refine priced 250 [(6,p 0x32629265724e612728f1c831a3082),(3,p 0x32629265524e612728f1c831a3082),(10,p 0x32629265324e610728d1883162882),(8,p 0x325a924d11ce60e728b10830e1882),(12,p 0x5a9444f1ce60e1882)] ?_
  decide +kernel

theorem step24747 : Forces 13 101 9 [1,0,2,0,5,6,0,0,0,8,3,4] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step11107 : Forces 13 101 8 [1,0,2,0,5,6,0,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step24741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step24742⟩, True.intro⟩, step24743⟩, True.intro⟩, True.intro⟩, step24744⟩, step24745⟩, step24746⟩, step24747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4400 : Forces 13 101 7 [1,0,2,0,5,6,0,0,0,0,3,4] [] Required := by
  refine advance 10 12 ?_ step11107
  decide +kernel

theorem step24748 : Forces 13 101 9 [1,0,2,0,5,0,6,0,0,0,3,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step24749 : Forces 13 101 9 [1,8,2,0,5,0,6,0,0,0,3,4] [] Required := by
  refine priced 10002 [(1667,p 0x32ba64a0e44731458a41842082102),(833,p 0x174c8420318c),(833,p 0x4c8420318c)] ?_
  decide +kernel

theorem step24750 : Forces 13 101 9 [1,0,2,8,5,0,6,0,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x19659250726418a1cc4162882),(1,p 0x19653250722398a18c4122082),(1,p 0xca6990838f18c50e1882)] ?_
  decide +kernel

theorem step24751 : Forces 13 101 9 [1,0,2,0,5,8,6,0,0,0,3,4] [] Required := by
  refine priced 10006 [(455,p 0x32cb25a0e250612828f1c831a3082),(227,p 0x19653250710830b14830e1882),(682,p 0xcaa990838b14830e1882),(454,p 0x174d121070e1882)] ?_
  decide +kernel

theorem step55100 : Forces 13 101 10 [1,0,2,0,5,0,6,8,0,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step352901 : Forces 13 101 14 [1,9,2,0,5,0,6,8,0,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step352902 : Forces 13 101 14 [1,9,2,13,5,0,6,8,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step352903 : Forces 13 101 14 [1,9,2,0,5,13,6,8,0,0,3,4] [] Required := by
  refine priced 4 [(1,p 0x6532528162906),(1,p 0x2a4a52)] ?_
  decide +kernel

theorem step432844 : Forces 13 101 16 [1,9,2,0,5,0,6,8,13,0,3,4] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step432845 : Forces 13 101 16 [1,9,2,15,5,0,6,8,13,0,3,4] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step432846 : Forces 13 101 16 [1,9,2,0,5,15,6,8,13,0,3,4] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step444675 : Forces 13 101 17 [1,9,2,0,5,0,6,8,13,15,3,4] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step444676 : Forces 13 101 17 [1,9,2,16,5,0,6,8,13,15,3,4] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step444677 : Forces 13 101 17 [1,9,2,0,5,16,6,8,13,15,3,4] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step432847 : Forces 13 101 16 [1,9,2,0,5,0,6,8,13,15,3,4] [] Required := by
  refine splitGap ?_ step444675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444676⟩, True.intro⟩, step444677⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405775 : Forces 13 101 15 [1,9,2,0,5,0,6,8,13,0,3,4] [] Required := by
  refine splitGap ?_ step432844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432845⟩, True.intro⟩, step432846⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352904 : Forces 13 101 14 [1,9,2,0,5,0,6,8,13,0,3,4] [] Required := by
  refine advance 6 8 ?_ step405775
  decide +kernel

theorem step352905 : Forces 13 101 14 [1,9,2,0,5,0,6,8,0,13,3,4] [] Required := by
  refine priced 11 [(1,p 0x64a4a04a4e44831458a41852082902),(1,p 0x992940f18c5162106),(2,p 0x94a4318c)] ?_
  decide +kernel

theorem step261916 : Forces 13 101 13 [1,9,2,0,5,0,6,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step352901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step352902⟩, True.intro⟩, step352903⟩, True.intro⟩, True.intro⟩, step352904⟩, step352905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173648 : Forces 13 101 12 [1,9,2,0,5,0,6,8,0,0,3,4] [] Required := by
  refine advance 0 3 ?_ step261916
  decide +kernel

theorem step107061 : Forces 13 101 11 [1,9,2,0,5,0,6,8,0,0,3,4] [] Required := by
  refine advance 1 3 ?_ step173648
  decide +kernel

theorem step55101 : Forces 13 101 10 [1,9,2,0,5,0,6,8,0,0,3,4] [] Required := by
  refine advance 0 2 ?_ step107061
  decide +kernel

theorem step55102 : Forces 13 101 10 [1,0,2,9,5,0,6,8,0,0,3,4] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step55103 : Forces 13 101 10 [1,0,2,0,5,9,6,8,0,0,3,4] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step55104 : Forces 13 101 10 [1,0,2,0,5,0,6,8,9,0,3,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992628f1c83162882)] ?_
  decide +kernel

theorem step55105 : Forces 13 101 10 [1,0,2,0,5,0,6,8,0,9,3,4] [] Required := by
  refine priced 16 [(1,p 0xc98940b49c890628d1883162882),(1,p 0x5c94a088e628b14830e1882),(1,p 0x94a478c628910830e1882)] ?_
  decide +kernel

theorem step24752 : Forces 13 101 9 [1,0,2,0,5,0,6,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step55100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55101⟩, True.intro⟩, step55102⟩, True.intro⟩, step55103⟩, True.intro⟩, True.intro⟩, step55104⟩, step55105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55106 : Forces 13 101 10 [1,0,2,0,5,0,6,0,8,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step55107 : Forces 13 101 10 [1,9,2,0,5,0,6,0,8,0,3,4] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e44731458a41842082102),(1666,p 0x8420318c)] ?_
  decide +kernel

theorem step55108 : Forces 13 101 10 [1,0,2,9,5,0,6,0,8,0,3,4] [] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step107062 : Forces 13 101 11 [1,0,2,0,5,9,6,0,8,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step107063 : Forces 13 101 11 [1,10,2,0,5,9,6,0,8,0,3,4] [] Required := by
  refine priced 10004 [(556,p 0xc98a4992d0712830941478e41862083102),(555,p 0xc96a4932107162906),(1111,p 0xa5284210)] ?_
  decide +kernel

theorem step107064 : Forces 13 101 11 [1,0,2,10,5,9,6,0,8,0,3,4] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step107065 : Forces 13 101 11 [1,0,2,0,5,9,6,10,8,0,3,4] [] Required := by
  refine priced 10 [(1,p 0xc98a48b1483122082),(1,p 0xc94a48b14830e1882)] ?_
  decide +kernel

theorem step107066 : Forces 13 101 11 [1,0,2,0,5,9,6,0,8,10,3,4] [] Required := by
  refine priced 10000 [(48,p 0x325a0e290612829120831a3082),(104,p 0x325a0e290612828f1c831a3082),(48,p 0x325a0e290610828f1c831a3082),(19,p 0x325a0e210610828f1c83162882),(200,p 0x325a0e210610828d1883162882),(200,p 0x32520e210610828d1883162882),(19,p 0x2e520e210610828d1883162882),(19,p 0x17210710830d1483162882),(57,p 0x17210710830b1483122082),(57,p 0x15210710830b1483122082),(915,p 0x890838910830e1882)] ?_
  decide +kernel

theorem step55109 : Forces 13 101 10 [1,0,2,0,5,9,6,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step107062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107063⟩, True.intro⟩, step107064⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107065⟩, True.intro⟩, step107066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55110 : Forces 13 101 10 [1,0,2,0,5,0,6,9,8,0,3,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992628f1c83162882)] ?_
  decide +kernel

theorem step55111 : Forces 13 101 10 [1,0,2,0,5,0,6,0,8,9,3,4] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step24753 : Forces 13 101 9 [1,0,2,0,5,0,6,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step55106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55107⟩, True.intro⟩, step55108⟩, True.intro⟩, step55109⟩, True.intro⟩, step55110⟩, True.intro⟩, step55111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24754 : Forces 13 101 9 [1,0,2,0,5,0,6,0,0,8,3,4] [] Required := by
  refine priced 4 [(1,p 0x174c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step11108 : Forces 13 101 8 [1,0,2,0,5,0,6,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step24748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step24749⟩, True.intro⟩, step24750⟩, True.intro⟩, step24751⟩, True.intro⟩, step24752⟩, step24753⟩, step24754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4401 : Forces 13 101 7 [1,0,2,0,5,0,6,0,0,0,3,4] [] Required := by
  refine advance 10 12 ?_ step11108
  decide +kernel

theorem step24755 : Forces 13 101 9 [1,0,2,0,5,0,0,6,0,0,3,4] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step24756 : Forces 13 101 9 [1,8,2,0,5,0,0,6,0,0,3,4] [] Required := by
  refine priced 20 [(2,p 0x32c98941344831468c41852082902),(1,p 0x17252922318c),(1,p 0x252922318c),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step24757 : Forces 13 101 9 [1,0,2,8,5,0,0,6,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a09a6418a1cc4162882),(1,p 0x196494a09a2398a18c4122082),(1,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step55112 : Forces 13 101 10 [1,0,2,0,5,8,0,6,0,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step55113 : Forces 13 101 10 [1,9,2,0,5,8,0,6,0,0,3,4] [] Required := by
  refine priced 10000 [(1000,p 0x1964c4a0990730839468c41852082902),(333,p 0x194c94a039ce),(334,p 0x94a439ce),(2333,p 0x39ce)] ?_
  decide +kernel

theorem step55114 : Forces 13 101 10 [1,0,2,9,5,8,0,6,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step55115 : Forces 13 101 10 [1,0,2,0,5,8,9,6,0,0,3,4] [] Required := by
  refine priced 10001 [(85,p 0x1964c4a0624e312618929120831a3082),(169,p 0x1964c4a05a4e25261292911c831a3082),(339,p 0x1964c4a04a4e252612928f1883162882),(1187,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step55116 : Forces 13 101 10 [1,0,2,0,5,8,0,6,9,0,3,4] [] Required := by
  refine priced 9999 [(185,p 0x19314918a41324e612728f1c831a3082),(926,p 0x19314918a41324e610728d1883122082),(556,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step55117 : Forces 13 101 10 [1,0,2,0,5,8,0,6,0,9,3,4] [] Required := by
  refine priced 10002 [(333,p 0xc98941320e610728d1883162882),(334,p 0xc96941320e610728d1883122082),(1000,p 0xb92941120e60e728b14830e1882),(333,p 0x4a521ce70e1882)] ?_
  decide +kernel

theorem step24758 : Forces 13 101 9 [1,0,2,0,5,8,0,6,0,0,3,4] [] Required := by
  refine splitGap ?_ step55112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55113⟩, True.intro⟩, step55114⟩, True.intro⟩, True.intro⟩, step55115⟩, True.intro⟩, step55116⟩, step55117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55118 : Forces 13 101 10 [1,0,2,0,5,0,8,6,0,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step352906 : Forces 13 101 14 [1,9,2,0,5,0,8,6,0,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step352907 : Forces 13 101 14 [1,9,2,13,5,0,8,6,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step352908 : Forces 13 101 14 [1,9,2,0,5,13,8,6,0,0,3,4] [] Required := by
  refine priced 10000 [(3333,p 0x6532528162106),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step432848 : Forces 13 101 16 [1,9,2,0,5,0,8,6,13,0,3,4] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step432849 : Forces 13 101 16 [1,9,2,15,5,0,8,6,13,0,3,4] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step444678 : Forces 13 101 17 [1,9,2,0,5,15,8,6,13,0,3,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444679 : Forces 13 101 17 [1,9,2,16,5,15,8,6,13,0,3,4] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step444680 : Forces 13 101 17 [1,9,2,0,5,15,8,6,13,16,3,4] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step432850 : Forces 13 101 16 [1,9,2,0,5,15,8,6,13,0,3,4] [] Required := by
  refine splitGap ?_ step444678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444679⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432851 : Forces 13 101 16 [1,9,2,0,5,0,8,6,13,15,3,4] [] Required := by
  refine priced 9 [(1,p 0x44831468a41852082902)] ?_
  decide +kernel

theorem step405776 : Forces 13 101 15 [1,9,2,0,5,0,8,6,13,0,3,4] [] Required := by
  refine splitGap ?_ step432848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432849⟩, True.intro⟩, step432850⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352909 : Forces 13 101 14 [1,9,2,0,5,0,8,6,13,0,3,4] [] Required := by
  refine advance 6 8 ?_ step405776
  decide +kernel

theorem step352910 : Forces 13 101 14 [1,9,2,0,5,0,8,6,0,13,3,4] [] Required := by
  refine priced 11 [(1,p 0x64a4a04a4e44831458a41852082902),(1,p 0x992940f18c5162106),(2,p 0x94a4318c)] ?_
  decide +kernel

theorem step261917 : Forces 13 101 13 [1,9,2,0,5,0,8,6,0,0,3,4] [] Required := by
  refine splitGap ?_ step352906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step352907⟩, True.intro⟩, step352908⟩, True.intro⟩, True.intro⟩, step352909⟩, step352910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173649 : Forces 13 101 12 [1,9,2,0,5,0,8,6,0,0,3,4] [] Required := by
  refine advance 0 3 ?_ step261917
  decide +kernel

theorem step107067 : Forces 13 101 11 [1,9,2,0,5,0,8,6,0,0,3,4] [] Required := by
  refine advance 1 3 ?_ step173649
  decide +kernel

theorem step55119 : Forces 13 101 10 [1,9,2,0,5,0,8,6,0,0,3,4] [] Required := by
  refine advance 0 2 ?_ step107067
  decide +kernel

theorem step55120 : Forces 13 101 10 [1,0,2,9,5,0,8,6,0,0,3,4] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step55121 : Forces 13 101 10 [1,0,2,0,5,9,8,6,0,0,3,4] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step55122 : Forces 13 101 10 [1,0,2,0,5,0,8,6,9,0,3,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992628f1c83162882)] ?_
  decide +kernel

theorem step55123 : Forces 13 101 10 [1,0,2,0,5,0,8,6,0,9,3,4] [] Required := by
  refine priced 16 [(1,p 0xc98940b49c890628d1883162882),(1,p 0x5c94a088e628b14830e1882),(1,p 0x94a478c628910830e1882)] ?_
  decide +kernel

theorem step24759 : Forces 13 101 9 [1,0,2,0,5,0,8,6,0,0,3,4] [] Required := by
  refine splitGap ?_ step55118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55119⟩, True.intro⟩, step55120⟩, True.intro⟩, step55121⟩, True.intro⟩, True.intro⟩, step55122⟩, step55123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24760 : Forces 13 101 9 [1,0,2,0,5,0,0,6,8,0,3,4] [] Required := by
  refine priced 20 [(2,p 0x32629231482a990628d1883162882),(1,p 0x44d18c50e1882)] ?_
  decide +kernel

theorem step24761 : Forces 13 101 9 [1,0,2,0,5,0,0,6,0,8,3,4] [] Required := by
  refine priced 10000 [(278,p 0x1931282a990628d1883162882),(555,p 0x1931282a890628d1883162882),(278,p 0x1525282288e628b14830e1882),(556,p 0x94a489e318a10840e1882)] ?_
  decide +kernel

theorem step11109 : Forces 13 101 8 [1,0,2,0,5,0,0,6,0,0,3,4] [] Required := by
  refine splitGap ?_ step24755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step24756⟩, True.intro⟩, step24757⟩, True.intro⟩, step24758⟩, step24759⟩, True.intro⟩, step24760⟩, step24761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4402 : Forces 13 101 7 [1,0,2,0,5,0,0,6,0,0,3,4] [] Required := by
  refine advance 10 12 ?_ step11109
  decide +kernel

theorem step24762 : Forces 13 101 9 [1,0,2,0,5,0,0,0,6,0,3,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step24763 : Forces 13 101 9 [1,8,2,0,5,0,0,0,6,0,3,4] [] Required := by
  refine priced 80 [(2,p 0x3262926554c931478c41862083102),(1,p 0x3262925d54c831468a41852082902),(5,p 0x32629255344731468a41852082902),(16,p 0xa52889e318c)] ?_
  decide +kernel

theorem step24764 : Forces 13 101 9 [1,0,2,8,5,0,0,0,6,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x193149329a6418a1cc4162882),(1,p 0x193149269a2398a18c4122082),(1,p 0x18a51344f18c50e1882)] ?_
  decide +kernel

theorem step55124 : Forces 13 101 10 [1,0,2,0,5,8,0,0,6,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step55125 : Forces 13 101 10 [1,9,2,0,5,8,0,0,6,0,3,4] [] Required := by
  refine priced 10 [(1,p 0x1931492e990730739468c41852082902),(1,p 0x2d4a2239ce),(2,p 0x2239ce),(1,p 0x39ce)] ?_
  decide +kernel

theorem step55126 : Forces 13 101 10 [1,0,2,9,5,8,0,0,6,0,3,4] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step107068 : Forces 13 101 11 [1,0,2,0,5,8,9,0,6,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step107069 : Forces 13 101 11 [1,10,2,0,5,8,9,0,6,0,3,4] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step107070 : Forces 13 101 11 [1,0,2,10,5,8,9,0,6,0,3,4] [] Required := by
  refine collision 2 5 5 7 17 ?_
  decide +kernel

theorem step107071 : Forces 13 101 11 [1,0,2,0,5,8,9,10,6,0,3,4] [] Required := by
  refine priced 10002 [(247,p 0x326292314818a38f18831a3082),(123,p 0x19314918a40f18831a3082),(247,p 0x19314918a40f1883162882),(618,p 0xc98a48b14830e1882)] ?_
  decide +kernel

theorem step107072 : Forces 13 101 11 [1,0,2,0,5,8,9,0,6,10,3,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step55127 : Forces 13 101 10 [1,0,2,0,5,8,9,0,6,0,3,4] [] Required := by
  refine splitGap ?_ step107068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107069⟩, True.intro⟩, step107070⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107071⟩, True.intro⟩, step107072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55128 : Forces 13 101 10 [1,0,2,0,5,8,0,9,6,0,3,4] [] Required := by
  refine priced 9999 [(185,p 0x19314918a41324e612728f1c831a3082),(926,p 0x19314918a41324e610728d1883122082),(556,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step55129 : Forces 13 101 10 [1,0,2,0,5,8,0,0,6,9,3,4] [] Required := by
  refine priced 10000 [(48,p 0x65728e612729120831a3082),(104,p 0x65728e612728f1c831a3082),(48,p 0x65728e610728f1c831a3082),(19,p 0x65720e610728f1c83162882),(200,p 0x65720e610728d1883162882),(200,p 0x65520e610728d1883162882),(19,p 0x5d520e610728d1883162882),(19,p 0x5d120e60e728d1483162882),(57,p 0x5d120e60e728b1483122082),(38,p 0x55120e60e728b1483122082),(19,p 0x2a890730b1483122082),(915,p 0x2288e730910830e1882)] ?_
  decide +kernel

theorem step24765 : Forces 13 101 9 [1,0,2,0,5,8,0,0,6,0,3,4] [] Required := by
  refine splitGap ?_ step55124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55125⟩, True.intro⟩, step55126⟩, True.intro⟩, True.intro⟩, step55127⟩, step55128⟩, True.intro⟩, step55129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55130 : Forces 13 101 10 [1,0,2,0,5,0,8,0,6,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step55131 : Forces 13 101 10 [1,9,2,0,5,0,8,0,6,0,3,4] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e44731458a41842082102),(1666,p 0x8420318c)] ?_
  decide +kernel

theorem step55132 : Forces 13 101 10 [1,0,2,9,5,0,8,0,6,0,3,4] [] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step107073 : Forces 13 101 11 [1,0,2,0,5,9,8,0,6,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step432852 : Forces 13 101 16 [1,10,2,0,5,9,8,0,6,0,3,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step432853 : Forces 13 101 16 [1,10,2,15,5,9,8,0,6,0,3,4] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step444681 : Forces 13 101 17 [1,10,2,0,5,9,8,15,6,0,3,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444682 : Forces 13 101 17 [1,10,2,16,5,9,8,15,6,0,3,4] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step444683 : Forces 13 101 17 [1,10,2,0,5,9,8,15,6,16,3,4] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step432854 : Forces 13 101 16 [1,10,2,0,5,9,8,15,6,0,3,4] [] Required := by
  refine splitGap ?_ step444681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444682⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432855 : Forces 13 101 16 [1,10,2,0,5,9,8,0,6,15,3,4] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step405777 : Forces 13 101 15 [1,10,2,0,5,9,8,0,6,0,3,4] [] Required := by
  refine splitGap ?_ step432852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432853⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432854⟩, True.intro⟩, step432855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352911 : Forces 13 101 14 [1,10,2,0,5,9,8,0,6,0,3,4] [] Required := by
  refine advance 4 6 ?_ step405777
  decide +kernel

theorem step261918 : Forces 13 101 13 [1,10,2,0,5,9,8,0,6,0,3,4] [] Required := by
  refine advance 0 3 ?_ step352911
  decide +kernel

theorem step173650 : Forces 13 101 12 [1,10,2,0,5,9,8,0,6,0,3,4] [] Required := by
  refine advance 1 3 ?_ step261918
  decide +kernel

theorem step107074 : Forces 13 101 11 [1,10,2,0,5,9,8,0,6,0,3,4] [] Required := by
  refine advance 0 2 ?_ step173650
  decide +kernel

theorem step107075 : Forces 13 101 11 [1,0,2,10,5,9,8,0,6,0,3,4] [] Required := by
  refine collision 2 5 5 7 17 ?_
  decide +kernel

theorem step107076 : Forces 13 101 11 [1,0,2,0,5,9,8,10,6,0,3,4] [] Required := by
  refine priced 10002 [(247,p 0x326292314818a38f18831a3082),(123,p 0x19314918a40f18831a3082),(247,p 0x19314918a40f1883162882),(618,p 0xc98a48b14830e1882)] ?_
  decide +kernel

theorem step107077 : Forces 13 101 11 [1,0,2,0,5,9,8,0,6,10,3,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step55133 : Forces 13 101 10 [1,0,2,0,5,9,8,0,6,0,3,4] [] Required := by
  refine splitGap ?_ step107073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107074⟩, True.intro⟩, step107075⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107076⟩, True.intro⟩, step107077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55134 : Forces 13 101 10 [1,0,2,0,5,0,8,9,6,0,3,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992628f1c83162882)] ?_
  decide +kernel

theorem step55135 : Forces 13 101 10 [1,0,2,0,5,0,8,0,6,9,3,4] [] Required := by
  refine priced 10000 [(48,p 0x64b41ca92629120831a3082),(104,p 0x64b41ca92628f1c831a3082),(48,p 0x64b41ca90628f1c831a3082),(19,p 0x64b41c890628f1c83162882),(200,p 0x64b41c890628d1883162882),(200,p 0x64a41c890628d1883162882),(19,p 0x5ca41c890628d1883162882),(19,p 0x5c841c88e628d1483162882),(57,p 0x5c841c88e628b1483122082),(38,p 0x54841c88e628b1483122082),(19,p 0x54841c88c628b1483122082),(915,p 0x44841c78c628910830e1882)] ?_
  decide +kernel

theorem step24766 : Forces 13 101 9 [1,0,2,0,5,0,8,0,6,0,3,4] [] Required := by
  refine splitGap ?_ step55130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55131⟩, True.intro⟩, step55132⟩, True.intro⟩, step55133⟩, True.intro⟩, step55134⟩, True.intro⟩, step55135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24767 : Forces 13 101 9 [1,0,2,0,5,0,0,8,6,0,3,4] [] Required := by
  refine priced 20 [(2,p 0x32629231482a990628d1883162882),(1,p 0x44d18c50e1882)] ?_
  decide +kernel

theorem step24768 : Forces 13 101 9 [1,0,2,0,5,0,0,0,6,8,3,4] [] Required := by
  refine priced 10000 [(48,p 0xcaea92629120831a3082),(104,p 0xcaea92628f1c831a3082),(48,p 0xcaea90628f1c831a3082),(19,p 0xcae890628f1c83162882),(200,p 0xcae890628d1883162882),(200,p 0xcaa890628d1883162882),(19,p 0xbaa890628d1883162882),(19,p 0xba288e628d1483162882),(57,p 0xba288e628b1483122082),(38,p 0xaa288e628b1483122082),(19,p 0xaa288c628b1483122082),(915,p 0x8a278c628910830e1882)] ?_
  decide +kernel

theorem step11110 : Forces 13 101 8 [1,0,2,0,5,0,0,0,6,0,3,4] [] Required := by
  refine splitGap ?_ step24762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step24763⟩, True.intro⟩, step24764⟩, True.intro⟩, step24765⟩, step24766⟩, step24767⟩, True.intro⟩, step24768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4403 : Forces 13 101 7 [1,0,2,0,5,0,0,0,6,0,3,4] [] Required := by
  refine advance 10 12 ?_ step11110
  decide +kernel

theorem step4404 : Forces 13 101 7 [1,0,2,0,5,0,0,0,0,6,3,4] [] Required := by
  refine priced 10004 [(417,p 0x32cae890628d1883162882),(139,p 0x32ca6890628d1883162882),(555,p 0x2e9a288e628b14830e1882),(556,p 0x2a9a278e628b14830e1882),(277,p 0x4d13cd18c50e1882)] ?_
  decide +kernel

theorem step1551 : Forces 13 101 6 [1,0,2,0,5,0,0,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step4397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4398⟩, True.intro⟩, step4399⟩, True.intro⟩, step4400⟩, step4401⟩, step4402⟩, step4403⟩, step4404⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
