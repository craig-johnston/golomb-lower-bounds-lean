import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31138 : Forces 13 101 9 [1,0,6,0,0,0,4,0,7,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step121125 : Forces 13 101 11 [1,8,6,0,0,0,4,0,7,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step121126 : Forces 13 101 11 [1,8,6,10,0,0,4,0,7,0,2,3] [] Required := by
  refine priced 5 [(1,p 0x64b52499283913c52902946)] ?_
  decide +kernel

theorem step193073 : Forces 13 101 12 [1,8,6,0,10,0,4,0,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step281442 : Forces 13 101 13 [1,8,6,11,10,0,4,0,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step281443 : Forces 13 101 13 [1,8,6,11,10,12,4,0,7,0,2,3] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step364623 : Forces 13 101 14 [1,8,6,11,10,0,4,12,7,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step364624 : Forces 13 101 14 [1,8,6,11,10,13,4,12,7,0,2,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step364625 : Forces 13 101 14 [1,8,6,11,10,0,4,12,7,13,2,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step281444 : Forces 13 101 13 [1,8,6,11,10,0,4,12,7,0,2,3] [] Required := by
  refine splitGap ?_ step364623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364624⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281445 : Forces 13 101 13 [1,8,6,11,10,0,4,0,7,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step193074 : Forces 13 101 12 [1,8,6,11,10,0,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step281442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281443⟩, True.intro⟩, step281444⟩, True.intro⟩, step281445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193075 : Forces 13 101 12 [1,8,6,0,10,11,4,0,7,0,2,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step193076 : Forces 13 101 12 [1,8,6,0,10,0,4,11,7,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step193077 : Forces 13 101 12 [1,8,6,0,10,0,4,0,7,11,2,3] [] Required := by
  refine priced 3 [(1,p 0x990838f18c5162106)] ?_
  decide +kernel

theorem step121127 : Forces 13 101 11 [1,8,6,0,10,0,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step193073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step193074⟩, True.intro⟩, step193075⟩, True.intro⟩, step193076⟩, True.intro⟩, step193077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121128 : Forces 13 101 11 [1,8,6,0,0,10,4,0,7,0,2,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step121129 : Forces 13 101 11 [1,8,6,0,0,0,4,10,7,0,2,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step121130 : Forces 13 101 11 [1,8,6,0,0,0,4,0,7,10,2,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step65970 : Forces 13 101 10 [1,8,6,0,0,0,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step121125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121126⟩, step121127⟩, step121128⟩, True.intro⟩, step121129⟩, True.intro⟩, step121130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31139 : Forces 13 101 9 [1,8,6,0,0,0,4,0,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step65970
  decide +kernel

theorem step65971 : Forces 13 101 10 [1,0,6,8,0,0,4,0,7,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a2394814a3162882),(1,p 0x193149264a0e44f18a4122082),(1,p 0x314a26420e3cd14a40e1882)] ?_
  decide +kernel

theorem step65972 : Forces 13 101 10 [1,9,6,8,0,0,4,0,7,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step65973 : Forces 13 101 10 [1,0,6,8,9,0,4,0,7,0,2,3] [] Required := by
  refine priced 10001 [(49,p 0x19314932620e4c931441881cc3162882),(370,p 0x19314932620e4c8314398818c3162882),(49,p 0x193149325a0e4c8314398818c3162882),(739,p 0xc98a493250722398a1cc4162882),(172,p 0x21080a1082)] ?_
  decide +kernel

theorem step65974 : Forces 13 101 10 [1,0,6,8,0,9,4,0,7,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e314818a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step65975 : Forces 13 101 10 [1,0,6,8,0,0,4,9,7,0,2,3] [] Required := by
  refine priced 10000 [(263,p 0x19314918a40c51c9a641481ca3162882),(263,p 0x64c52499e294814a3122082),(790,p 0x64b52489e294814a3122082),(263,p 0x64b52489a294814a3122082)] ?_
  decide +kernel

theorem step65976 : Forces 13 101 10 [1,0,6,8,0,0,4,0,7,9,2,3] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step31140 : Forces 13 101 9 [1,0,6,8,0,0,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step65971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65972⟩, True.intro⟩, True.intro⟩, step65973⟩, step65974⟩, True.intro⟩, step65975⟩, True.intro⟩, step65976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65977 : Forces 13 101 10 [1,0,6,0,8,0,4,0,7,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step193078 : Forces 13 101 12 [1,9,6,0,8,0,4,0,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step281446 : Forces 13 101 13 [1,9,6,11,8,0,4,0,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step281447 : Forces 13 101 13 [1,9,6,11,8,12,4,0,7,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step281448 : Forces 13 101 13 [1,9,6,11,8,0,4,12,7,0,2,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step281449 : Forces 13 101 13 [1,9,6,11,8,0,4,0,7,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step193079 : Forces 13 101 12 [1,9,6,11,8,0,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step281446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281447⟩, True.intro⟩, step281448⟩, True.intro⟩, step281449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193080 : Forces 13 101 12 [1,9,6,0,8,11,4,0,7,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step193081 : Forces 13 101 12 [1,9,6,0,8,0,4,11,7,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step193082 : Forces 13 101 12 [1,9,6,0,8,0,4,0,7,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step121131 : Forces 13 101 11 [1,9,6,0,8,0,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step193078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step193079⟩, True.intro⟩, step193080⟩, True.intro⟩, step193081⟩, True.intro⟩, step193082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65978 : Forces 13 101 10 [1,9,6,0,8,0,4,0,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step121131
  decide +kernel

theorem step65979 : Forces 13 101 10 [1,0,6,9,8,0,4,0,7,0,2,3] [] Required := by
  refine priced 10002 [(541,p 0x193149325a0e4c831439881cc3162882),(675,p 0xc98a493250722398a18c4162882),(135,p 0x21080a1082)] ?_
  decide +kernel

theorem step121132 : Forces 13 101 11 [1,0,6,0,8,9,4,0,7,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step121133 : Forces 13 101 11 [1,10,6,0,8,9,4,0,7,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step121134 : Forces 13 101 11 [1,0,6,10,8,9,4,0,7,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step121135 : Forces 13 101 11 [1,0,6,0,8,9,4,10,7,0,2,3] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step121136 : Forces 13 101 11 [1,0,6,0,8,9,4,0,7,10,2,3] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step65980 : Forces 13 101 10 [1,0,6,0,8,9,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step121132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121133⟩, True.intro⟩, step121134⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121135⟩, True.intro⟩, step121136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65981 : Forces 13 101 10 [1,0,6,0,8,0,4,9,7,0,2,3] [] Required := by
  refine priced 9997 [(417,p 0x19314918a40c51c99262911c83162882),(416,p 0x19314918a40c51c992628f1883162882)] ?_
  decide +kernel

theorem step65982 : Forces 13 101 10 [1,0,6,0,8,0,4,0,7,9,2,3] [] Required := by
  refine priced 10000 [(357,p 0x64c41c990628f1c83162882),(357,p 0x4c841c78e628d14830e1882),(1429,p 0x1321071e318a14840e1882)] ?_
  decide +kernel

theorem step31141 : Forces 13 101 9 [1,0,6,0,8,0,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step65977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65978⟩, True.intro⟩, step65979⟩, True.intro⟩, step65980⟩, True.intro⟩, step65981⟩, True.intro⟩, step65982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65983 : Forces 13 101 10 [1,0,6,0,0,8,4,0,7,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step193083 : Forces 13 101 12 [1,9,6,0,0,8,4,0,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step193084 : Forces 13 101 12 [1,9,6,11,0,8,4,0,7,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x3262924c941c4a0c3c72902946),(834,p 0x3262924c941c4a0c3c52902946)] ?_
  decide +kernel

theorem step364626 : Forces 13 101 14 [1,9,6,0,11,8,4,0,7,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step364627 : Forces 13 101 14 [1,9,6,13,11,8,4,0,7,0,2,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step411938 : Forces 13 101 15 [1,9,6,0,11,8,4,13,7,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411939 : Forces 13 101 15 [1,9,6,14,11,8,4,13,7,0,2,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step411940 : Forces 13 101 15 [1,9,6,0,11,8,4,13,7,14,2,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step364628 : Forces 13 101 14 [1,9,6,0,11,8,4,13,7,0,2,3] [] Required := by
  refine splitGap ?_ step411938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364629 : Forces 13 101 14 [1,9,6,0,11,8,4,0,7,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step281450 : Forces 13 101 13 [1,9,6,0,11,8,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step364626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step364627⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364628⟩, True.intro⟩, step364629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193085 : Forces 13 101 12 [1,9,6,0,11,8,4,0,7,0,2,3] [] Required := by
  refine advance 5 7 ?_ step281450
  decide +kernel

theorem step193086 : Forces 13 101 12 [1,9,6,0,0,8,4,11,7,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step193087 : Forces 13 101 12 [1,9,6,0,0,8,4,0,7,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step121137 : Forces 13 101 11 [1,9,6,0,0,8,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step193083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step193084⟩, step193085⟩, True.intro⟩, True.intro⟩, step193086⟩, True.intro⟩, step193087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65984 : Forces 13 101 10 [1,9,6,0,0,8,4,0,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step121137
  decide +kernel

theorem step65985 : Forces 13 101 10 [1,0,6,9,0,8,4,0,7,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e314818a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step121138 : Forces 13 101 11 [1,0,6,0,9,8,4,0,7,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step121139 : Forces 13 101 11 [1,10,6,0,9,8,4,0,7,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step121140 : Forces 13 101 11 [1,0,6,10,9,8,4,0,7,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step121141 : Forces 13 101 11 [1,0,6,0,9,8,4,10,7,0,2,3] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step121142 : Forces 13 101 11 [1,0,6,0,9,8,4,0,7,10,2,3] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step65986 : Forces 13 101 10 [1,0,6,0,9,8,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step121138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121139⟩, True.intro⟩, step121140⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121141⟩, True.intro⟩, step121142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65987 : Forces 13 101 10 [1,0,6,0,0,8,4,9,7,0,2,3] [] Required := by
  refine priced 10004 [(455,p 0x19314918a40c51c528c4d11c83162882),(454,p 0x325a923cb1083122082),(909,p 0x5a9434910830e1882)] ?_
  decide +kernel

theorem step65988 : Forces 13 101 10 [1,0,6,0,0,8,4,0,7,9,2,3] [] Required := by
  refine priced 9998 [(294,p 0x64a41c4a0c44f1883122082),(882,p 0x4c841c420c3cb10830e1882),(883,p 0x22420e34910830a1082),(588,p 0x421034910830a1082),(882,p 0x42102c910830a1082)] ?_
  decide +kernel

theorem step31142 : Forces 13 101 9 [1,0,6,0,0,8,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step65983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65984⟩, True.intro⟩, step65985⟩, step65986⟩, True.intro⟩, True.intro⟩, step65987⟩, True.intro⟩, step65988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65989 : Forces 13 101 10 [1,0,6,0,0,0,4,8,7,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x19314918a41344f1483162882),(1,p 0xc98a4913cd1083122082),(1,p 0x62943cd14840e1882)] ?_
  decide +kernel

theorem step65990 : Forces 13 101 10 [1,9,6,0,0,0,4,8,7,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step65991 : Forces 13 101 10 [1,0,6,9,0,0,4,8,7,0,2,3] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step65992 : Forces 13 101 10 [1,0,6,0,9,0,4,8,7,0,2,3] [] Required := by
  refine priced 9997 [(417,p 0x19314918a40c51c99262911c83162882),(416,p 0x19314918a40c51c992628f1883162882)] ?_
  decide +kernel

theorem step65993 : Forces 13 101 10 [1,0,6,0,0,9,4,8,7,0,2,3] [] Required := by
  refine priced 10004 [(455,p 0x19314918a40c51c528c4d11c83162882),(454,p 0x325a923cb1083122082),(909,p 0x5a9434910830e1882)] ?_
  decide +kernel

theorem step65994 : Forces 13 101 10 [1,0,6,0,0,0,4,8,7,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x1344f1483162882),(1,p 0x113cd1083122082),(1,p 0x3cd14840e1882)] ?_
  decide +kernel

theorem step31143 : Forces 13 101 9 [1,0,6,0,0,0,4,8,7,0,2,3] [] Required := by
  refine splitGap ?_ step65989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65990⟩, True.intro⟩, step65991⟩, step65992⟩, step65993⟩, True.intro⟩, True.intro⟩, True.intro⟩, step65994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31144 : Forces 13 101 9 [1,0,6,0,0,0,4,0,7,8,2,3] [] Required := by
  refine priced 10 [(1,p 0x99283913cb1483122082),(1,p 0x99283913cb14830e1882)] ?_
  decide +kernel

theorem step14167 : Forces 13 101 8 [1,0,6,0,0,0,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step31138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31139⟩, True.intro⟩, step31140⟩, step31141⟩, step31142⟩, True.intro⟩, step31143⟩, True.intro⟩, step31144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31145 : Forces 13 101 9 [1,0,6,0,0,0,4,0,0,7,2,3] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f1483162882),(1,p 0x3299283913cd1083122082),(1,p 0x9a6420e3cd14840e1882)] ?_
  decide +kernel

theorem step31146 : Forces 13 101 9 [1,8,6,0,0,0,4,0,0,7,2,3] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step31147 : Forces 13 101 9 [1,0,6,8,0,0,4,0,0,7,2,3] [] Required := by
  refine priced 10002 [(323,p 0x1964c41c9a239481ca3162882),(322,p 0x195c941c89e314814a3122082),(484,p 0x194c841c89e314814a3122082),(484,p 0x9a2420e3cb14a40e1882),(322,p 0x26890838f14a50a1082)] ?_
  decide +kernel

theorem step121143 : Forces 13 101 11 [1,0,6,0,8,0,4,0,0,7,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step121144 : Forces 13 101 11 [1,10,6,0,8,0,4,0,0,7,2,3] [] Required := by
  refine priced 10001 [(1667,p 0x32890838f1cc5162106),(3333,p 0x2689083863182108),(1667,p 0x2108)] ?_
  decide +kernel

theorem step121145 : Forces 13 101 11 [1,0,6,10,8,0,4,0,0,7,2,3] [] Required := by
  refine priced 10003 [(469,p 0xcb2620e44831439881cc3162882),(625,p 0x653250722398a18c4122082),(156,p 0x26890838f1cc50e1882),(469,p 0x9a2420e1cc60e1882)] ?_
  decide +kernel

theorem step121146 : Forces 13 101 11 [1,0,6,0,8,10,4,0,0,7,2,3] [] Required := by
  refine priced 10000 [(357,p 0xcb2620e250610828f1c83162882),(893,p 0x653210710830b14830e1882),(893,p 0x26890838910830e1882)] ?_
  decide +kernel

theorem step193088 : Forces 13 101 12 [1,0,6,0,8,0,4,10,0,7,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step193089 : Forces 13 101 12 [1,11,6,0,8,0,4,10,0,7,2,3] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step193090 : Forces 13 101 12 [1,0,6,11,8,0,4,10,0,7,2,3] [] Required := by
  refine priced 10000 [(833,p 0x64c4a05a4e44831439881cc3162882),(417,p 0x12948f18c50e1882),(417,p 0x4a5218c60e1882)] ?_
  decide +kernel

theorem step193091 : Forces 13 101 12 [1,0,6,0,8,11,4,10,0,7,2,3] [] Required := by
  refine priced 20 [(1,p 0x326250312712930f1c83162882),(1,p 0xc92940b14830e1882),(2,p 0x12948910830e1882)] ?_
  decide +kernel

theorem step193092 : Forces 13 101 12 [1,0,6,0,8,0,4,10,11,7,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step121147 : Forces 13 101 11 [1,0,6,0,8,0,4,10,0,7,2,3] [] Required := by
  refine splitGap ?_ step193088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step193089⟩, True.intro⟩, step193090⟩, True.intro⟩, step193091⟩, True.intro⟩, True.intro⟩, step193092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121148 : Forces 13 101 11 [1,0,6,0,8,0,4,0,10,7,2,3] [] Required := by
  refine priced 10001 [(588,p 0x54941c78e628d14830e1882),(1177,p 0x54941c78e628b14830e1882),(588,p 0x44841c78e628b14830e1882)] ?_
  decide +kernel

theorem step65995 : Forces 13 101 10 [1,0,6,0,8,0,4,0,0,7,2,3] [] Required := by
  refine splitGap ?_ step121143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121144⟩, True.intro⟩, step121145⟩, True.intro⟩, step121146⟩, True.intro⟩, step121147⟩, step121148⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31148 : Forces 13 101 9 [1,0,6,0,8,0,4,0,0,7,2,3] [] Required := by
  refine advance 9 11 ?_ step65995
  decide +kernel

theorem step31149 : Forces 13 101 9 [1,0,6,0,0,8,4,0,0,7,2,3] [] Required := by
  refine collision 5 7 9 12 12 ?_
  decide +kernel

theorem step31150 : Forces 13 101 9 [1,0,6,0,0,0,4,8,0,7,2,3] [] Required := by
  refine collision 6 8 9 12 12 ?_
  decide +kernel

theorem step31151 : Forces 13 101 9 [1,0,6,0,0,0,4,0,8,7,2,3] [] Required := by
  refine priced 10 [(1,p 0x99283913cb1483122082),(1,p 0x99283913cb14830e1882)] ?_
  decide +kernel

theorem step14168 : Forces 13 101 8 [1,0,6,0,0,0,4,0,0,7,2,3] [] Required := by
  refine splitGap ?_ step31145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31146⟩, True.intro⟩, step31147⟩, step31148⟩, step31149⟩, True.intro⟩, step31150⟩, step31151⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14169 : Forces 13 101 8 [1,0,0,6,0,0,4,0,0,0,2,3] [7] Required := by
  refine priced 18 [(1,p 0xcb2c9283934472905962882),(1,p 0xcb299283913c62904922082),(1,p 0xca6990838f34529038e1882)] ?_
  decide +kernel

end Pure13L101
