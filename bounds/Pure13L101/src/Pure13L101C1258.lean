import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step79057 : Forces 13 101 10 [1,0,7,0,0,3,5,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f1483162882),(1,p 0x6594c941c420c3cd1083122082),(1,p 0xca6990838d14840e1882)] ?_
  decide +kernel

theorem step216474 : Forces 13 101 12 [1,9,7,0,0,3,5,0,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062278a41852082902),(1,p 0x32ca64a0e21061e68841842082102),(1,p 0x194d321071a2908)] ?_
  decide +kernel

theorem step309279 : Forces 13 101 13 [1,9,7,11,0,3,5,0,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step309280 : Forces 13 101 13 [1,9,7,11,12,3,5,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a),(1,p 0x6594c941c420c),(1,p 0x329a6420e)] ?_
  decide +kernel

theorem step309281 : Forces 13 101 13 [1,9,7,11,0,3,5,12,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step381146 : Forces 13 101 14 [1,9,7,11,0,3,5,0,12,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step381147 : Forces 13 101 14 [1,9,7,11,13,3,5,0,12,0,4,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step381148 : Forces 13 101 14 [1,9,7,11,0,3,5,13,12,0,4,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step381149 : Forces 13 101 14 [1,9,7,11,0,3,5,0,12,13,4,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step309282 : Forces 13 101 13 [1,9,7,11,0,3,5,0,12,0,4,2] [] Required := by
  refine splitGap ?_ step381146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381147⟩, True.intro⟩, True.intro⟩, step381148⟩, True.intro⟩, step381149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309283 : Forces 13 101 13 [1,9,7,11,0,3,5,0,0,12,4,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step216475 : Forces 13 101 12 [1,9,7,11,0,3,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step309279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309280⟩, True.intro⟩, True.intro⟩, step309281⟩, step309282⟩, step309283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216476 : Forces 13 101 12 [1,9,7,0,11,3,5,0,0,0,4,2] [] Required := by
  refine priced 33 [(2,p 0x19653250712830841478c41842082102),(4,p 0x329a6420e2106162106),(3,p 0x194c84202108)] ?_
  decide +kernel

theorem step216477 : Forces 13 101 12 [1,9,7,0,0,3,5,11,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step309284 : Forces 13 101 13 [1,9,7,0,0,3,5,0,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step381150 : Forces 13 101 14 [1,9,7,12,0,3,5,0,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step381151 : Forces 13 101 14 [1,9,7,12,13,3,5,0,11,0,4,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step381152 : Forces 13 101 14 [1,9,7,12,0,3,5,13,11,0,4,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step381153 : Forces 13 101 14 [1,9,7,12,0,3,5,0,11,13,4,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step309285 : Forces 13 101 13 [1,9,7,12,0,3,5,0,11,0,4,2] [] Required := by
  refine splitGap ?_ step381150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381151⟩, True.intro⟩, True.intro⟩, step381152⟩, True.intro⟩, step381153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309286 : Forces 13 101 13 [1,9,7,0,12,3,5,0,11,0,4,2] [] Required := by
  refine priced 10003 [(667,p 0xc98a493250712830841478c41842082102),(1333,p 0x314a22420e2106122106),(667,p 0x18a5112107122106)] ?_
  decide +kernel

theorem step309287 : Forces 13 101 13 [1,9,7,0,0,3,5,12,11,0,4,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step309288 : Forces 13 101 13 [1,9,7,0,0,3,5,0,11,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step216478 : Forces 13 101 12 [1,9,7,0,0,3,5,0,11,0,4,2] [] Required := by
  refine splitGap ?_ step309284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step309285⟩, step309286⟩, True.intro⟩, True.intro⟩, step309287⟩, True.intro⟩, step309288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216479 : Forces 13 101 12 [1,9,7,0,0,3,5,0,0,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step139392 : Forces 13 101 11 [1,9,7,0,0,3,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step216474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step216475⟩, step216476⟩, True.intro⟩, True.intro⟩, step216477⟩, step216478⟩, step216479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79058 : Forces 13 101 10 [1,9,7,0,0,3,5,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step139392
  decide +kernel

theorem step139393 : Forces 13 101 11 [1,0,7,9,0,3,5,0,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step309289 : Forces 13 101 13 [1,10,7,9,0,3,5,0,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step309290 : Forces 13 101 13 [1,10,7,9,12,3,5,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a),(1,p 0x6594c941c420c),(1,p 0x329a6420e)] ?_
  decide +kernel

theorem step309291 : Forces 13 101 13 [1,10,7,9,0,3,5,12,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step381154 : Forces 13 101 14 [1,10,7,9,0,3,5,0,12,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step381155 : Forces 13 101 14 [1,10,7,9,13,3,5,0,12,0,4,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step381156 : Forces 13 101 14 [1,10,7,9,0,3,5,13,12,0,4,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step381157 : Forces 13 101 14 [1,10,7,9,0,3,5,0,12,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step309292 : Forces 13 101 13 [1,10,7,9,0,3,5,0,12,0,4,2] [] Required := by
  refine splitGap ?_ step381154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381155⟩, True.intro⟩, True.intro⟩, step381156⟩, True.intro⟩, step381157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309293 : Forces 13 101 13 [1,10,7,9,0,3,5,0,0,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step216480 : Forces 13 101 12 [1,10,7,9,0,3,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step309289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309290⟩, True.intro⟩, True.intro⟩, step309291⟩, step309292⟩, step309293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139394 : Forces 13 101 11 [1,10,7,9,0,3,5,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step216480
  decide +kernel

theorem step139395 : Forces 13 101 11 [1,0,7,9,10,3,5,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step216481 : Forces 13 101 12 [1,0,7,9,0,3,5,10,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step216482 : Forces 13 101 12 [1,11,7,9,0,3,5,10,0,0,4,2] [] Required := by
  refine collision 1 3 5 8 18 ?_
  decide +kernel

theorem step216483 : Forces 13 101 12 [1,0,7,9,11,3,5,10,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step216484 : Forces 13 101 12 [1,0,7,9,0,3,5,10,11,0,4,2] [] Required := by
  refine priced 9996 [(104,p 0xc98a48c520628e314626494820a31e3882),(313,p 0x1931491e314818a3122082),(833,p 0xc98a48f18a4122082),(312,p 0xc96a48f18a4122082)] ?_
  decide +kernel

theorem step216485 : Forces 13 101 12 [1,0,7,9,0,3,5,10,0,11,4,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step139396 : Forces 13 101 11 [1,0,7,9,0,3,5,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step216481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step216482⟩, True.intro⟩, True.intro⟩, step216483⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216484⟩, step216485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139397 : Forces 13 101 11 [1,0,7,9,0,3,5,0,10,0,4,2] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e394814a3122082),(834,p 0xc98a493250712830f18a4122082)] ?_
  decide +kernel

theorem step139398 : Forces 13 101 11 [1,0,7,9,0,3,5,0,0,10,4,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step79059 : Forces 13 101 10 [1,0,7,9,0,3,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step139393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139394⟩, True.intro⟩, True.intro⟩, step139395⟩, True.intro⟩, True.intro⟩, step139396⟩, step139397⟩, step139398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79060 : Forces 13 101 10 [1,0,7,0,9,3,5,0,0,0,4,2] [] Required := by
  refine priced 10002 [(667,p 0x32ca64a0e250610828f1883122082),(166,p 0x19653210710830b10830e1882),(1167,p 0x19553210710830b10830e1882),(333,p 0x1525290a1082)] ?_
  decide +kernel

theorem step79061 : Forces 13 101 10 [1,0,7,0,0,3,5,9,0,0,4,2] [] Required := by
  refine priced 10002 [(152,p 0x32c98940c49c624c55320831e3882),(252,p 0x32c98940c49c624c4d120831a3082),(1263,p 0xca64a5034910830e1882),(303,p 0x4a5210840a1082)] ?_
  decide +kernel

theorem step139399 : Forces 13 101 11 [1,0,7,0,0,3,5,0,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step309294 : Forces 13 101 13 [1,10,7,0,0,3,5,0,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step381158 : Forces 13 101 14 [1,10,7,12,0,3,5,0,9,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step381159 : Forces 13 101 14 [1,10,7,12,13,3,5,0,9,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x64c5249928388418420a)] ?_
  decide +kernel

theorem step381160 : Forces 13 101 14 [1,10,7,12,0,3,5,13,9,0,4,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step381161 : Forces 13 101 14 [1,10,7,12,0,3,5,0,9,13,4,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step309295 : Forces 13 101 13 [1,10,7,12,0,3,5,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step381158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381159⟩, True.intro⟩, True.intro⟩, step381160⟩, True.intro⟩, step381161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381162 : Forces 13 101 14 [1,10,7,0,12,3,5,0,9,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step381163 : Forces 13 101 14 [1,10,7,13,12,3,5,0,9,0,4,2] [] Required := by
  refine collision 2 4 4 7 20 ?_
  decide +kernel

theorem step381164 : Forces 13 101 14 [1,10,7,0,12,3,5,13,9,0,4,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step381165 : Forces 13 101 14 [1,10,7,0,12,3,5,0,9,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step309296 : Forces 13 101 13 [1,10,7,0,12,3,5,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step381162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381163⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381164⟩, True.intro⟩, step381165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309297 : Forces 13 101 13 [1,10,7,0,0,3,5,12,9,0,4,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step309298 : Forces 13 101 13 [1,10,7,0,0,3,5,0,9,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step216486 : Forces 13 101 12 [1,10,7,0,0,3,5,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step309294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step309295⟩, step309296⟩, True.intro⟩, True.intro⟩, step309297⟩, True.intro⟩, step309298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139400 : Forces 13 101 11 [1,10,7,0,0,3,5,0,9,0,4,2] [] Required := by
  refine advance 0 2 ?_ step216486
  decide +kernel

theorem step139401 : Forces 13 101 11 [1,0,7,10,0,3,5,0,9,0,4,2] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e394814a3122082),(834,p 0xc98a493250712830f18a4122082)] ?_
  decide +kernel

theorem step216487 : Forces 13 101 12 [1,0,7,0,10,3,5,0,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step216488 : Forces 13 101 12 [1,11,7,0,10,3,5,0,9,0,4,2] [] Required := by
  refine collision 1 3 4 7 18 ?_
  decide +kernel

theorem step216489 : Forces 13 101 12 [1,0,7,11,10,3,5,0,9,0,4,2] [] Required := by
  refine collision 2 4 4 7 18 ?_
  decide +kernel

theorem step216490 : Forces 13 101 12 [1,0,7,0,10,3,5,11,9,0,4,2] [] Required := by
  refine priced 10005 [(455,p 0x326292314814a38f1c83162882),(909,p 0xc98a48d14830e1882)] ?_
  decide +kernel

theorem step216491 : Forces 13 101 12 [1,0,7,0,10,3,5,0,9,11,4,2] [] Required := by
  refine priced 4 [(1,p 0x13210710830d10830e1882)] ?_
  decide +kernel

theorem step139402 : Forces 13 101 11 [1,0,7,0,10,3,5,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step216487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step216488⟩, True.intro⟩, step216489⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216490⟩, True.intro⟩, step216491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139403 : Forces 13 101 11 [1,0,7,0,0,3,5,10,9,0,4,2] [] Required := by
  refine priced 10007 [(233,p 0x19314918a40c51c628c55320831e3882),(814,p 0x3262923cd1083122082),(348,p 0x3252923c910830e1882)] ?_
  decide +kernel

theorem step139404 : Forces 13 101 11 [1,0,7,0,0,3,5,0,9,10,4,2] [] Required := by
  refine priced 50 [(2,p 0x54941c4a0c3cf1883122082),(3,p 0x4c941c420c3cd1083122082),(1,p 0x4c941c420c3cb10830e1882),(3,p 0x4c841c420c3cb10830e1882),(1,p 0x4c841c420c3c910830e1882)] ?_
  decide +kernel

theorem step79062 : Forces 13 101 10 [1,0,7,0,0,3,5,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step139399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139400⟩, True.intro⟩, step139401⟩, step139402⟩, True.intro⟩, True.intro⟩, step139403⟩, True.intro⟩, step139404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139405 : Forces 13 101 11 [1,0,7,0,0,3,5,0,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f1483162882),(1,p 0x194c941c420c3cd1083122082),(1,p 0x26990838d14840e1882)] ?_
  decide +kernel

theorem step139406 : Forces 13 101 11 [1,10,7,0,0,3,5,0,0,9,4,2] [] Required := by
  refine priced 8 [(1,p 0xca64a0e21061e68841842082102),(1,p 0x2a89083884187922106)] ?_
  decide +kernel

theorem step216492 : Forces 13 101 12 [1,0,7,10,0,3,5,0,0,9,4,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e250622394814a3162882),(1,p 0x653250710830f18a4122082),(1,p 0x26990838d14a40e1882)] ?_
  decide +kernel

theorem step216493 : Forces 13 101 12 [1,11,7,10,0,3,5,0,0,9,4,2] [] Required := by
  refine priced 16 [(2,p 0xca64a0e21061e3148),(1,p 0xaa2420e21061e2948),(1,p 0x2a8908388418314a)] ?_
  decide +kernel

theorem step216494 : Forces 13 101 12 [1,0,7,10,11,3,5,0,0,9,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c2105162882),(1,p 0xca64a0e2106122082),(1,p 0x4d321070e1882)] ?_
  decide +kernel

theorem step216495 : Forces 13 101 12 [1,0,7,10,0,3,5,11,0,9,4,2] [] Required := by
  refine priced 50 [(3,p 0x64c4a0524e25262239481ca3122082),(2,p 0x19252812938f18a4122082),(5,p 0x4a5218a50e1882)] ?_
  decide +kernel

theorem step216496 : Forces 13 101 12 [1,0,7,10,0,3,5,0,11,9,4,2] [] Required := by
  refine priced 4 [(1,p 0x13210710830f14a40e1882)] ?_
  decide +kernel

theorem step139407 : Forces 13 101 11 [1,0,7,10,0,3,5,0,0,9,4,2] [] Required := by
  refine splitGap ?_ step216492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step216493⟩, True.intro⟩, True.intro⟩, step216494⟩, True.intro⟩, True.intro⟩, step216495⟩, step216496⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139408 : Forces 13 101 11 [1,0,7,0,10,3,5,0,0,9,4,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step139409 : Forces 13 101 11 [1,0,7,0,0,3,5,10,0,9,4,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step139410 : Forces 13 101 11 [1,0,7,0,0,3,5,0,10,9,4,2] [] Required := by
  refine priced 50 [(2,p 0x54941c4a0c3cf1883122082),(3,p 0x4c941c420c3cd1083122082),(1,p 0x4c941c420c3cb10830e1882),(3,p 0x4c841c420c3cb10830e1882),(1,p 0x4c841c420c3c910830e1882)] ?_
  decide +kernel

theorem step79063 : Forces 13 101 10 [1,0,7,0,0,3,5,0,0,9,4,2] [] Required := by
  refine splitGap ?_ step139405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139406⟩, True.intro⟩, step139407⟩, step139408⟩, True.intro⟩, True.intro⟩, step139409⟩, step139410⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37567 : Forces 13 101 9 [1,0,7,0,0,3,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step79057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step79058⟩, True.intro⟩, step79059⟩, step79060⟩, True.intro⟩, True.intro⟩, step79061⟩, step79062⟩, step79063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16876 : Forces 13 101 8 [1,0,7,0,0,3,5,0,0,0,4,2] [] Required := by
  refine advance 5 7 ?_ step37567
  decide +kernel

theorem step79064 : Forces 13 101 10 [1,0,0,7,0,3,5,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c4472905962882),(1,p 0x6594c941c420c3c62904922082),(1,p 0x329a6420e34529038e1882)] ?_
  decide +kernel

theorem step216497 : Forces 13 101 12 [1,9,0,7,0,3,5,0,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step309299 : Forces 13 101 13 [1,9,11,7,0,3,5,0,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step309300 : Forces 13 101 13 [1,9,11,7,12,3,5,0,0,0,4,2] [] Required := by
  refine collision 1 3 4 7 20 ?_
  decide +kernel

theorem step309301 : Forces 13 101 13 [1,9,11,7,0,3,5,12,0,0,4,2] [] Required := by
  refine collision 1 3 5 8 20 ?_
  decide +kernel

theorem step309302 : Forces 13 101 13 [1,9,11,7,0,3,5,0,12,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e3948)] ?_
  decide +kernel

theorem step309303 : Forces 13 101 13 [1,9,11,7,0,3,5,0,0,12,4,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step216498 : Forces 13 101 12 [1,9,11,7,0,3,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step309299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309300⟩, True.intro⟩, True.intro⟩, step309301⟩, step309302⟩, step309303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216499 : Forces 13 101 12 [1,9,0,7,11,3,5,0,0,0,4,2] [] Required := by
  refine priced 4 [(1,p 0x6554c841c420c24318818c2)] ?_
  decide +kernel

theorem step309304 : Forces 13 101 13 [1,9,0,7,0,3,5,11,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step309305 : Forces 13 101 13 [1,9,12,7,0,3,5,11,0,0,4,2] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step309306 : Forces 13 101 13 [1,9,0,7,12,3,5,11,0,0,4,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step309307 : Forces 13 101 13 [1,9,0,7,0,3,5,11,12,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x1931491e394824418820c2)] ?_
  decide +kernel

theorem step309308 : Forces 13 101 13 [1,9,0,7,0,3,5,11,0,12,4,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step216500 : Forces 13 101 12 [1,9,0,7,0,3,5,11,0,0,4,2] [] Required := by
  refine splitGap ?_ step309304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309305⟩, True.intro⟩, step309306⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309307⟩, step309308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216501 : Forces 13 101 12 [1,9,0,7,0,3,5,0,11,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step309309 : Forces 13 101 13 [1,9,0,7,0,3,5,0,0,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step381166 : Forces 13 101 14 [1,9,12,7,0,3,5,0,0,11,4,2] [13] Required := by
  refine priced 18 [(1,p 0x65925071283111ca40a51852882942),(1,p 0xca64a0e21061e3148),(1,p 0x4d321071a2948)] ?_
  decide +kernel

theorem step381167 : Forces 13 101 14 [1,9,12,7,13,3,5,0,0,11,4,2] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step381168 : Forces 13 101 14 [1,9,12,7,0,3,5,13,0,11,4,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step381169 : Forces 13 101 14 [1,9,12,7,0,3,5,0,13,11,4,2] [] Required := by
  refine collision 1 4 8 11 28 ?_
  decide +kernel

theorem step309310 : Forces 13 101 13 [1,9,12,7,0,3,5,0,0,11,4,2] [] Required := by
  refine splitGap ?_ step381166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381167⟩, True.intro⟩, True.intro⟩, step381168⟩, step381169⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309311 : Forces 13 101 13 [1,9,0,7,12,3,5,0,0,11,4,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step309312 : Forces 13 101 13 [1,9,0,7,0,3,5,12,0,11,4,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step309313 : Forces 13 101 13 [1,9,0,7,0,3,5,0,12,11,4,2] [] Required := by
  refine priced 6 [(1,p 0x264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step216502 : Forces 13 101 12 [1,9,0,7,0,3,5,0,0,11,4,2] [] Required := by
  refine splitGap ?_ step309309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309310⟩, True.intro⟩, step309311⟩, True.intro⟩, True.intro⟩, step309312⟩, step309313⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139411 : Forces 13 101 11 [1,9,0,7,0,3,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step216497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216498⟩, True.intro⟩, step216499⟩, True.intro⟩, True.intro⟩, step216500⟩, step216501⟩, step216502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79065 : Forces 13 101 10 [1,9,0,7,0,3,5,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step139411
  decide +kernel

theorem step139412 : Forces 13 101 11 [1,0,9,7,0,3,5,0,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step309314 : Forces 13 101 13 [1,10,9,7,0,3,5,0,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step309315 : Forces 13 101 13 [1,10,9,7,12,3,5,0,0,0,4,2] [] Required := by
  refine collision 0 3 4 7 20 ?_
  decide +kernel

theorem step309316 : Forces 13 101 13 [1,10,9,7,0,3,5,12,0,0,4,2] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step309317 : Forces 13 101 13 [1,10,9,7,0,3,5,0,12,0,4,2] [] Required := by
  refine priced 10002 [(833,p 0x3262924c941c4a0c3c72902946),(834,p 0x193149264a0e21061e3148)] ?_
  decide +kernel

theorem step309318 : Forces 13 101 13 [1,10,9,7,0,3,5,0,0,12,4,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step216503 : Forces 13 101 12 [1,10,9,7,0,3,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step309314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309315⟩, True.intro⟩, True.intro⟩, step309316⟩, step309317⟩, step309318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139413 : Forces 13 101 11 [1,10,9,7,0,3,5,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step216503
  decide +kernel

theorem step139414 : Forces 13 101 11 [1,0,9,7,10,3,5,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step216504 : Forces 13 101 12 [1,0,9,7,0,3,5,10,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step381170 : Forces 13 101 14 [1,11,9,7,0,3,5,10,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step381171 : Forces 13 101 14 [1,11,9,7,13,3,5,10,0,0,4,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step381172 : Forces 13 101 14 [1,11,9,7,0,3,5,10,13,0,4,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step381173 : Forces 13 101 14 [1,11,9,7,0,3,5,10,0,13,4,2] [] Required := by
  refine priced 1 [(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step309319 : Forces 13 101 13 [1,11,9,7,0,3,5,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step381170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381171⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381172⟩, step381173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216505 : Forces 13 101 12 [1,11,9,7,0,3,5,10,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step309319
  decide +kernel

theorem step216506 : Forces 13 101 12 [1,0,9,7,11,3,5,10,0,0,4,2] [] Required := by
  refine collision 3 5 5 8 18 ?_
  decide +kernel

theorem step216507 : Forces 13 101 12 [1,0,9,7,0,3,5,10,11,0,4,2] [] Required := by
  refine priced 9996 [(104,p 0xc98a48c520628e314626494820a31e3882),(313,p 0x1931491e314818a3122082),(833,p 0xc98a48f18a4122082),(312,p 0xc96a48f18a4122082)] ?_
  decide +kernel

theorem step216508 : Forces 13 101 12 [1,0,9,7,0,3,5,10,0,11,4,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step139415 : Forces 13 101 11 [1,0,9,7,0,3,5,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step216504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step216505⟩, True.intro⟩, True.intro⟩, step216506⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216507⟩, step216508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139416 : Forces 13 101 11 [1,0,9,7,0,3,5,0,10,0,4,2] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e394814a3122082),(834,p 0xc98a493250712830f18a4122082)] ?_
  decide +kernel

theorem step139417 : Forces 13 101 11 [1,0,9,7,0,3,5,0,0,10,4,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step79066 : Forces 13 101 10 [1,0,9,7,0,3,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step139412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139413⟩, True.intro⟩, True.intro⟩, step139414⟩, True.intro⟩, True.intro⟩, step139415⟩, step139416⟩, step139417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79067 : Forces 13 101 10 [1,0,0,7,9,3,5,0,0,0,4,2] [] Required := by
  refine priced 10002 [(161,p 0x32cb2620e310614828941089e3882),(96,p 0x32ca64a0e25061082884107922082),(997,p 0xcb299283884184922082),(289,p 0xca6890838841848a1082)] ?_
  decide +kernel

theorem step139418 : Forces 13 101 11 [1,0,0,7,0,3,5,9,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step309320 : Forces 13 101 13 [1,10,0,7,0,3,5,9,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step381174 : Forces 13 101 14 [1,10,12,7,0,3,5,9,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step381175 : Forces 13 101 14 [1,10,12,7,13,3,5,9,0,0,4,2] [] Required := by
  refine collision 0 4 4 8 30 ?_
  decide +kernel

theorem step381176 : Forces 13 101 14 [1,10,12,7,0,3,5,9,13,0,4,2] [] Required := by
  refine collision 1 3 7 9 22 ?_
  decide +kernel

theorem step381177 : Forces 13 101 14 [1,10,12,7,0,3,5,9,0,13,4,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step309321 : Forces 13 101 13 [1,10,12,7,0,3,5,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step381174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381175⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381176⟩, step381177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309322 : Forces 13 101 13 [1,10,0,7,12,3,5,9,0,0,4,2] [] Required := by
  refine priced 8 [(1,p 0x32c94940949c4a4c34418820c2)] ?_
  decide +kernel

theorem step309323 : Forces 13 101 13 [1,10,0,7,0,3,5,9,12,0,4,2] [] Required := by
  refine priced 10005 [(455,p 0xc98a48c520628e31462649483c618830c2),(454,p 0x32629229481e314824418820c2)] ?_
  decide +kernel

theorem step381178 : Forces 13 101 14 [1,10,0,7,0,3,5,9,0,12,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step439476 : Forces 13 101 16 [1,10,13,7,0,3,5,9,0,12,4,2] [15] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step439477 : Forces 13 101 16 [1,10,13,7,15,3,5,9,0,12,4,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step439478 : Forces 13 101 16 [1,10,13,7,0,3,5,9,15,12,4,2] [] Required := by
  refine collision 0 4 8 11 31 ?_
  decide +kernel

theorem step420569 : Forces 13 101 15 [1,10,13,7,0,3,5,9,0,12,4,2] [] Required := by
  refine splitGap ?_ step439476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439477⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439478⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381179 : Forces 13 101 14 [1,10,13,7,0,3,5,9,0,12,4,2] [] Required := by
  refine advance 6 8 ?_ step420569
  decide +kernel

theorem step381180 : Forces 13 101 14 [1,10,0,7,13,3,5,9,0,12,4,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step381181 : Forces 13 101 14 [1,10,0,7,0,3,5,9,13,12,4,2] [] Required := by
  refine priced 7 [(1,p 0x22394824418820c2)] ?_
  decide +kernel

theorem step309324 : Forces 13 101 13 [1,10,0,7,0,3,5,9,0,12,4,2] [] Required := by
  refine splitGap ?_ step381178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381179⟩, True.intro⟩, step381180⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381181⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216509 : Forces 13 101 12 [1,10,0,7,0,3,5,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step309320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309321⟩, True.intro⟩, step309322⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309323⟩, step309324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139419 : Forces 13 101 11 [1,10,0,7,0,3,5,9,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step216509
  decide +kernel

theorem step139420 : Forces 13 101 11 [1,0,10,7,0,3,5,9,0,0,4,2] [] Required := by
  refine collision 2 4 5 8 17 ?_
  decide +kernel

theorem step139421 : Forces 13 101 11 [1,0,0,7,10,3,5,9,0,0,4,2] [] Required := by
  refine collision 3 5 5 8 17 ?_
  decide +kernel

theorem step139422 : Forces 13 101 11 [1,0,0,7,0,3,5,9,10,0,4,2] [] Required := by
  refine priced 9997 [(163,p 0x19314918a40c51c628c4c92909a24082),(93,p 0x19314918a40c51c628c4c92906922082),(1026,p 0x3262923c62904922082)] ?_
  decide +kernel

theorem step139423 : Forces 13 101 11 [1,0,0,7,0,3,5,9,0,10,4,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step79068 : Forces 13 101 10 [1,0,0,7,0,3,5,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step139418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139419⟩, step139420⟩, True.intro⟩, step139421⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139422⟩, step139423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79069 : Forces 13 101 10 [1,0,0,7,0,3,5,0,9,0,4,2] [] Required := by
  refine priced 9999 [(385,p 0x32629254941c4a0c4472906922082),(384,p 0x32629254941c4a0c3c72904922082),(385,p 0x3262924c941c4a0c3c72904922082),(384,p 0x3262924c941c420c3c62904922082)] ?_
  decide +kernel

theorem step139424 : Forces 13 101 11 [1,0,0,7,0,3,5,0,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c4472905962882),(1,p 0x194c941c420c3c62904922082),(1,p 0x9a6420e34529038e1882)] ?_
  decide +kernel

theorem step309325 : Forces 13 101 13 [1,10,0,7,0,3,5,0,0,9,4,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step309326 : Forces 13 101 13 [1,10,12,7,0,3,5,0,0,9,4,2] [] Required := by
  refine priced 10002 [(1667,p 0xca6420e21061e3948),(1666,p 0x264210),(1667,p 0x4210)] ?_
  decide +kernel

theorem step309327 : Forces 13 101 13 [1,10,0,7,12,3,5,0,0,9,4,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step309328 : Forces 13 101 13 [1,10,0,7,0,3,5,12,0,9,4,2] [] Required := by
  refine priced 1 [(1,p 0x12948529418c6)] ?_
  decide +kernel

theorem step309329 : Forces 13 101 13 [1,10,0,7,0,3,5,0,12,9,4,2] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step216510 : Forces 13 101 12 [1,10,0,7,0,3,5,0,0,9,4,2] [] Required := by
  refine splitGap ?_ step309325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309326⟩, True.intro⟩, step309327⟩, True.intro⟩, True.intro⟩, step309328⟩, step309329⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139425 : Forces 13 101 11 [1,10,0,7,0,3,5,0,0,9,4,2] [] Required := by
  refine advance 0 2 ?_ step216510
  decide +kernel

theorem step216511 : Forces 13 101 12 [1,0,10,7,0,3,5,0,0,9,4,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e250622394814a3162882),(1,p 0x653250710830f18a4122082),(1,p 0x26990838d14a40e1882)] ?_
  decide +kernel

theorem step216512 : Forces 13 101 12 [1,11,10,7,0,3,5,0,0,9,4,2] [] Required := by
  refine priced 5 [(1,p 0xca6420e21061e3148),(1,p 0x4210)] ?_
  decide +kernel

theorem step216513 : Forces 13 101 12 [1,0,10,7,11,3,5,0,0,9,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c2105162882),(1,p 0xca64a0e2106122082),(1,p 0x4d321070e1882)] ?_
  decide +kernel

theorem step216514 : Forces 13 101 12 [1,0,10,7,0,3,5,11,0,9,4,2] [] Required := by
  refine priced 10006 [(385,p 0x64c4a0624e31262241481ca3122082),(2884,p 0x4a5218a50a1082),(962,p 0x25290a1082)] ?_
  decide +kernel

theorem step216515 : Forces 13 101 12 [1,0,10,7,0,3,5,0,11,9,4,2] [] Required := by
  refine priced 4998 [(104,p 0x32620e31062641481ca31e3882),(625,p 0x13250710830f18a4122082)] ?_
  decide +kernel

theorem step139426 : Forces 13 101 11 [1,0,10,7,0,3,5,0,0,9,4,2] [] Required := by
  refine splitGap ?_ step216511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step216512⟩, True.intro⟩, True.intro⟩, step216513⟩, True.intro⟩, True.intro⟩, step216514⟩, step216515⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139427 : Forces 13 101 11 [1,0,0,7,10,3,5,0,0,9,4,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step139428 : Forces 13 101 11 [1,0,0,7,0,3,5,10,0,9,4,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step139429 : Forces 13 101 11 [1,0,0,7,0,3,5,0,10,9,4,2] [] Required := by
  refine priced 10002 [(714,p 0x54941c4a0c3c72904922082),(357,p 0x4c941c420c3c72904922082),(358,p 0x4c941c420c3c62904922082),(357,p 0x4c841c420c3c629048e1882)] ?_
  decide +kernel

theorem step79070 : Forces 13 101 10 [1,0,0,7,0,3,5,0,0,9,4,2] [] Required := by
  refine splitGap ?_ step139424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139425⟩, step139426⟩, True.intro⟩, step139427⟩, True.intro⟩, True.intro⟩, step139428⟩, step139429⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37568 : Forces 13 101 9 [1,0,0,7,0,3,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step79064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step79065⟩, step79066⟩, True.intro⟩, step79067⟩, True.intro⟩, True.intro⟩, step79068⟩, step79069⟩, step79070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16877 : Forces 13 101 8 [1,0,0,7,0,3,5,0,0,0,4,2] [] Required := by
  refine advance 5 7 ?_ step37568
  decide +kernel

theorem step16878 : Forces 13 101 8 [1,0,0,0,7,3,5,0,0,0,4,2] [] Required := by
  refine priced 10000 [(147,p 0x65964c41c520c25052279e3882),(1029,p 0x6594c941c420c21051e58e1882),(148,p 0x194d321071638e1882),(441,p 0x194d121071638e1882),(147,p 0x55321081238a1082),(735,p 0x94a438a1082)] ?_
  decide +kernel

theorem step16879 : Forces 13 101 8 [1,0,0,0,0,3,5,7,0,0,4,2] [] Required := by
  refine priced 20 [(1,p 0x659312818938c4989a279a3082),(1,p 0x6494a469248e1882),(2,p 0x5494a459238a1082),(1,p 0x1238a1082)] ?_
  decide +kernel

end Pure13L101
